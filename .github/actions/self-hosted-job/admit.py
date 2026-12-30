"""Reserve headroom, concurrent growth and optional declared memory until the owning job exits.

Budget mode uses host-level configuration supplied by the runner environment.
Every attempt reads that configuration anew; admitted jobs keep their reservation.
"""
import fcntl
import json
import math
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

PROBE_TIMEOUT_SECONDS = 5  # Owner identity probe; memory probes use the required policy.
STOPPED = 0
POLICY_KEYS = ('reserve_mb', 'default_peak_mb', 'peak_min_samples', 'peak_history_days',
               'probe_timeout_s', 'slot_poll_s', 'memory_backoff_s')
DEFAULT_HEAVY_WAIT_MAX_S = 14400
# Small jobs (README, "Small jobs"): the largest declared or measured peak of one, the days of history
# in which a larger measured peak disqualifies its name, and the most that small jobs may reserve together.
SMALL_JOB_MB = 400
SMALL_JOB_HISTORY_DAYS = 7
SMALL_JOBS_TOTAL_MB = 1024
DEFAULT_AGED_WAIT_S = 1800  # A CI job refused this long for memory or budget may claim priority.
DEFAULT_AGED_PRIORITY_MAX_S = 3600  # One claim lasts at most this long.
PEAK_REFRESH_SECONDS = 60  # A waiting job re-reads the peak history at most this often.
IDENTITY_REFRESH_SECONDS = 30  # The keeper runs ps to tell a reused PID apart at most this often.


def identity(pid):
    r = subprocess.run(['ps', '-p', str(pid), '-o', 'lstart=,comm='], capture_output=True, text=True,
                       timeout=PROBE_TIMEOUT_SECONDS)
    return r.stdout.strip() if r.returncode == 0 else ''


def positive_number(value, name):
    if type(value) not in (int, float) or not math.isfinite(value) or value <= 0:
        raise ValueError(f'{name} must be positive and finite')
    return value


def aged_wait_s(policy):
    return policy.get('aged_wait_s', DEFAULT_AGED_WAIT_S)


def aged_priority_max_s(policy):
    return policy.get('aged_priority_max_s', DEFAULT_AGED_PRIORITY_MAX_S)


def validate_policy(policy):
    if not isinstance(policy, dict):
        raise ValueError('Admission policy must be an object')
    for name in POLICY_KEYS:
        value = policy.get(name)
        if name == 'memory_backoff_s':
            if not isinstance(value, list) or not value:
                raise ValueError('memory_backoff_s must be a nonempty JSON array')
            for delay in value:
                positive_number(delay, name)
        elif name == 'peak_min_samples':
            positive_integer(value, name)
        else:
            positive_number(value, name)
    positive_number(policy.get('heavy_wait_max_s', DEFAULT_HEAVY_WAIT_MAX_S), 'heavy_wait_max_s')
    positive_number(aged_wait_s(policy), 'aged_wait_s')
    positive_number(aged_priority_max_s(policy), 'aged_priority_max_s')
    if ('night_reserve_mb' in policy) != ('night_hours' in policy):
        raise ValueError('night_reserve_mb and night_hours must be given together')
    if 'night_reserve_mb' in policy:
        positive_number(policy['night_reserve_mb'], 'night_reserve_mb')
        hours = policy['night_hours']
        if (not isinstance(hours, list) or len(hours) != 2 or hours[0] == hours[1]
                or not all(type(h) is int and 0 <= h <= 23 for h in hours)):
            raise ValueError('night_hours must be [start, end] distinct integer hours 0-23')
    return policy


def reserve_mb(policy, now=None):
    """reserve_mb by day; night_reserve_mb inside night_hours [start, end), local time, wrapping midnight."""
    if 'night_reserve_mb' not in policy:
        return policy['reserve_mb']
    hour = time.localtime(time.time() if now is None else now).tm_hour
    start, end = policy['night_hours']
    night = start <= hour < end if start < end else (hour >= start or hour < end)
    return policy['night_reserve_mb'] if night else policy['reserve_mb']


def probe(command, timeout):
    try:
        r = subprocess.run(command, capture_output=True, text=True, timeout=timeout)
        return r.stdout.strip() if r.returncode == 0 else None
    except (OSError, subprocess.TimeoutExpired):
        return None


def free_percent(timeout):
    text = probe(['memory_pressure', '-Q'], timeout)
    match = re.search(r'System-wide memory free percentage:\s*(\d+)%', text or '')
    return int(match[1]) if match and 0 <= int(match[1]) <= 100 else None


def pressure_level(timeout):
    text = probe(['sysctl', '-n', 'kern.memorystatus_vm_pressure_level'], timeout)
    return int(text) if text in ('1', '2', '4') else None


def physical_mb(timeout):
    text = probe(['sysctl', '-n', 'hw.memsize'], timeout)
    return int(text) / 1048576 if text and text.isdigit() and int(text) > 0 else None


def memory_healthy(policy, expected_mb, outstanding_mb, now=None):
    timeout = policy['probe_timeout_s']
    reserve = reserve_mb(policy, now)
    free, total, level = free_percent(timeout), physical_mb(timeout), pressure_level(timeout)
    available = free * total / 100 if free is not None and total is not None else None
    # Free memory already excludes current RSS. Reserve only future growth, otherwise
    # jobs admitted before allocating their peak can spend the same free memory twice:
    # available_mb - expected_mb - sum(max(0, expected_j - RSS_j)) >= reserve_mb.
    # Unknown RSS charges the full peak. The declared budget remains a separate cap.
    healthy = (available is not None and level in (1, 2)
               and available - expected_mb - outstanding_mb >= reserve)
    detail = (f'available_mb={available} expected_mb={expected_mb} outstanding_mb={outstanding_mb} '
              f'reserve_mb={reserve} pressure={level}')
    return healthy, detail


def history_records(path):
    """The completed-job records. The runner supplies a file path; daily rotations sit alongside that file."""
    if not path:
        return []
    path = Path(path)
    records = []
    try:
        rotations = sorted(file for file in path.parent.glob(path.name + '.*')
                           if re.fullmatch(re.escape(path.name) + r'\.\d{8}', file.name))
    except OSError:
        rotations = []
    # Match the sampler: rotations first, current file last for deduplication.
    for file in rotations + [path]:
        try:
            with file.open() as stream:
                for line in stream:
                    if '"end"' not in line:
                        continue  # Not a completed job. Most of the history is running samples, costly to parse.
                    try:
                        record = json.loads(line)
                        if isinstance(record, dict):
                            records.append(record)
                    except ValueError:
                        continue
        except (OSError, UnicodeError):
            continue
    return records


def job_name(key):
    """The job name in a sampler key `ci:<owner>/<repository>#<run>/<job name>`, or None."""
    match = re.fullmatch(r'ci:[^#]*#[^/]*/(.+)', key, re.DOTALL)
    return match[1] if match else None


def overrun(project, kind, name, now):
    """The largest completed peak above SMALL_JOB_MB of this job name in the last days, or None."""
    peaks = [row['peak_mb'] for row in history_records(os.environ.get('ADMISSION_RSS_HISTORY'))
             if row.get('event') == 'end' and row.get('project') == project and row.get('kind') == kind
             and isinstance(row.get('key'), str) and job_name(row['key']) == name
             and type(row.get('t')) in (int, float) and row['t'] >= now - SMALL_JOB_HISTORY_DAYS * 86400
             and type(row.get('peak_mb')) in (int, float) and row['peak_mb'] > SMALL_JOB_MB]
    return max(peaks, default=None)


def expected_peak(project, kind, policy, caller=None, now=None, small=None):
    now = time.time() if now is None else now
    if caller is not None:
        peak = {'mb': positive_number(caller, 'expected_peak_mb'), 'source': 'caller', 'n': 0}
        if not small or caller > SMALL_JOB_MB:
            return peak
        measured = overrun(project, kind, small, now)
        if measured is None:
            return dict(peak, small=True)
        # The declaration was wrong, so it does not set the peak either: use the history below.
        print(f'Not a small job: {small!r} measured {measured} MB, above {SMALL_JOB_MB}', flush=True)
    since = now - policy['peak_history_days'] * 86400
    ended = {}
    for row in history_records(os.environ.get('ADMISSION_RSS_HISTORY')):
        t, samples, peak = row.get('t'), row.get('samples'), row.get('peak_mb')
        if (row.get('event') == 'end' and isinstance(row.get('key'), str)
                and type(t) in (int, float) and since <= t <= now
                and type(samples) in (int, float) and samples > 0
                and type(peak) in (int, float) and math.isfinite(peak) and peak > 0):
            ended[row['key']] = row
    groups = []
    if project and kind:
        groups.append(('project/kind p95', [r['peak_mb'] for r in ended.values()
                                          if r.get('project') == project and r.get('kind') == kind]))
    if kind:
        groups.append(('kind p95', [r['peak_mb'] for r in ended.values() if r.get('kind') == kind]))
    elif project:
        groups.append(('project p95', [r['peak_mb'] for r in ended.values() if r.get('project') == project]))
    for source, values in groups:
        if len(values) >= policy['peak_min_samples']:
            values.sort()
            return {'mb': values[round(0.95 * (len(values) - 1))], 'source': source, 'n': len(values)}
    return {'mb': policy['default_peak_mb'], 'source': 'default', 'n': 0}


class RefreshedPeak:
    """expected_peak, recomputed at most once per PEAK_REFRESH_SECONDS while its inputs stay the same.

    A waiting job polls every slot_poll_s, while the estimate is a percentile over days of completed
    jobs. Only the estimate is reused: every lock, slot, budget and memory check stays live.
    """
    clock = staticmethod(time.monotonic)

    def __init__(self):
        self.key, self.computed, self.peak = None, None, None

    def __call__(self, project, kind, policy, caller=None, small=None):
        key = (project, kind, caller, small, os.environ.get('ADMISSION_RSS_HISTORY'))
        now = self.clock()
        if self.computed is None or key != self.key or now - self.computed >= PEAK_REFRESH_SECONDS:
            self.peak = expected_peak(project, kind, policy, caller, small=small)
            self.key, self.computed = key, now
        return self.peak


def process_tree_mb(pid, timeout):
    """Measure the recorded owner tree, accepting older descendant roots too."""
    text = probe(['ps', '-axo', 'pid=,ppid=,rss=,comm='], timeout)
    if text is None:
        return None
    rows = {}
    try:
        for line in text.splitlines():
            process, parent, rss, command = line.split(None, 3)
            process, parent, rss = int(process), int(parent), int(rss)
            if process <= 0 or parent < 0 or rss < 0:
                return None
            rows[process] = (parent, rss, command)
    except ValueError:
        return None
    if pid not in rows:
        return None
    root, ancestor, seen = pid, pid, set()
    while ancestor in rows and ancestor not in seen:
        seen.add(ancestor)
        if Path(rows[ancestor][2]).name == 'Runner.Worker':
            root = ancestor
            break
        ancestor = rows[ancestor][0]
    descendants = {root}
    while True:
        added = {p for p, row in rows.items() if row[0] in descendants} - descendants
        if not added:
            break
        descendants.update(added)
    return sum(rows[p][1] for p in descendants) / 1024


class Backoff:
    def __init__(self, policy):
        self.policy, self.index = policy, 0

    def delay(self, reason):
        if reason.split(':', 1)[0] in ('slots', 'mutex', 'unaccounted', 'local-client', 'aged-waiter'):
            self.index = 0
            return self.policy['slot_poll_s']
        delays = self.policy['memory_backoff_s']
        delay = delays[self.index]
        self.index = min(self.index + 1, len(delays) - 1)
        return delay


def positive_integer(value, name):
    if type(value) is not int or value <= 0:
        raise ValueError(f'{name} must be a positive integer')
    return value


def declared_mb(entry, kind):
    peaks = entry.get('peak_mb')
    if not isinstance(peaks, dict):
        return positive_integer(peaks, 'peak_mb')
    values = {key: positive_integer(value, f'peak_mb.{key}')
              for key, value in peaks.items() if not key.startswith('_')}
    if not values:
        raise ValueError('peak_mb names no job kind')
    return values[kind] if kind in values else max(values.values())


def configuration(repository, kind):
    """None only when neither budget configuration variable is present."""
    names = ('ADMISSION_RUNNERS_JSON', 'ADMISSION_PROJECTS_DIR')
    if not any(name in os.environ for name in names):
        return None
    if not all(os.environ.get(name) for name in names):
        raise ValueError('ADMISSION_RUNNERS_JSON and ADMISSION_PROJECTS_DIR must both name host-level configuration')
    data = json.loads(Path(os.environ[names[0]]).read_text())
    if not isinstance(data, dict):
        raise ValueError('Admission configuration must be a JSON object')
    budget = positive_integer(data.get('studio_ci_budget_mb'), 'studio_ci_budget_mb')
    slots = positive_integer(data.get('admission_slots'), 'admission_slots')
    directory = Path(os.environ[names[1]])
    if not directory.is_dir():
        raise ValueError('ADMISSION_PROJECTS_DIR must name a directory')
    matches = []
    for path in sorted(directory.glob('*.json')):
        entry = json.loads(path.read_text())
        if (not isinstance(entry, dict) or not isinstance(entry.get('name'), str) or not entry['name']
                or not isinstance(entry.get('repos', []), list)
                or any(not isinstance(repo, str) or not repo for repo in entry.get('repos', []))):
            raise ValueError(f'Invalid project registration: {path.name}')
        if repository and repository in entry.get('repos', []):
            matches.append(entry)
    if len(matches) != 1:
        raise ValueError('Repository must match exactly one project registration')
    entry = matches[0]
    amount = declared_mb(entry, kind)
    if amount > budget:
        raise ValueError(f'Request of {amount} MB exceeds entire admission budget of {budget} MB')
    return slots, budget, entry['name'], amount


def try_lock(path):
    stream = open(path, 'a')
    try:
        os.set_inheritable(stream.fileno(), False)
        fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return stream
    except BlockingIOError:
        stream.close()
        return None
    except BaseException:
        stream.close()
        raise


def sidecar_path(stream):
    return Path(str(stream.name) + '.json')


def write_json(path, data):
    temporary = path.with_name(f'{path.name}.{os.getpid()}.tmp')
    try:
        temporary.write_text(json.dumps(data, sort_keys=True) + '\n')
        os.replace(temporary, path)
    finally:
        temporary.unlink(missing_ok=True)


def publish(stream, project, kind, amount, expected_mb, owner_pid, small=False):
    data = {'pid': os.getpid(), 'owner_pid': owner_pid, 'project': project, 'kind': kind or 'unknown',
            'declared_mb': amount, 'expected_mb': expected_mb, 'started': time.time()}
    if small:
        data['small'] = True
    write_json(sidecar_path(stream), data)


def release(stream):
    # Keep unlink-before-unlock: deleting after unlock could erase a successor's
    # sidecar. Scanners treat the brief unaccounted interval as a slot wait.
    try:
        sidecar_path(stream).unlink(missing_ok=True)
    finally:
        stream.close()


def pid_alive(pid):
    try:
        os.kill(pid, 0)
        return True
    except ProcessLookupError:
        return False
    except PermissionError:
        return True


class Owner:
    """The job that a keeper waits or holds a slot for.

    The keeper asks once a second. Whether the PID exists needs no new process. Only telling a
    reused PID apart needs ps, and a reuse that is noticed later only keeps the slot for longer.
    """
    clock = staticmethod(time.monotonic)

    def __init__(self, pid, expected):
        self.pid, self.expected, self.checked = pid, expected, None

    def running(self, fresh=False):
        if not pid_alive(self.pid):
            return False
        now = self.clock()
        if fresh or self.checked is None or now - self.checked >= IDENTITY_REFRESH_SECONDS:
            if identity(self.pid) != self.expected:
                return False
            self.checked = now
        return True


def waiting_local_clients(directory, maximum, attainable, now=None):
    """Read waiting announcements without modifying files owned by another client.

    attainable() is the largest expected peak that could start once the running jobs end, or None
    if that is unknown. Only a client within it holds CI back: waiting for another frees nothing.
    """
    now = time.time() if now is None else now
    reason, ignored, limit = None, [], None
    for path in sorted(directory.glob('heavy-waiting.*.json')):
        if not re.fullmatch(r'heavy-waiting\.[0-9]+\.json', path.name):
            continue
        try:
            data = json.loads(path.read_text())
            if not isinstance(data, dict):
                continue
            pid = positive_integer(data.get('pid'), 'pid')
            amount = positive_integer(data.get('declared_mb'), 'declared_mb')
            expected = positive_number(data.get('expected_mb', amount), 'expected_mb')
            since = positive_number(data.get('waiting_since'), 'waiting_since')
            if since > now or not pid_alive(pid):
                continue
        except (OSError, ValueError, TypeError, OverflowError):
            continue
        waited = now - since
        if waited >= maximum:
            ignored.append(f'Ignoring expired local admission client: pid={pid} declared_mb={amount} '
                           f'waiting_since={since} max_wait_s={maximum}')
        elif reason is None:
            limit = limit or (attainable(),)  # Probed once, and only for a live client.
            if limit[0] is None or expected <= limit[0]:
                reason = f'local-client: pid={pid} declared_mb={amount} waited_s={waited:.1f}'
            else:
                ignored.append(f'Not waiting for local admission client: pid={pid} expected_mb={expected} '
                               f'waiting_since={since} cannot start even after the running jobs end')
    return reason, ignored


def started(pid, timeout):
    """When a process started, in a form every reader computes alike: it tells a reused PID apart."""
    return probe(['env', 'LC_ALL=C', 'TZ=UTC0', 'ps', '-p', str(pid), '-o', 'lstart='], timeout) or None


def waiting_ci_jobs(directory, own_pid, now, sweep=False):
    """Valid ci-waiting.<pid>.json records of other live PIDs; sweep only under the budget mutex."""
    records = []
    for path in sorted(directory.glob('ci-waiting.*.json')):
        match = re.fullmatch(r'ci-waiting\.([0-9]+)\.json', path.name)
        if not match or int(match[1]) == own_pid:
            continue
        try:
            pid = positive_integer(int(match[1]), 'pid')
            if not pid_alive(pid):
                if sweep:
                    path.unlink(missing_ok=True)
                continue
            data = json.loads(path.read_text())
            if not isinstance(data, dict) or positive_integer(data.get('pid'), 'pid') != pid:
                continue
            positive_number(data.get('expected_mb'), 'expected_mb')
            waiting = positive_number(data.get('waiting_since'), 'waiting_since')
            priority = data.get('priority_since')
            until = data.get('priority_until')  # Absent from records of older versions.
            if until is not None and (priority is None or positive_number(until, 'priority_until') <= priority):
                continue
            if ((priority is not None and not waiting <= priority <= now)
                    or type(data.get('fits')) is not bool or not isinstance(data.get('process_started'), str)):
                continue
        except (OSError, ValueError, TypeError, OverflowError):
            continue
        records.append(data)
    return records


def ages_from(record, policy):
    """A job ages from its first refusal, and afresh from the end of its last priority window."""
    if record['priority_since'] is None:
        return record['waiting_since']
    # The claimant's own bound, so that every reader ends the window at the same moment.
    return record.get('priority_until') or record['priority_since'] + aged_priority_max_s(policy)


def phase(record, policy, now):
    since = ages_from(record, policy)
    if record['priority_since'] is not None and now < since:
        return 'priority'
    if now - since >= aged_wait_s(policy):
        return 'aged'
    return 'waiting' if record['priority_since'] is None else 'cooling'


class Waiter:
    """This job's place among the CI jobs that were refused admission, for whatever reason.

    The oldest aged job claims priority for a bounded window; the others yield to it, so that the
    memory they would take drains to it. At most one job has priority, and after a window that ends
    without admission nobody claims for another aged_wait_s. Priority never relaxes a check, and a
    record that cannot be written, read or matched to its process gives none.
    """

    def __init__(self, pid=None):
        self.pid = os.getpid() if pid is None else pid
        self.path = self.record = self.saved = self.process_started = self.total_mb = self.since = None

    def wait(self):
        """Start the clock at the first refusal of any kind; later refusals do not restart it."""
        self.since = self.since or time.time()

    def save(self, directory):
        if self.record == self.saved:
            return
        self.path = directory / f'ci-waiting.{self.pid}.json'
        try:
            write_json(self.path, self.record)
            self.saved = self.record
        except OSError:
            pass  # Advisory: without a record this job only waits as before. Retried on the next refusal.

    def clear(self):
        if self.path is not None:
            try:
                self.path.unlink(missing_ok=True)
            except OSError:
                pass  # Ignored by the others as soon as this process exits.
        self.path = self.record = self.saved = self.since = None

    def refused(self, directory, policy, project, kind, amount, expected_mb):
        """Publish a refusal, keeping the time of the first one."""
        self.wait()
        now, timeout = time.time(), policy['probe_timeout_s']
        self.process_started = self.process_started or started(self.pid, timeout)
        self.total_mb = self.total_mb or physical_mb(timeout)
        # Even an idle host cannot offer more than its physical memory.
        fits = self.total_mb is not None and self.total_mb - expected_mb >= reserve_mb(policy, now)
        self.record = dict(self.record or {'waiting_since': self.since, 'priority_since': None, 'priority_until': None},
                           pid=self.pid, process_started=self.process_started, project=project,
                           kind=kind or 'unknown', declared_mb=amount, expected_mb=expected_mb, fits=fits)
        self.save(directory)

    def same_process(self, record, policy):
        return started(record['pid'], policy['probe_timeout_s']) == record['process_started']

    def yield_reason(self, directory, policy):
        """Why this job must let another go first, or None. Reads only the few waiting records."""
        now = time.time()
        order = lambda record: (record['priority_since'], record['pid'])
        holders = [record for record in waiting_ci_jobs(directory, self.pid, now)
                   if record['fits'] and phase(record, policy, now) == 'priority']
        for record in sorted(holders, key=order):
            # Two holders are possible only if one could not be identified for a moment, or under
            # differing policies. The first one goes on, so that they never yield to each other.
            if (self.record and self.record['fits'] and phase(self.record, policy, now) == 'priority'
                    and order(self.record) < order(record)):
                return None
            if self.same_process(record, policy):
                return (f'aged-waiter: pid={record["pid"]} expected_mb={record["expected_mb"]} '
                        f'waiting_since={record["waiting_since"]:.0f}')
        return None

    def claim(self, directory, policy):
        """Under the budget mutex: claim priority if this is the oldest aged job and nobody has it."""
        now = time.time()
        others = waiting_ci_jobs(directory, self.pid, now, sweep=True)
        if not self.record or not self.record['fits'] or phase(self.record, policy, now) != 'aged':
            return
        order = lambda record: (ages_from(record, policy), record['pid'])
        for record in others:
            state = phase(record, policy, now)
            if ((state in ('priority', 'cooling')
                 or (state == 'aged' and record['fits'] and order(record) < order(self.record)))
                    and self.same_process(record, policy)):
                return
        self.record = dict(self.record, priority_since=now, priority_until=now + aged_priority_max_s(policy))
        self.save(directory)
        print(f'Admission priority claimed: waited_s={now - self.record["waiting_since"]:.0f} '
              f'max_s={aged_priority_max_s(policy)}', flush=True)

    def next_delay(self, delay, policy):
        """Poll at the slot rate with priority or when aged, and wake in time to claim."""
        if not self.record or not self.record['fits']:
            return delay
        now = time.time()
        if phase(self.record, policy, now) == 'priority':
            return policy['slot_poll_s']
        # Zero or less once aged, which gives the slot rate too.
        until_aged = ages_from(self.record, policy) + aged_wait_s(policy) - now
        return min(delay, max(policy['slot_poll_s'], until_aged))


def pool_holders(directory, candidate, timeout):
    """Per running job its declared and expected MB and its RSS (None if unknown), then unaccounted holders."""
    holders, unaccounted = [], []
    for path in sorted(directory.iterdir()):
        if (candidate and path == Path(candidate)) or not (re.fullmatch(r'active\.lock\.[0-9]+', path.name)
                                          or path.name == 'agent-reserve.lock'):
            continue
        reserve = path.name == 'agent-reserve.lock'
        if not reserve:
            probe = try_lock(path)
            if probe is not None:
                probe.close()
                continue  # Free numbered locks' stale metadata never reserves memory.
        # Never acquire the agent reserve, even to test it. Read its metadata
        # without locking; a live sidecar conservatively counts until removed.
        # A reserve held without a sidecar does not itself block CI: memguard
        # closes CI admission by holding every numbered CI slot as well.
        try:
            data = json.loads(Path(str(path) + '.json').read_text())
            if not isinstance(data, dict):
                raise ValueError('Metadata must be an object')
            positive_integer(data.get('pid'), 'pid')
            amount = positive_integer(data.get('declared_mb'), 'declared_mb')
            positive_number(data.get('expected_mb', amount), 'expected_mb')
            if (not isinstance(data.get('project'), str) or not data['project']
                    or not isinstance(data.get('kind'), str) or not data['kind']
                    or type(data.get('started')) not in (int, float)
                    or not math.isfinite(data['started']) or data['started'] <= 0):
                raise ValueError('Metadata must describe a live holder')
            if not pid_alive(data['pid']):
                if reserve:
                    continue  # Dead reserve metadata has no live reservation.
                raise ValueError('Metadata must describe a live holder')
        except FileNotFoundError:
            if not reserve:
                unaccounted.append(str(path))
            continue
        except (OSError, ValueError, TypeError, OverflowError):
            unaccounted.append(str(path))
            continue
        expected = positive_number(data.get('expected_mb', amount), 'expected_mb')
        # pid remains the flock holder for shared protocol readers. Only a live,
        # explicit owner_pid may earn RSS credit. Missing, invalid or dead owners
        # reserve the full expected peak rather than measuring the keeper tree.
        owner = data.get('owner_pid')
        actual = (process_tree_mb(owner, timeout)
                  if type(owner) is int and owner > 0 and pid_alive(owner) else None)
        holders.append((amount, expected, actual))
    return holders, unaccounted


def pool_usage(directory, candidate, timeout):
    holders, unaccounted = pool_holders(directory, candidate, timeout)
    total = sum(amount for amount, _, _ in holders)
    # Growth uses exactly the expected peak checked for this job at admission.
    # Registered declarations continue to count separately against the budget;
    # older sidecars without expected_mb use their declaration consistently.
    outstanding = sum(peak if actual is None else max(0, peak - actual) for _, peak, actual in holders)
    return total, outstanding, unaccounted


def attainable_mb(directory, policy):
    """The largest expected peak that could start once the running jobs end, or None if unknown.

    Admitting a CI job does not change it: what the job takes, it gives back when it ends.
    """
    timeout = policy['probe_timeout_s']
    free, total = free_percent(timeout), physical_mb(timeout)
    holders, unaccounted = pool_holders(directory, None, timeout)
    if free is None or total is None or unaccounted:
        return None
    # A job that cannot be measured may hold as much as its expected peak.
    freed = sum(peak if actual is None else actual for _, peak, actual in holders)
    return min(total, free * total / 100 + freed) - reserve_mb(policy)


def small_reserved_mb(directory, candidate):
    """The expected peaks of the small jobs that hold a numbered lock. Called after pool_usage has
    found no unaccounted holder, so each occupied lock has readable metadata."""
    total = 0
    for path in directory.iterdir():
        if path == Path(candidate) or not re.fullmatch(r'active\.lock\.[0-9]+', path.name):
            continue
        lock = try_lock(path)
        if lock is not None:
            lock.close()
            continue
        try:
            data = json.loads(Path(str(path) + '.json').read_text())
            if data.get('small') is True:
                total += positive_number(data['expected_mb'], 'expected_mb')
        except FileNotFoundError:
            continue  # The holder has just finished.
    return total


def small_job_fits(policy, expected_mb, reserved_mb):
    """Whether a small job may start although the other jobs' outstanding growth does not leave room.
    It must fit in the memory that is free now, and all small jobs together in SMALL_JOBS_TOTAL_MB."""
    if reserved_mb + expected_mb > SMALL_JOBS_TOTAL_MB or pressure_level(policy['probe_timeout_s']) != 1:
        return False, None
    return memory_healthy(policy, expected_mb, 0)


def try_admit(lock, slots, repository, kind, policy, caller=None, report_peak=print, *, owner_pid,
              report_ignored=print, estimate=None, waiter=None, small=None):
    validate_policy(policy)
    positive_integer(slots, 'Admission slots')
    positive_integer(owner_pid, 'Owner PID')
    # Configuration and paths are deliberately read on every attempt, before locking.
    settings = configuration(repository, kind)
    if 'ADMISSION_LOCK_DIR' in os.environ and not os.environ['ADMISSION_LOCK_DIR']:
        raise ValueError('ADMISSION_LOCK_DIR must not be empty')
    base = Path(os.environ['ADMISSION_LOCK_DIR']) / 'active.lock' if 'ADMISSION_LOCK_DIR' in os.environ else Path(lock)
    base.parent.mkdir(parents=True, exist_ok=True)
    # Before the estimate and the mutex: a yielding job must neither parse history nor keep the
    # mutex busy for the job it yields to.
    place = waiter or Waiter()
    yielding = place.yield_reason(base.parent, policy)
    if yielding:
        place.wait()  # Not published: whether the job fits is unknown before the estimate.
        return None, yielding
    project = os.environ.get('ADMISSION_PROJECT') or (settings[2] if settings else repository)
    peak = (estimate or expected_peak)(project, kind, policy, caller, **({'small': small} if small else {}))
    is_small = peak.get('small', False)
    report_peak(f'Admission peak: project={project} kind={kind} expected_mb={peak["mb"]} '
          f'source={peak["source"]} n={peak["n"]}', flush=True)
    amount = math.ceil(peak['mb'])
    if settings is not None:
        cap, budget, _, amount = settings
        slots = min(slots, cap)
    mutex = try_lock(base.parent / 'budget.lock')
    if mutex is None:
        place.wait()
        return None, 'mutex'
    stream = None
    admitted = False

    def refuse(reason):
        if waiter is not None:
            waiter.refused(base.parent, policy, project, kind, amount, peak['mb'])
        return None, reason

    try:
        yielding = place.yield_reason(base.parent, policy)  # Another job may have claimed meanwhile.
        if yielding:
            return refuse(yielding)
        # Before the local clients: they withdraw their announcements while a claim is in force, so
        # an aged job that waited for a moment without any could wait for ever.
        place.claim(base.parent, policy)
        waiting, passed_over = waiting_local_clients(base.parent,
            policy.get('heavy_wait_max_s', DEFAULT_HEAVY_WAIT_MAX_S), lambda: attainable_mb(base.parent, policy))
        for message in passed_over:
            report_ignored(message, flush=True)
        if waiting:
            return refuse(waiting)
        for index in range(slots):
            stream = try_lock(f'{base}.{index}')
            if stream is not None:
                break
        if stream is None:
            return refuse('slots')
        total, outstanding, unaccounted = pool_usage(base.parent, stream.name, policy['probe_timeout_s'])
        if unaccounted:
            return refuse('unaccounted: ' + ', '.join(Path(path).name for path in unaccounted))
        if settings is not None and total + amount > budget:
            return refuse('budget')
        healthy, detail = memory_healthy(policy, peak['mb'], outstanding)
        if not healthy and is_small:
            reserved = small_reserved_mb(base.parent, stream.name)
            healthy, actual = small_job_fits(policy, peak['mb'], reserved)
            if healthy:
                print(f'Admitting a small job on actual free memory: {actual} '
                      f'ignored_outstanding_mb={outstanding} small_reserved_mb={reserved}', flush=True)
        if not healthy:
            return refuse('memory: ' + detail)
        place.clear()
        publish(stream, project, kind, amount, peak['mb'], owner_pid, is_small)
        admitted = True
        return stream, None
    finally:
        # Both locks leave the transaction on every refusal, including probe/publish errors.
        if stream is not None and not admitted:
            stream.close()
        if mutex is not None:
            mutex.close()


def hold(lock, ready, pid, expected, slots, policy, kind='', repository='', caller=None, small=None):
    positive_integer(slots, 'Admission slots')
    validate_policy(policy)
    if caller is not None:
        positive_number(caller, 'expected_peak_mb')
    if not expected:
        return
    previous = None
    previous_peak = None
    ignored = set()

    def report_ignored(message, **kwargs):
        if message not in ignored:
            print(message, **kwargs)
            ignored.add(message)

    def report_peak(message, **kwargs):
        nonlocal previous_peak
        if message != previous_peak:
            print(message, **kwargs)
            previous_peak = message

    backoff = Backoff(policy)
    estimate = RefreshedPeak()
    waiter = Waiter()
    owner = Owner(pid, expected)
    try:
        while not STOPPED and owner.running():
            stream, reason = try_admit(lock, slots, repository, kind, policy, caller, report_peak,
                                       owner_pid=pid, report_ignored=report_ignored, estimate=estimate, waiter=waiter,
                                       small=small)
            if stream is not None:
                try:
                    if STOPPED or not owner.running(fresh=True):
                        return
                    Path(ready).touch()
                    while not STOPPED and owner.running():
                        time.sleep(1)
                finally:
                    release(stream)
                return
            if reason != previous:
                print(f'Waiting for admission: {reason}', flush=True)
                previous = reason
            deadline = time.monotonic() + waiter.next_delay(backoff.delay(reason), policy)
            # No lock is retained; cancellation stays active even during long backoffs.
            while True:
                if STOPPED or not owner.running():
                    return
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    break
                time.sleep(min(1, remaining))
    finally:
        waiter.clear()


def stop(signum, frame):
    # Defer exit until the transaction finishes, so a signal cannot interrupt publication
    # or the transfer of the holder descriptor to hold()'s cleanup block.
    global STOPPED
    STOPPED = signum


if __name__ == '__main__':
    signal.signal(signal.SIGTERM, stop)
    signal.signal(signal.SIGINT, stop)
    args = sys.argv[1:] + [''] * 10
    try:
        hold(args[0], args[1], int(args[2]), args[3], int(args[4]),
             json.loads(args[5]), args[6], args[7], json.loads(args[8]) if args[8] else None, args[9] or None)
        if STOPPED:
            sys.exit(128 + STOPPED)
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        detail = str(error) if isinstance(error, ValueError) else 'Cannot access host-level admission files or commands'
        print(f'Admission failed: {detail}', file=sys.stderr, flush=True)
        sys.exit(2)
