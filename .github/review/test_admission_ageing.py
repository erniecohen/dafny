"""Priority of aged CI jobs: synthetic memory, injected time, temporary lock directory."""
from io import StringIO
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time
import unittest
from unittest.mock import patch

from test_admission_budget import ACTION, AdmissionFixture, POLICY, admission

AGED, WINDOW = admission.DEFAULT_AGED_WAIT_S, admission.DEFAULT_AGED_PRIORITY_MAX_S
TOTAL = 10000  # Physical MiB. With a reserve of 100, one job of up to 9900 fits an idle host.
LARGE, SMALL = 8000, 1000
START = 1000000


class AgeingFixture(AdmissionFixture):
    """Several keepers in one process: each has its own Waiter, with a synthetic PID."""

    def setUp(self):
        super().setUp()
        self.write_config(budget=10**6, slots=6)
        self.now, self.live, self.reused = START, {os.getpid()}, set()
        for name, value in (
                ('physical_mb', lambda timeout: TOTAL), ('process_tree_mb', lambda pid, timeout: 0),
                ('pid_alive', lambda pid: pid in self.live),
                ('started', lambda pid, timeout: f'{"later" if pid in self.reused else "start"} {pid}')):
            self.stack.enter_context(patch.object(admission, name, side_effect=value))
        self.stack.enter_context(patch.object(admission.time, 'time', side_effect=lambda: self.now))
        self.output = self.stack.enter_context(patch('sys.stdout', StringIO()))

    def job(self, pid):
        self.live.add(pid)
        return admission.Waiter(pid)

    def poll(self, job, mb, policy=POLICY, **kwargs):
        stream, reason = admission.try_admit(self.locks / 'active.lock', 6, 'example/repo', 'ci:small', policy,
                                             mb, owner_pid=os.getpid(), waiter=job, **kwargs)
        if stream:
            self.addCleanup(lambda: admission.release(stream) if not stream.closed else None)
        return stream, reason

    def admitted(self, job, mb, **kwargs):
        stream, reason = self.poll(job, mb, **kwargs)
        self.assertIsNone(reason)
        return stream

    def refused(self, category, job, mb, **kwargs):
        stream, reason = self.poll(job, mb, **kwargs)
        self.assertIsNone(stream, f'admitted, expected {category}')
        self.assertEqual(reason.split(':')[0], category)
        self.assert_free('budget.lock')
        self.assert_free('active.lock.5')
        return reason

    def path(self, pid):
        return self.locks / f'ci-waiting.{pid}.json'

    def record(self, pid):
        self.assertTrue(self.path(pid).exists(), 'the wait was not recorded')
        return json.loads(self.path(pid).read_text())

    def write(self, pid=501, **changes):
        self.live.add(pid)
        data = dict(pid=pid, process_started=f'start {pid}', project='p', kind='k', declared_mb=LARGE,
                    expected_mb=LARGE, waiting_since=self.now - AGED - 10, priority_since=self.now - 5, fits=True)
        data.update(changes)
        self.path(pid).write_text(json.dumps(data))
        return data


class AgedPriorityTests(AgeingFixture):
    def test_aged_large_job_is_admitted_before_later_small_ones(self):
        large, small = self.job(501), self.job(502)
        running = [self.admitted(None, 3000), self.admitted(None, 3000)]
        self.refused('memory', large, LARGE)
        self.now += AGED
        self.refused('memory', large, LARGE)
        self.assertIn('Admission priority claimed: waited_s=1800 max_s=3600', self.output.getvalue())
        for stream in running:
            self.refused('aged-waiter', small, SMALL)  # Fits, and still must wait.
            admission.release(stream)
        self.refused('aged-waiter', small, SMALL)
        self.assertTrue(self.path(501).exists())
        self.admitted(large, LARGE)
        self.assertFalse(self.path(501).exists())
        self.admitted(small, SMALL)

    def test_job_not_yet_aged_blocks_nobody(self):
        large = self.job(501)
        self.admitted(None, 3000)
        self.refused('memory', large, LARGE)
        self.now += AGED - 1
        self.refused('memory', large, LARGE)
        self.assertIsNone(self.record(501)['priority_since'])
        self.admitted(self.job(502), SMALL)
        self.now += 1
        self.refused('memory', large, LARGE)
        self.assertEqual(self.record(501)['priority_since'], self.now)
        self.assertEqual(self.record(501)['waiting_since'], START)
        self.refused('aged-waiter', self.job(503), SMALL)

    def test_dead_waiter_blocks_nobody_and_its_record_is_removed(self):
        self.write()
        self.refused('aged-waiter', None, SMALL)
        self.live.remove(501)
        self.admitted(None, SMALL)
        self.assertFalse(self.path(501).exists())

    def test_reused_pid_blocks_nobody(self):
        self.write()
        self.refused('aged-waiter', None, SMALL)
        self.reused.add(501)
        self.admitted(None, SMALL)
        # Nor does it stop another aged job from claiming.
        self.admitted(None, 3000)
        job = self.job(502)
        self.refused('memory', job, LARGE)
        self.now += AGED
        self.refused('memory', job, LARGE)
        self.assertEqual(self.record(502)['priority_since'], self.now)

    def test_job_that_can_never_fit_gets_no_priority(self):
        self.admitted(None, SMALL)
        for pid, mb, fits in ((501, TOTAL - POLICY['reserve_mb'] + 1, False), (502, TOTAL - POLICY['reserve_mb'], True)):
            job = self.job(pid)
            self.refused('memory', job, mb)
            self.assertIs(self.record(pid)['fits'], fits)
            self.now += 10 * AGED
            self.refused('memory', job, mb)
            self.assertEqual(self.record(pid)['priority_since'] is not None, fits)
            # Not even to retry sooner.
            self.assertEqual(job.next_delay(20, POLICY), POLICY['slot_poll_s'] if fits else 20)
            if not fits:
                self.admitted(self.job(503), SMALL)
        with patch.object(admission, 'physical_mb', return_value=None):
            job = self.job(504)
            job.refused(self.locks, POLICY, 'p', 'k', 1, 1)
            self.assertIs(self.record(504)['fits'], False)
        # A claim is not honored once its job no longer fits, for example after a reserve change.
        self.path(502).unlink()
        self.write(505, fits=False)
        self.admitted(None, SMALL)

    def test_window_expires_and_others_run_before_the_next_claim(self):
        large, other = self.job(501), self.job(502)
        self.admitted(None, 3000)
        self.refused('memory', large, LARGE)
        self.now += 10
        self.refused('memory', other, LARGE)
        self.now += AGED
        claimed = self.now
        self.refused('memory', large, LARGE)
        self.now = claimed + WINDOW - 1
        self.refused('aged-waiter', None, SMALL)
        self.refused('memory', large, LARGE)
        # The window is over. Nobody claims for a while, not even another aged job.
        for self.now in (claimed + WINDOW, claimed + WINDOW + AGED - 1):
            self.refused('memory', other, LARGE)
            self.refused('memory', large, LARGE)
            self.assertIsNone(self.record(502)['priority_since'])
            self.assertEqual(self.record(501)['priority_since'], claimed)
            admission.release(self.admitted(None, SMALL))
        # Then the other aged job is ahead: the first one aged afresh.
        self.now = claimed + WINDOW + AGED
        self.refused('memory', large, LARGE)
        self.assertEqual(self.record(501)['priority_since'], claimed)
        self.refused('memory', other, LARGE)
        self.assertEqual(self.record(502)['priority_since'], self.now)
        self.refused('aged-waiter', large, LARGE)

    def test_single_job_claims_again_after_ageing_afresh(self):
        large = self.job(501)
        self.admitted(None, 3000)
        self.refused('memory', large, LARGE)
        self.now += AGED
        self.refused('memory', large, LARGE)
        self.now += WINDOW + AGED
        self.refused('memory', large, LARGE)
        self.assertEqual(self.record(501)['priority_since'], self.now)
        self.assertEqual(self.record(501)['waiting_since'], START)

    def test_oldest_first_and_ties_go_to_the_lowest_pid(self):
        for offsets, first, second in (((0, 10), 501, 502), ((10, 0), 502, 501), ((0, 0), 501, 502)):
            with self.subTest(offsets=offsets):
                running = self.admitted(None, 3000)
                jobs = {501: self.job(501), 502: self.job(502)}
                base = self.now
                for pid, offset in sorted(zip(jobs, offsets), key=lambda item: item[1]):
                    self.now = base + offset
                    self.refused('memory', jobs[pid], LARGE)
                self.now = base + 10 + AGED
                self.refused('memory', jobs[second], LARGE)  # Polls first, and leaves the claim to the older job.
                self.assertIsNone(self.record(second)['priority_since'])
                self.refused('memory', jobs[first], LARGE)
                self.refused('aged-waiter', jobs[second], LARGE)
                admission.release(running)
                self.refused('aged-waiter', jobs[second], LARGE)
                stream = self.admitted(jobs[first], LARGE)
                self.refused('memory', jobs[second], LARGE)
                self.assertEqual(self.record(second)['priority_since'], self.now)
                admission.release(stream)
                admission.release(self.admitted(jobs[second], LARGE))

    def test_malformed_and_future_records_are_ignored(self):
        good = self.write()
        self.refused('aged-waiter', None, SMALL)
        cases = [b'{', b'[]', b'null', b'\xff', b'{}']
        for key, values in dict(
                pid=[502, 0, True, None, '501'], expected_mb=[0, True, None, '1', float('nan')],
                waiting_since=[None, 0, True, '1', float('nan'), self.now + 1],
                priority_since=[0, True, '1', float('inf'), self.now + 1, good['waiting_since'] - 1],
                fits=[None, 1, 'yes'], process_started=[None, 5]).items():
            cases += [json.dumps(dict(good, **{key: value})).encode() for value in values]
        cases += [json.dumps({k: v for k, v in good.items() if k != 'fits'}).encode()]
        job = self.job(503)
        for content in cases:
            with self.subTest(content=content):
                self.path(501).write_bytes(content)
                admission.release(self.admitted(job, SMALL))
                self.assertEqual(self.path(501).read_bytes(), content)
        self.path(501).unlink()
        for name in ('ci-waiting.501.json.7.tmp', 'ci-waiting.x.json', 'ci-waiting.json', 'ci-waiting.0.json',
                     f'ci-waiting.{10**30}.json'):
            (self.locks / name).write_text(json.dumps(good))
        self.admitted(job, SMALL)

    def test_unidentified_process_gets_no_priority(self):
        # A probe that fails on both sides must not count as a match.
        self.write(process_started=None)
        with patch.object(admission, 'started', return_value=None):
            self.admitted(None, SMALL)
            self.write()
            self.admitted(None, SMALL)

    def test_no_job_yields_to_itself(self):
        self.write(501)
        self.refused('aged-waiter', self.job(502), SMALL)
        self.admitted(self.job(501), SMALL)

    def test_of_two_holders_the_first_goes_on(self):
        self.admitted(None, 3000)
        jobs = {pid: self.job(pid) for pid in (501, 502)}
        for pid, job in jobs.items():
            job.record = self.write(pid, priority_since=self.now - 5 if pid == 502 else self.now - 4)
        self.refused('memory', jobs[502], LARGE)
        self.refused('aged-waiter', jobs[501], LARGE)

    def client(self, pid=601):
        """A live local client that announces that it is waiting."""
        self.live.add(pid)
        path = self.locks / f'heavy-waiting.{pid}.json'
        path.write_text(json.dumps(dict(pid=pid, declared_mb=1, waiting_since=self.now)))
        return path

    def test_every_refusal_starts_the_clock_and_none_restarts_it(self):
        running = self.admitted(None, SMALL)

        def budget(job):
            self.write_config(budget=3500)
            self.refused('budget', job, SMALL)

        def memory(job):
            self.refused('memory', job, 9500)

        def slots(job):
            self.write_config(budget=10**6, slots=1)
            self.assertEqual(self.poll(job, SMALL)[1], 'slots')

        def local_client(job):
            path = self.client()
            self.refused('local-client', job, SMALL)
            path.unlink()

        def unaccounted(job):
            sidecar = self.locks / 'active.lock.0.json'
            content = sidecar.read_bytes()
            sidecar.unlink()
            self.refused('unaccounted', job, SMALL)
            sidecar.write_bytes(content)

        def yielding(job):
            self.write(599)
            self.refused('aged-waiter', job, SMALL)
            self.path(599).unlink()

        def yielding_under_mutex(job):
            with patch.object(job, 'yield_reason', side_effect=[None, 'aged-waiter: pid=1']):
                self.refused('aged-waiter', job, SMALL)

        def mutex(job):
            held = admission.try_lock(self.locks / 'budget.lock')
            self.assertEqual(self.poll(job, SMALL)[1], 'mutex')
            held.close()

        published = budget, memory, slots, local_client, unaccounted, yielding_under_mutex
        kinds = published + (yielding, mutex)
        for number, first in enumerate(kinds):
            with self.subTest(first=first.__name__):
                pid, start = 510 + number, self.now
                job = self.job(pid)
                first(job)
                self.write_config(budget=10**6)
                self.assertEqual(self.path(pid).exists(), first in published)
                for later in kinds:
                    self.now += 60
                    later(job)
                    self.write_config(budget=10**6)
                self.assertEqual(self.record(pid)['waiting_since'], start)
                self.assertIsNone(self.record(pid)['priority_since'])
                job.clear()
                self.now += 60
                memory(job)  # A cleared wait starts a new clock.
                self.assertEqual(self.record(pid)['waiting_since'], self.now)
                job.clear()
        admission.release(running)

    def test_record_contents(self):
        self.admitted(None, SMALL)
        self.write_config(budget=3500)
        self.refused('budget', self.job(501), SMALL)
        self.assertEqual(self.record(501), dict(
            pid=501, process_started='start 501', project='example', kind='ci:small', declared_mb=3400,
            expected_mb=SMALL, waiting_since=START, priority_since=None, priority_until=None, fits=True))

    def test_claim_carries_the_end_of_its_own_window(self):
        policy = dict(POLICY, aged_priority_max_s=600)
        job, other = self.job(501), self.job(502)
        client = self.client()
        self.refused('local-client', job, SMALL, policy=policy)
        self.now += AGED
        self.refused('local-client', job, SMALL, policy=policy)
        self.assertEqual(self.record(501)['priority_until'], self.now + 600)
        client.unlink()
        self.now += 599  # The reader's own bound is longer, and does not count.
        self.refused('aged-waiter', other, SMALL)
        self.now += 1
        self.admitted(other, SMALL)

    def test_record_without_or_with_an_invalid_end(self):
        self.write()  # As an older version writes it: the reader's bound applies.
        self.refused('aged-waiter', self.job(502), SMALL)
        self.now += WINDOW
        admission.release(self.admitted(self.job(502), SMALL))
        for changes in (dict(priority_until=self.now - 5), dict(priority_until='later'), dict(priority_until=True),
                        dict(priority_until=float('inf'))):
            with self.subTest(changes):
                self.write(**changes)
                self.assertEqual(admission.waiting_ci_jobs(self.locks, 502, self.now), [])
                admission.release(self.admitted(self.job(502), SMALL))
        self.write(priority_until=self.now + 1)
        self.refused('aged-waiter', self.job(502), SMALL)
        self.write(priority_since=None, priority_until=self.now + 1)
        self.assertEqual(admission.waiting_ci_jobs(self.locks, 502, self.now), [])

    def test_job_refused_only_for_slots_ages_and_goes_first(self):
        self.write_config(budget=10**6, slots=1)
        job, later = self.job(501), self.job(502)
        running = self.admitted(None, SMALL)
        self.assertEqual(self.poll(job, SMALL)[1], 'slots')
        self.now += AGED - 1
        self.assertEqual(self.poll(job, SMALL)[1], 'slots')
        self.assertIsNone(self.record(501)['priority_since'])
        self.now += 1
        self.assertEqual(self.poll(job, SMALL)[1], 'slots')
        self.assertEqual(self.record(501)['priority_since'], self.now)
        admission.release(running)
        self.assertEqual(self.poll(later, SMALL)[1].split(':')[0], 'aged-waiter')
        self.admitted(job, SMALL)

    def test_job_behind_an_unbroken_stream_of_local_clients_claims(self):
        job = self.job(501)
        for step in range(AGED // 60):  # At every poll another client is waiting.
            client = self.client(601 + step)
            self.refused('local-client', job, SMALL)
            self.assertIsNone(self.record(501)['priority_since'])
            client.unlink()
            self.now += 60
        client = self.client(700)
        self.refused('local-client', job, SMALL)  # The claim relaxes no check, and is published.
        self.assertEqual(self.record(501)['priority_since'], self.now)
        self.assertEqual(self.record(501)['waiting_since'], START)
        self.refused('aged-waiter', self.job(502), SMALL)
        client.unlink()  # A client that honors the claim withdraws its announcement.
        self.admitted(job, SMALL)

    def test_priority_relaxes_no_check(self):
        job = self.job(501)
        running = self.admitted(None, 3000)
        self.refused('memory', job, LARGE)
        self.now += AGED
        self.refused('memory', job, LARGE)
        self.assertEqual(admission.phase(job.record, POLICY, self.now), 'priority')
        client = self.locks / 'heavy-waiting.501.json'
        client.write_text(json.dumps(dict(pid=501, declared_mb=1, waiting_since=self.now - 1)))
        self.refused('local-client', job, LARGE)
        client.unlink()
        self.write_config(budget=3500)
        self.refused('budget', job, LARGE)
        self.write_config(budget=10**6, slots=1)
        self.assertEqual(self.poll(job, LARGE)[1], 'slots')
        self.write_config(budget=10**6)
        admission.release(running)
        with patch.object(admission, 'pressure_level', return_value=4):
            self.refused('memory', job, LARGE)
        self.admitted(job, LARGE)

    def test_yielding_reads_no_history_and_takes_no_lock(self):
        self.write()
        with patch.object(admission, 'try_lock', side_effect=AssertionError('took a lock')):
            stream, reason = self.poll(self.job(502), None, estimate=lambda *args: self.fail('estimated the peak'))
        self.assertIsNone(stream)
        self.now += 5
        self.assertEqual(self.poll(self.job(502), None)[1], reason)  # Logged once, not on every poll.
        self.assertEqual(reason, f'aged-waiter: pid=501 expected_mb=8000 waiting_since={START - AGED - 10}')

    def test_claim_made_during_an_attempt_is_honored(self):
        original = admission.try_lock

        def claim_then_lock(path):
            if Path(path).name == 'budget.lock':
                self.write()
            return original(path)
        with patch.object(admission, 'try_lock', side_effect=claim_then_lock):
            self.refused('aged-waiter', self.job(502), SMALL)

    def test_policy_values_move_the_bounds(self):
        policy = dict(POLICY, aged_wait_s=30, aged_priority_max_s=7)
        large = self.job(501)
        self.admitted(None, 3000)
        self.refused('memory', large, LARGE, policy=policy)
        self.now += 30
        self.refused('memory', large, LARGE, policy=policy)
        self.now += 6
        self.refused('aged-waiter', None, SMALL, policy=policy)
        self.now += 1
        self.admitted(None, SMALL, policy=policy)
        for name in ('aged_wait_s', 'aged_priority_max_s'):
            for bad in (0, -1, True, None, float('nan'), '60'):
                with self.subTest(name=name, bad=bad), self.assertRaises(ValueError):
                    admission.validate_policy(dict(POLICY, **{name: bad}))

    def test_aged_job_polls_at_the_slot_rate_and_wakes_to_claim(self):
        policy = dict(POLICY, slot_poll_s=1)
        job = self.job(501)
        self.assertEqual(job.next_delay(60, policy), 60)
        self.admitted(None, 3000)
        self.refused('memory', job, LARGE)
        self.assertEqual(job.next_delay(60, policy), 60)
        for before, delay in ((40, 40), (.5, 1), (0, 1)):
            self.now = START + AGED - before
            self.assertEqual(job.next_delay(60, policy), delay)
        self.refused('memory', job, LARGE)
        for age, delay in ((0, 1), (WINDOW - 1, 1), (WINDOW, 60), (WINDOW + AGED, 1)):
            self.now = START + AGED + age
            self.assertEqual(job.next_delay(60, policy), delay)
        backoff = admission.Backoff(POLICY)
        backoff.delay('memory')
        backoff.delay('memory')
        self.assertEqual(backoff.delay('aged-waiter: pid=1'), POLICY['slot_poll_s'])
        self.assertEqual(backoff.delay('memory'), POLICY['memory_backoff_s'][0])

    def test_unwritable_record_does_not_fail_the_job(self):
        job = self.job(501)
        running = self.admitted(None, 3000)
        with patch.object(admission.os, 'replace', side_effect=OSError('full')):
            try:
                self.refused('memory', job, LARGE)
            except OSError:
                self.fail('an advisory record failed the job')
        self.assertEqual(list(self.locks.glob('ci-waiting*')), [])
        self.now += 5
        self.refused('memory', job, LARGE)  # Written at the next refusal, with the first time.
        self.assertEqual(self.record(501)['waiting_since'], START)
        admission.release(running)
        self.admitted(job, LARGE)

    def test_hold_uses_the_adjusted_delay_and_clears_on_error(self):
        path, delays = self.path(os.getpid()), []
        self.live.add(1)

        def refuse(*args, waiter, **kwargs):
            if delays:
                self.assertTrue(path.exists())
                raise ValueError('configuration')
            waiter.refused(self.locks, POLICY, 'p', 'k', 1, 1)
            return None, 'memory: deficit'

        with (patch.object(admission, 'identity', return_value='owner'), patch.object(admission, 'try_admit', side_effect=refuse),
              patch.object(admission.time, 'sleep', side_effect=AssertionError('slept')),
              patch.object(admission.Waiter, 'next_delay', side_effect=lambda delay, policy: delays.append(delay) or 0),
              self.assertRaises(ValueError)):
            admission.hold('lock', 'ready', 1, 'owner', 1, POLICY)
        self.assertEqual(delays, [POLICY['memory_backoff_s'][0]])
        self.assertFalse(path.exists())


class AgedProcessTests(AdmissionFixture):
    def test_real_keeper_publishes_and_removes_its_record_on_signals(self):
        # An unattainable reserve keeps the keeper waiting for memory. Its zone and locale differ
        # from this reader's, as they can between runners.
        policy = dict(POLICY, reserve_mb=10**12)
        environment = dict(os.environ, TZ='Asia/Tokyo', LC_ALL='fr_FR.UTF-8')
        owner = subprocess.run(['ps', '-p', str(os.getpid()), '-o', 'lstart=,comm='], env=environment,
                               capture_output=True, text=True, check=True, timeout=5).stdout.strip()
        for number in (signal.SIGTERM, signal.SIGINT):
            child = subprocess.Popen(
                [sys.executable, str(ACTION / 'admit.py'), str(self.locks / 'active.lock'), str(self.root / 'ready'),
                 str(os.getpid()), owner, '6', json.dumps(policy), 'ci:small', 'example/repo'],
                env=environment, stdout=subprocess.DEVNULL)
            try:
                path = self.locks / f'ci-waiting.{child.pid}.json'
                deadline = time.monotonic() + 10
                while not path.exists() and time.monotonic() < deadline:
                    time.sleep(.02)
                self.assertTrue(path.exists(), 'the keeper did not record its wait')
                data = json.loads(path.read_text())
                self.assertEqual(admission.waiting_ci_jobs(self.locks, os.getpid(), time.time()), [data])
                self.assertTrue(admission.Waiter().same_process(data, POLICY))
                child.send_signal(number)
                self.assertEqual(child.wait(timeout=15), 128 + number)
                self.assertEqual(list(self.locks.glob('ci-waiting*')), [])
            finally:
                if child.poll() is None:
                    child.kill()
                child.wait(timeout=5)


class OwnerTests(unittest.TestCase):
    """The keeper asks once a second whether its job still runs, and starts ps far less often."""

    def setUp(self):
        self.now, self.alive, self.name = 0, True, 'start'
        self.owner = admission.Owner(7, 'start')
        for target, attribute, value in ((admission.Owner, 'clock', lambda: self.now),
                                         (admission, 'pid_alive', lambda pid: self.alive)):
            patcher = patch.object(target, attribute, side_effect=value)
            patcher.start()
            self.addCleanup(patcher.stop)
        patcher = patch.object(admission, 'identity', side_effect=lambda pid: self.name)
        self.identity = patcher.start()
        self.addCleanup(patcher.stop)

    def test_ps_runs_once_per_refresh_and_a_reused_pid_is_then_noticed(self):
        for self.now in range(admission.IDENTITY_REFRESH_SECONDS):
            self.assertTrue(self.owner.running())
        self.assertEqual(self.identity.call_count, 1)
        self.name = 'later'
        self.now = admission.IDENTITY_REFRESH_SECONDS
        self.assertFalse(self.owner.running())
        self.assertFalse(self.owner.running())

    def test_a_dead_job_is_noticed_at_once(self):
        self.assertTrue(self.owner.running())
        self.alive = False
        self.assertFalse(self.owner.running())
        self.assertEqual(self.identity.call_count, 1)

    def test_a_job_replaced_before_the_first_check_or_before_admission_is_noticed(self):
        self.name = 'later'
        self.assertFalse(self.owner.running())
        self.name = 'start'
        self.assertTrue(self.owner.running())
        self.name = 'later'
        self.assertTrue(self.owner.running())
        self.assertFalse(self.owner.running(fresh=True))


if __name__ == '__main__':
    unittest.main()
