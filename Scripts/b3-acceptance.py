#!/usr/bin/env python3
"""Acceptance harness for the experimental B3 backend (issue 121, milestone M6 of work package P4).

Runs every case of the acceptance corpus (docs/dev/b3/acceptance/corpus.json) twice: under native Boogie,
and under `dafny verify --verification-backend b3`. It compares the two runs per implementation and per
failed obligation, and writes a JSON record and a Markdown support matrix.

    Z3=Binaries/z3/bin/z3-5.1.0 python3 Scripts/b3-acceptance.py --output work/b3-acceptance

The soundness alarm is raised when B3 proves what native Boogie does not:
  * an implementation native Boogie fails is verified by B3; or
  * an obligation native Boogie fails, inside an implementation B3 lowered, is proved by B3 (B3 reports no
    diagnostic at its location).
With --baseline, a reference run's results.json, it also reports each failure B3 agreed on in the reference
run and no longer reports (a lost failure), and each agreed proof it no longer makes (a lost proof). A lost
failure is treated as an alarm: when B3 reports one obligation unsupported and proves another at the same
source location, only the comparison with the baseline shows the proof.
The run exits 1 when there is an alarm or a lost failure, 2 when a case could not be compared, and 0 otherwise.

Where B3 is weaker (unsupported, undecided, or failing what native Boogie proves), the matrix records it.
That is how a conservative loss of an assumption shows: the lowering drops what it cannot express, so a
proof that needs it fails under B3, never the reverse.

Both runs use the same Dafny, the same options and the same solver. Per-implementation outcomes come from
--pipeline-profile; per-obligation results come from the diagnostics. A native failure whose location B3
does not mention is attributed to its symbol by a native rerun with --filter-symbol, only when needed.
"""
import argparse
import concurrent.futures
import json
import os
import re
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CORPUS = os.path.join('docs', 'dev', 'b3', 'acceptance', 'corpus.json')
DRIVER = os.path.join('Binaries', 'net10.0', 'DafnyDriver.dll')
WORKER = os.path.join('Source', 'DafnyB3.Worker', 'bin', 'Debug', 'net10.0', 'DafnyB3.Worker.dll')
SOLVER = os.path.join('Binaries', 'z3', 'bin', 'z3-5.1.0')

DIAGNOSTIC = re.compile(r'^(?P<file>.+?)\((?P<line>\d+),(?P<col>\d+)\): (?P<kind>Error|Warning|Related location|Info)'
                        r'(?:: (?P<message>.*))?$')
UNSUPPORTED_IMPL = re.compile(r'^The B3 backend does not support (?P<name>.+?): (?P<reason>.*)$')
NOT_PROVED = re.compile(r'^The B3 backend did not prove this (?P<what>\w+) \((?P<outcome>\w+)(?:: (?P<reason>.*))?\)$')

NATIVE_OUTCOMES = {'Valid': 'verified', 'Correct': 'verified', 'Invalid': 'failed', 'Errors': 'failed'}
B3_OUTCOMES = {'B3 Verified': 'verified', 'B3 Failed': 'failed', 'B3 Unsupported': 'unsupported'}

# Implementation classes, in the order the matrix lists them.
IMPL_CLASSES = ['agree-verified', 'agree-failed', 'unsupported-impl', 'unsupported-obligations', 'b3-weaker',
                'b3-undecided', 'native-undecided', 'b3-stronger', 'missing', 'ALARM']
# Classes of an obligation native Boogie fails.
OBLIGATION_CLASSES = ['agree', 'b3-unsupported', 'b3-undecided', 'owner-unsupported', 'unresolved', 'ALARM']


def load_corpus(path):
  with open(path, encoding='utf-8') as f:
    corpus = json.load(f)
  ids = [case['id'] for case in corpus['cases']]
  if len(ids) != len(set(ids)):
    raise ValueError('duplicate case ids')
  for case in corpus['cases']:
    unknown = set(case['categories']) - set(corpus['categories'])
    if unknown:
      raise ValueError(f"{case['id']}: unknown categories {sorted(unknown)}")
  return corpus


def option_name(option):
  return re.split(r'[=:]', option, maxsplit=1)[0]


def merge_options(defaults, extra):
  """The case's options override defaults of the same name."""
  overridden = {option_name(o) for o in extra}
  return [o for o in defaults if option_name(o) not in overridden] + list(extra)


def parse_diagnostics(text):
  result = []
  for line in text.splitlines():
    match = DIAGNOSTIC.match(line.strip())
    if match:
      result.append({'file': os.path.basename(match['file']), 'line': int(match['line']), 'col': int(match['col']),
                     'kind': match['kind'], 'message': match['message'] or ''})
  return result


def location(diagnostic):
  return f"{diagnostic['file']}({diagnostic['line']},{diagnostic['col']})"


def parse_profile(lines, labels):
  """Implementation name -> normalized outcome, over all its splits."""
  splits = {}
  for line in lines:
    line = line.strip()
    if not line:
      continue
    event = json.loads(line)
    if event.get('ev') != 'task':
      continue
    task, split = event['task'], str(event.get('split', ''))
    name = task[:-len(split)] if split and task.endswith(split) else task
    outcome = labels.get(event['outcome'], 'undecided')
    splits.setdefault(name, {'symbol': event.get('symbol'), 'outcomes': []})['outcomes'].append(outcome)
  result = {}
  for name, entry in splits.items():
    outcomes = entry['outcomes']
    for worst in ('failed', 'unsupported', 'undecided'):
      if worst in outcomes:
        break
    else:
      worst = 'verified'
    result[name] = {'symbol': entry['symbol'], 'outcome': worst}
  return result


def b3_diagnostics(diagnostics):
  """Split B3's errors into unsupported implementations, undecided obligations and failures."""
  unsupported, undecided, failures = {}, {}, set()
  for d in diagnostics:
    if d['kind'] != 'Error':
      continue
    if match := UNSUPPORTED_IMPL.match(d['message']):
      unsupported[match['name']] = match['reason']
    elif match := NOT_PROVED.match(d['message']):
      undecided[location(d)] = {'what': match['what'], 'outcome': match['outcome'], 'reason': match['reason'] or ''}
    else:
      failures.add(location(d))
  return unsupported, undecided, failures


def classify_implementation(native, b3, unsupported_reason):
  if native is None or b3 is None:
    return 'missing'
  if unsupported_reason is not None:
    return 'unsupported-impl'
  if native == 'failed' and b3 == 'verified':
    return 'ALARM'
  if native == b3 and native in ('verified', 'failed'):
    return f'agree-{native}'
  if b3 == 'unsupported':
    return 'unsupported-obligations'
  if native == 'verified':
    return 'b3-weaker'
  if b3 == 'verified':
    return 'b3-stronger'
  if native == 'undecided':
    return 'native-undecided'
  return 'b3-undecided'


def analyze(native_run, b3_run, owner_of):
  """Compare the two runs of one case.

  native_run and b3_run are {'profile': [lines], 'stdout': text}. owner_of(symbols, location) returns the
  symbol among `symbols` whose native run fails at `location`, or None; it is called only when needed.
  """
  native_impls = parse_profile(native_run['profile'], NATIVE_OUTCOMES)
  b3_impls = parse_profile(b3_run['profile'], B3_OUTCOMES)
  unsupported, undecided, b3_failures = b3_diagnostics(parse_diagnostics(b3_run['stdout']))
  native_failures = sorted({location(d) for d in parse_diagnostics(native_run['stdout']) if d['kind'] == 'Error'})

  implementations = []
  for name in sorted(set(native_impls) | set(b3_impls)):
    native = native_impls.get(name, {}).get('outcome')
    b3 = b3_impls.get(name, {}).get('outcome')
    symbol = (native_impls.get(name) or b3_impls.get(name))['symbol']
    implementations.append({'name': name, 'symbol': symbol, 'native': native, 'b3': b3,
                            'class': classify_implementation(native, b3, unsupported.get(name)),
                            'unsupported': unsupported.get(name)})

  lowered = [i for i in implementations if i['class'] not in ('unsupported-impl', 'missing')]
  # Symbols that could own a native failure B3 does not mention: B3 lowered one of their implementations,
  # and native Boogie fails it.
  candidates = sorted({i['symbol'] for i in lowered if i['native'] == 'failed'})
  obligations = []
  for loc in native_failures:
    owner = None
    if loc in b3_failures:
      cls = 'agree'
    elif loc in undecided:
      cls = 'b3-unsupported' if undecided[loc]['outcome'] == 'Unsupported' else 'b3-undecided'
    elif not candidates:
      cls = 'owner-unsupported'
    else:
      owner = owner_of(candidates, loc)
      if owner is None:
        cls = 'owner-unsupported'
      elif any(i['symbol'] == owner and i['class'] == 'unsupported-impl' and i['native'] == 'failed'
               for i in implementations):
        cls = 'unresolved'
      else:
        cls = 'ALARM'
    obligations.append({'location': loc, 'class': cls, 'owner': owner,
                        'reason': undecided.get(loc, {}).get('reason')})
  b3_only = sorted(b3_failures - set(native_failures))
  return {'implementations': implementations, 'obligations': obligations, 'b3_only_failures': b3_only,
          'undecided': undecided}


def read_verification_log(path):
  """Dafny's structured verification log, and whether it could be read.

  A process stopped at the cap, or one that failed, can leave the log missing, empty or truncated. Such a log
  is no evidence: return None, with the reason, instead of raising.
  """
  if not path.is_file():
    return None, 'missing'
  text = path.read_text(encoding='utf-8', errors='replace')
  if not text.strip():
    return None, 'empty'
  try:
    data = json.loads(text)
  except ValueError as error:
    return None, f'unparsed: {error}'
  if not isinstance(data, dict):
    return None, 'unparsed: not a JSON object'
  return data, 'parsed'


def process_group(group):
  """Return the live members of a verifier's private session, with RSS in KiB."""
  rows = subprocess.check_output(['ps', '-A', '-o', 'pid=,pgid=,rss=,stat='], text=True)
  return {int(pid): int(rss) for pid, pgid, rss, status in (row.split() for row in rows.splitlines())
          if int(pgid) == group and not status.startswith('Z')}


class Runner:
  def __init__(self, args, corpus):
    self.args = args
    self.corpus = corpus
    driver = args.dafny
    driver = os.path.abspath(driver) if os.path.exists(driver) else driver
    self.dafny = ['dotnet', driver] if driver.endswith('.dll') else [driver]

  def command(self, case, backend, extra=()):
    options = merge_options(self.corpus['default_options'], case['options'])
    inputs = case.get('inputs', [case['path']])
    command = self.dafny + ['verify'] + [os.path.join(ROOT, name) for name in inputs] + options + \
      ['--solver-path', os.path.abspath(self.args.solver)] + list(extra)
    if backend == 'b3':
      command += ['--verification-backend', 'b3', '--b3-worker', os.path.abspath(self.args.worker)]
    elif case.get('explicit_native'):
      command += ['--verification-backend', 'boogie']
    return command

  def run(self, case, backend, extra=(), *, structured=False):
    with tempfile.TemporaryDirectory(prefix='b3-acceptance-') as work:
      profile = os.path.join(work, 'profile.jsonl')
      log = Path(work, 'verification.json')
      command = self.command(case, backend, extra) + ['--pipeline-profile', profile]
      if structured:
        command += ['--log-format', f'json;LogFileName={log}']
      command = [arg.replace('%t', os.path.join(work, 'lit')) for arg in command]
      start = time.monotonic()
      # Redirect to a file so a descendant keeping stdout open cannot delay cleanup.
      with tempfile.TemporaryFile() as output:
        cancel = getattr(self.args, 'cancel', None)
        if cancel is not None and cancel.is_set():
          raise ValueError('verification cancelled')
        process = subprocess.Popen(command, cwd=case.get('cwd', ROOT), stdout=output,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        peak_rss_kib = 0
        exit_code = 'timeout'
        try:
          while (structured or cancel is not None) and process.poll() is None:
            if cancel is not None and cancel.is_set():
              raise ValueError('verification cancelled')
            if structured:
              peak_rss_kib = max(peak_rss_kib, sum(process_group(process.pid).values()))
            remaining = self.args.case_timeout - (time.monotonic() - start)
            if remaining <= 0:
              raise subprocess.TimeoutExpired(command, self.args.case_timeout)
            try:
              process.wait(timeout=min(remaining, 0.25))
            except subprocess.TimeoutExpired:
              continue
          exit_code = process.wait(timeout=self.args.case_timeout)
        except subprocess.TimeoutExpired:
          pass
        finally:
          elapsed = time.monotonic() - start
          if process.poll() is None:
            process.kill()
          process.wait()
          residual = process_group(process.pid)
          remaining_pids = set(residual)
          cleanup_deadline = time.monotonic() + 1
          while residual and time.monotonic() < cleanup_deadline:
            for pid in residual:
              try:
                os.kill(pid, signal.SIGKILL)
              except ProcessLookupError:
                pass
            time.sleep(0.02)
            residual = process_group(process.pid)
            remaining_pids.update(residual)
        output.seek(0)
        stdout = output.read().decode('utf-8', errors='replace')
      lines = Path(profile).read_text(encoding='utf-8').splitlines() if os.path.exists(profile) else []
      result = {'exit': exit_code, 'stdout': stdout, 'profile': lines}
      if structured:
        verification, log_state = read_verification_log(log)
        result.update(command=command, verification=verification, verification_log=log_state,
                      process={'elapsed_seconds': elapsed, 'sampled_peak_group_rss_kib': peak_rss_kib or None,
                               'descendants_at_cleanup': sorted(remaining_pids), 'residual_pids': sorted(residual)})
      return result

  def case(self, case):
    native = self.run(case, 'native')
    b3 = self.run(case, 'b3')
    cache = {}

    def owner_of(symbols, loc):
      for symbol in symbols:
        if symbol not in cache:
          rerun = self.run(case, 'native', ['--filter-symbol', symbol + '.'])
          cache[symbol] = {location(d) for d in parse_diagnostics(rerun['stdout']) if d['kind'] == 'Error'}
        if loc in cache[symbol]:
          return symbol
      return None

    record = {'id': case['id'], 'path': case['path'], 'source': case['source'], 'categories': case['categories'],
              'options': merge_options(self.corpus['default_options'], case['options']),
              'native_exit': native['exit'], 'b3_exit': b3['exit']}
    # Exit 0 (verified) and 4 (verification errors) are comparable; anything else is not.
    if native['exit'] not in (0, 4) or b3['exit'] not in (0, 4):
      record['error'] = {'native': native['stdout'][-2000:], 'b3': b3['stdout'][-2000:]}
      return record
    record.update(analyze(native, b3, owner_of))
    return record


def compare_to_baseline(baseline_records, records):
  """What B3 reported in a reference run and no longer does.

  A lost failure is an implementation, or a native-failed obligation, on which B3 agreed with native Boogie that
  it fails, and on which it no longer reports a failure (unless that is already an alarm). It is treated like an
  alarm: it is how a proof shows when B3 also reports an unsupported obligation at the same location. A lost
  proof is an implementation both backends verified that B3 no longer verifies.
  """
  base = {r['id']: r for r in baseline_records if 'error' not in r}
  lost_failures, lost_proofs = [], []
  for r in records:
    b = base.get(r['id'])
    if b is None or 'error' in r:
      continue
    implementations = {i['name']: i for i in r['implementations']}
    obligations = {o['location']: o for o in r['obligations']}
    for i in b['implementations']:
      now = implementations.get(i['name'], {}).get('class')
      if i['class'] == 'agree-failed' and now not in ('agree-failed', 'ALARM'):
        lost_failures.append(f"{r['id']}: {i['name']} ({now})")
      if i['class'] == 'agree-verified' and now != 'agree-verified':
        lost_proofs.append(f"{r['id']}: {i['name']} ({now})")
    for o in b['obligations']:
      now = obligations.get(o['location'], {}).get('class')
      if o['class'] == 'agree' and now not in ('agree', 'ALARM'):
        lost_failures.append(f"{r['id']}: {o['location']} ({now})")
  return lost_failures, lost_proofs


def count(items, classes):
  result = {c: 0 for c in classes}
  for item in items:
    result[item['class']] += 1
  return result


def summarize(records):
  compared = [r for r in records if 'error' not in r]
  impls = [i for r in compared for i in r['implementations']]
  obligations = [o for r in compared for o in r['obligations']]
  reasons = {}
  for i in impls:
    if i['unsupported']:
      reasons[i['unsupported']] = reasons.get(i['unsupported'], 0) + 1
  for r in compared:
    for u in r['undecided'].values():
      key = f"obligation: {u['reason'] or u['outcome']}"
      reasons[key] = reasons.get(key, 0) + 1
  return {'cases': len(records), 'compared': len(compared), 'errors': [r['id'] for r in records if 'error' in r],
          'implementations': count(impls, IMPL_CLASSES), 'native_failed_obligations': count(obligations, OBLIGATION_CLASSES),
          'b3_only_failures': sum(len(r['b3_only_failures']) for r in compared),
          'alarms': [f"{r['id']}: {x.get('name') or x.get('location')}" for r in compared
                     for x in r['implementations'] + r['obligations'] if x['class'] == 'ALARM'],
          'unsupported_reasons': dict(sorted(reasons.items(), key=lambda kv: (-kv[1], kv[0])))}


SHORT = {'agree-verified': 'V=V', 'agree-failed': 'F=F', 'unsupported-impl': 'unsup', 'unsupported-obligations': 'unsup-obl',
         'b3-weaker': 'weaker', 'b3-undecided': 'b3-undec', 'native-undecided': 'nat-undec', 'b3-stronger': 'stronger',
         'missing': 'missing', 'ALARM': 'ALARM'}


def matrix(corpus, records, summary):
  lines = ['# B3 acceptance support matrix', '',
           'Per implementation: `V=V` and `F=F` agree with native Boogie; `unsup` is an implementation B3 does not lower;',
           '`unsup-obl` is one whose obligations are all outside the fragment; `weaker` fails under B3 what native proves',
           '(a conservative loss); `ALARM` is verified by B3 but not by native Boogie.', '',
           '| case | categories | ' + ' | '.join(SHORT[c] for c in IMPL_CLASSES) + ' | native failures: agree / unsup / alarm |',
           '|---|---|' + '---|' * len(IMPL_CLASSES) + '---|']
  for r in records:
    if 'error' in r:
      lines.append(f"| {r['id']} | {', '.join(r['categories'])} | not comparable: native exit {r['native_exit']}, "
                   f"b3 exit {r['b3_exit']} |")
      continue
    c = count(r['implementations'], IMPL_CLASSES)
    o = count(r['obligations'], OBLIGATION_CLASSES)
    unsup = o['b3-unsupported'] + o['owner-unsupported'] + o['unresolved'] + o['b3-undecided']
    lines.append(f"| {r['id']} | {', '.join(r['categories'])} | " + ' | '.join(str(c[k] or '') for k in IMPL_CLASSES) +
                 f" | {o['agree']} / {unsup} / {o['ALARM']} |")
  lines += ['', '## By category', '', '| category | cases | implementations | lowered | agree | alarms |', '|---|---|---|---|---|---|']
  for category in corpus['categories']:
    rs = [r for r in records if category in r['categories'] and 'error' not in r]
    impls = [i for r in rs for i in r['implementations']]
    lowered = [i for i in impls if i['class'] not in ('unsupported-impl', 'unsupported-obligations', 'missing')]
    agree = [i for i in impls if i['class'].startswith('agree')]
    alarms = [i for i in impls if i['class'] == 'ALARM'] + [o for r in rs for o in r['obligations'] if o['class'] == 'ALARM']
    lines.append(f"| {category} | {len(rs)} | {len(impls)} | {len(lowered)} | {len(agree)} | {len(alarms)} |")
  lines += ['', '## Totals', '', '| implementation class | count |', '|---|---|']
  lines += [f'| {k} | {v} |' for k, v in summary['implementations'].items()]
  lines += ['', '| native-failed obligation | count |', '|---|---|']
  lines += [f'| {k} | {v} |' for k, v in summary['native_failed_obligations'].items()]
  lines += ['', f"B3-only failures (B3 fails what native proves or does not report): {summary['b3_only_failures']}", '',
            '## Why B3 did not lower', '', '| reason | count |', '|---|---|']
  lines += [f'| {k} | {v} |' for k, v in summary['unsupported_reasons'].items()]
  lines += ['', f"Soundness alarms: {len(summary['alarms'])}"] + [f'- {a}' for a in summary['alarms']]
  if 'lost_failures' in summary:
    lines += ['', f"Compared with the baseline: {len(summary['lost_failures'])} lost failures, "
              f"{len(summary['lost_proofs'])} lost proofs"]
    lines += [f'- lost failure: {a}' for a in summary['lost_failures']]
    lines += [f'- lost proof: {a}' for a in summary['lost_proofs']]
  if summary['errors']:
    lines += ['', 'Cases that could not be compared: ' + ', '.join(summary['errors'])]
  return '\n'.join(lines) + '\n'


def main(argv=None):
  parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
  parser.add_argument('--corpus', default=os.path.join(ROOT, CORPUS))
  parser.add_argument('--dafny', default=os.path.join(ROOT, DRIVER), help='DafnyDriver.dll, or a dafny executable')
  parser.add_argument('--worker', default=os.path.join(ROOT, WORKER))
  parser.add_argument('--solver', default=os.environ.get('Z3') or os.path.join(ROOT, SOLVER))
  parser.add_argument('--output', required=True, help='directory for results.json and matrix.md')
  parser.add_argument('--jobs', type=int, default=2, help='cases run at once (default 2)')
  parser.add_argument('--case-timeout', type=int, default=900, help='seconds per run, a safety cap (default 900)')
  parser.add_argument('--baseline', help="a reference run's results.json: report what B3 no longer reports")
  parser.add_argument('--rescore', help="score a saved run's results.json again, without running Dafny")
  parser.add_argument('ids', nargs='*', help='case ids to run (default: all)')
  args = parser.parse_args(argv)
  corpus = load_corpus(args.corpus)
  cases = [c for c in corpus['cases'] if not args.ids or c['id'] in args.ids]
  if args.ids and len(cases) != len(set(args.ids)):
    parser.error(f"unknown case ids: {sorted(set(args.ids) - {c['id'] for c in cases})}")
  if args.rescore:
    with open(args.rescore, encoding='utf-8') as f:
      records = [r for r in json.load(f)['cases'] if not args.ids or r['id'] in args.ids]
  else:
    runner = Runner(args, corpus)
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
      records = list(pool.map(runner.case, cases))
  summary = summarize(records)
  if args.baseline:
    with open(args.baseline, encoding='utf-8') as f:
      summary['lost_failures'], summary['lost_proofs'] = compare_to_baseline(json.load(f)['cases'], records)
  os.makedirs(args.output, exist_ok=True)
  with open(os.path.join(args.output, 'results.json'), 'w', encoding='utf-8') as f:
    json.dump({'summary': summary, 'cases': records}, f, indent=1)
  with open(os.path.join(args.output, 'matrix.md'), 'w', encoding='utf-8') as f:
    f.write(matrix(corpus, records, summary))
  print(json.dumps({k: summary[k] for k in ('cases', 'compared', 'errors', 'implementations',
                                            'native_failed_obligations', 'b3_only_failures', 'alarms',
                                            'lost_failures', 'lost_proofs') if k in summary}, indent=1))
  return 1 if summary['alarms'] or summary.get('lost_failures') else 2 if summary['errors'] else 0


if __name__ == '__main__':
  sys.exit(main())
