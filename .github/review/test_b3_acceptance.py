"""Unit tests for Scripts/b3-acceptance.py: the corpus manifest, the parsing and the soundness alarm."""
import importlib.util
import json
import os
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SPEC = importlib.util.spec_from_file_location('b3_acceptance', os.path.join(ROOT, 'Scripts', 'b3-acceptance.py'))
acceptance = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(acceptance)


def profile(*tasks):
  return [json.dumps({'ev': 'task', 'symbol': symbol, 'task': f'{name}0', 'split': 0, 'outcome': outcome})
          for symbol, name, outcome in tasks]


def run(stdout, *tasks):
  return {'stdout': stdout, 'profile': profile(*tasks)}


NATIVE = run('a.dfy(10,0): Error: a postcondition could not be proved on this return path\n'
             'a.dfy(9,12): Related location: this is the postcondition that could not be proved\n'
             'a.dfy(16,2): Error: assertion might not hold\n',
             ('P', 'P (correctness)', 'Valid'), ('Q', 'Q (correctness)', 'Invalid'), ('R', 'R (correctness)', 'Invalid'))


def no_owner(symbols, location):
  raise AssertionError('owner lookup not expected')


class CorpusTests(unittest.TestCase):
  def test_manifest(self):
    corpus = acceptance.load_corpus(os.path.join(ROOT, acceptance.CORPUS))
    self.assertGreaterEqual(len(corpus['cases']), 40)
    for case in corpus['cases']:
      self.assertTrue(os.path.exists(os.path.join(ROOT, case['path'])), case['path'])
    covered = {c for case in corpus['cases'] for c in case['categories']}
    self.assertEqual(covered, set(corpus['categories']))
    self.assertIn('git-issue-284-map', {case['id'] for case in corpus['cases']})

  def test_case_options_override_defaults(self):
    merged = acceptance.merge_options(['--type-system-refresh', '--cores:1'], ['--type-system-refresh=false'])
    self.assertEqual(merged, ['--cores:1', '--type-system-refresh=false'])


class ParsingTests(unittest.TestCase):
  def test_profile_takes_the_worst_split(self):
    lines = [json.dumps({'ev': 'task', 'symbol': 'M', 'task': f'M (correctness){i}', 'split': i, 'outcome': o})
             for i, o in enumerate(['Valid', 'TimedOut', 'Invalid'])]
    self.assertEqual(acceptance.parse_profile(lines, acceptance.NATIVE_OUTCOMES),
                     {'M (correctness)': {'symbol': 'M', 'outcome': 'failed'}})

  def test_b3_diagnostics(self):
    text = ('a.dfy(3,7): Error: The B3 backend does not support M (correctness): it contains a loop\n'
            'a.dfy(7,2): Error: The B3 backend did not prove this assertion (Unsupported: its condition is outside '
            'the supported fragment)\n'
            'a.dfy(8,2): Error: assertion might not hold\n')
    unsupported, undecided, failures = acceptance.b3_diagnostics(acceptance.parse_diagnostics(text))
    self.assertEqual(unsupported, {'M (correctness)': 'it contains a loop'})
    self.assertEqual(undecided['a.dfy(7,2)']['outcome'], 'Unsupported')
    self.assertEqual(failures, {'a.dfy(8,2)'})


class AlarmTests(unittest.TestCase):
  def test_agreement(self):
    b3 = run(NATIVE['stdout'], ('P', 'P (correctness)', 'B3 Verified'), ('Q', 'Q (correctness)', 'B3 Failed'),
             ('R', 'R (correctness)', 'B3 Failed'))
    result = acceptance.analyze(NATIVE, b3, no_owner)
    self.assertEqual([i['class'] for i in result['implementations']], ['agree-verified', 'agree-failed', 'agree-failed'])
    self.assertEqual([o['class'] for o in result['obligations']], ['agree', 'agree'])

  def test_implementation_alarm(self):
    """B3 verifies an implementation native Boogie fails."""
    b3 = run('a.dfy(10,0): Error: a postcondition could not be proved on this return path\n',
             ('P', 'P (correctness)', 'B3 Verified'), ('Q', 'Q (correctness)', 'B3 Failed'),
             ('R', 'R (correctness)', 'B3 Verified'))
    result = acceptance.analyze(NATIVE, b3, lambda symbols, location: 'R' if location == 'a.dfy(16,2)' else None)
    self.assertEqual(result['implementations'][2]['class'], 'ALARM')
    self.assertEqual(result['obligations'][1]['class'], 'ALARM')
    self.assertEqual(len(acceptance.summarize([dict(result, id='x')])['alarms']), 2)

  def test_obligation_alarm(self):
    """B3 fails the implementation, but proves an obligation native Boogie fails."""
    native = run('a.dfy(5,2): Error: assertion might not hold\na.dfy(6,2): Error: assertion might not hold\n',
                 ('Q', 'Q (correctness)', 'Invalid'))
    b3 = run('a.dfy(5,2): Error: assertion might not hold\n', ('Q', 'Q (correctness)', 'B3 Failed'))
    result = acceptance.analyze(native, b3, lambda symbols, location: 'Q')
    self.assertEqual([o['class'] for o in result['obligations']], ['agree', 'ALARM'])

  def test_unsupported_is_not_an_alarm(self):
    b3 = run('a.dfy(1,7): Error: The B3 backend does not support P (correctness): it contains a loop\n'
             'a.dfy(4,7): Error: The B3 backend does not support Q (correctness): it contains a loop\n'
             'a.dfy(16,2): Error: The B3 backend did not prove this assertion (Unsupported: outside)\n',
             ('P', 'P (correctness)', 'B3 Unsupported'), ('Q', 'Q (correctness)', 'B3 Unsupported'),
             ('R', 'R (correctness)', 'B3 Unsupported'))
    result = acceptance.analyze(NATIVE, b3, lambda symbols, location: None)
    self.assertEqual([i['class'] for i in result['implementations']],
                     ['unsupported-impl', 'unsupported-impl', 'unsupported-obligations'])
    self.assertEqual([o['class'] for o in result['obligations']], ['owner-unsupported', 'b3-unsupported'])
    self.assertEqual(acceptance.summarize([dict(result, id='x')])['alarms'], [])

  def test_failure_owned_by_an_unsupported_implementation(self):
    """A native failure in a symbol whose B3 implementation was not lowered is not attributed to B3."""
    native = run('a.dfy(5,2): Error: assertion might not hold\na.dfy(9,2): Error: assertion might not hold\n',
                 ('Q', 'Q (correctness)', 'Invalid'), ('S', 'S (correctness)', 'Invalid'))
    b3 = run('a.dfy(5,2): Error: assertion might not hold\n'
             'a.dfy(8,7): Error: The B3 backend does not support S (correctness): it contains a loop\n',
             ('Q', 'Q (correctness)', 'B3 Failed'), ('S', 'S (correctness)', 'B3 Unsupported'))
    asked = []

    def owner(symbols, location):
      asked.append((symbols, location))
      return None
    result = acceptance.analyze(native, b3, owner)
    self.assertEqual(asked, [(['Q'], 'a.dfy(9,2)')])
    self.assertEqual([o['class'] for o in result['obligations']], ['agree', 'owner-unsupported'])

  def test_weaker_is_recorded(self):
    native = run('', ('P', 'P (correctness)', 'Valid'))
    b3 = run('a.dfy(3,2): Error: assertion might not hold\n', ('P', 'P (correctness)', 'B3 Failed'))
    result = acceptance.analyze(native, b3, no_owner)
    self.assertEqual(result['implementations'][0]['class'], 'b3-weaker')
    self.assertEqual(result['b3_only_failures'], ['a.dfy(3,2)'])

  def test_missing_implementation(self):
    b3 = run('', ('P', 'P (correctness)', 'B3 Verified'))
    result = acceptance.analyze(run('', ('P', 'P (correctness)', 'Valid'), ('Q', 'Q (correctness)', 'Valid')), b3,
                                no_owner)
    self.assertEqual([i['class'] for i in result['implementations']], ['agree-verified', 'missing'])



class BaselineTests(unittest.TestCase):
  def test_masked_proof_is_a_lost_failure(self):
    """B3 proves the failing obligation at a location where it also reports an unsupported one."""
    native = run('a.dfy(5,2): Error: assertion might not hold\n', ('Q', 'Q (correctness)', 'Invalid'))
    before = acceptance.analyze(native, run('a.dfy(5,2): Error: assertion might not hold\n'
                                            'a.dfy(5,2): Error: The B3 backend did not prove this assertion '
                                            '(Unsupported: outside)\n', ('Q', 'Q (correctness)', 'B3 Failed')), no_owner)
    after = acceptance.analyze(native, run('a.dfy(5,2): Error: The B3 backend did not prove this assertion '
                                           '(Unsupported: outside)\n', ('Q', 'Q (correctness)', 'B3 Unsupported')),
                               no_owner)
    self.assertEqual(acceptance.summarize([dict(after, id='x')])['alarms'], [])
    lost_failures, lost_proofs = acceptance.compare_to_baseline([dict(before, id='x')], [dict(after, id='x')])
    self.assertEqual(lost_failures, ['x: Q (correctness) (unsupported-obligations)',
                                     'x: a.dfy(5,2) (b3-unsupported)'])
    self.assertEqual(lost_proofs, [])

  def test_unchanged_run_loses_nothing(self):
    b3 = run(NATIVE['stdout'], ('P', 'P (correctness)', 'B3 Verified'), ('Q', 'Q (correctness)', 'B3 Failed'),
             ('R', 'R (correctness)', 'B3 Failed'))
    record = dict(acceptance.analyze(NATIVE, b3, no_owner), id='x')
    self.assertEqual(acceptance.compare_to_baseline([record], [record]), ([], []))

  def test_lost_proof(self):
    before = dict(acceptance.analyze(run('', ('P', 'P (correctness)', 'Valid')),
                                     run('', ('P', 'P (correctness)', 'B3 Verified')), no_owner), id='x')
    after = dict(acceptance.analyze(run('', ('P', 'P (correctness)', 'Valid')),
                                    run('a.dfy(3,2): Error: assertion might not hold\n',
                                        ('P', 'P (correctness)', 'B3 Failed')), no_owner), id='x')
    self.assertEqual(acceptance.compare_to_baseline([before], [after]), ([], ['x: P (correctness) (b3-weaker)']))

  def test_recorded_baseline_is_clean(self):
    path = os.path.join(ROOT, 'docs', 'dev', 'b3', 'acceptance', 'baseline-p3.json')
    with open(path, encoding='utf-8') as f:
      recorded = json.load(f)
    self.assertEqual(recorded['summary']['alarms'], [])
    self.assertEqual(acceptance.summarize(recorded['cases'])['alarms'], [])
    corpus = acceptance.load_corpus(os.path.join(ROOT, acceptance.CORPUS))
    self.assertEqual([r['id'] for r in recorded['cases']], [c['id'] for c in corpus['cases']])


if __name__ == '__main__':
  unittest.main()
