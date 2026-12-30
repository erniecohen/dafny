"""Controls for the differential corpus and outcome-difference ledger."""

import importlib.util
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import select
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location('b3_differential', ROOT / 'Scripts/b3-differential.py')
differential = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(differential)


def result(outcome, exit_code, message=''):
    return {
        'exit': exit_code,
        'stdout': message + '\nDafny program verifier finished with 1 verified, 0 errors\n',
        'profile': [],
        'verification': {'verificationResults': [{'name': 'M (correctness)', 'outcome': outcome}]},
    }


class DifferentialTests(unittest.TestCase):
    def report_exit(self, records, ledger, ids):
        with tempfile.TemporaryDirectory() as output, redirect_stdout(io.StringIO()):
            return differential.report(Path(output), records, ledger, ids, len(records))

    def test_b3_only_success_requires_exact_reviewed_row(self):
        native = result('Errors', 4, 'counterexample.dfy(1,15): Error: assertion might not hold')
        fake_worker_result = result('Verified', 0)
        cls, details = differential.classify(native, fake_worker_result, None)
        self.assertEqual(cls, differential.ONLY)
        record = {'id': 'counterexample.dfy', 'class': cls, 'variants': [{'class': cls, 'details': details}]}
        alarms, errors = differential.audit([record], {}, {'counterexample.dfy'})
        self.assertEqual([alarm['program'] for alarm in alarms], ['counterexample.dfy'])
        self.assertEqual(errors, [])
        self.assertEqual(self.report_exit([record], {}, {'counterexample.dfy'}), 1)
        row = {'program': 'counterexample.dfy', 'explanation': 'fixture',
               'reference': 'https://github.com/erniecohen/dafny/issues/744',
               'differences': differential.observed_differences(record)}
        with tempfile.TemporaryDirectory() as output:
            path = Path(output, 'ledger.json')
            path.write_text(json.dumps([row | {'reference': '#744'}]))
            with self.assertRaisesRegex(ValueError, 'needs a fork issue URL'):
                differential.load_ledger(path)
            path.write_text(json.dumps([row]))
            ledger = differential.load_ledger(path)
        ids = {'counterexample.dfy'}
        self.assertEqual(self.report_exit([record], ledger, ids), 0)
        self.assertTrue(differential.reviewed_success(record, ledger))
        wrong = {'counterexample.dfy': row | {'differences': [
            d | {'details': ['N (correctness)']} for d in row['differences']]}}
        self.assertFalse(differential.reviewed_success(record, wrong))
        alarms, errors = differential.audit([record], wrong, ids)
        self.assertEqual([alarm['program'] for alarm in alarms], ['counterexample.dfy'])
        self.assertEqual(errors, ['stale ledger row: counterexample.dfy'])
        self.assertEqual(self.report_exit([record], wrong, ids), 1)
        changed =record | {'variants': [{'class': cls, 'details': details + ['N (correctness)']}]}
        self.assertEqual(self.report_exit([changed], ledger, ids), 1)
        self.assertFalse(differential.reviewed_success(changed, ledger))
        resolved = record | {'class': differential.AGREE_PROVED,
                             'variants': [{'class': differential.AGREE_PROVED, 'details': []}]}
        self.assertEqual(differential.audit([resolved], ledger, ids)[1], ['stale ledger row: counterexample.dfy'])
        self.assertEqual(self.report_exit([resolved], ledger, ids), 1)

    def test_b3_tool_error_requires_exact_row_with_issue(self):
        detail = differential.TOOL_ERROR_DETAIL
        variant = {'class': differential.INCONCLUSIVE, 'details': [detail], 'error': differential.TOOL_ERROR}
        record = {'id': 'tool.dfy', 'class': differential.INCONCLUSIVE, 'variants': [variant]}
        ids = {'tool.dfy'}
        self.assertEqual(differential.audit([record], {}, ids)[1],
                         ['tool.dfy: ' + differential.TOOL_ERROR, 'unexplained difference: tool.dfy'])
        row = {'program': 'tool.dfy', 'explanation': 'fixture',
               'reference': 'https://github.com/erniecohen/dafny/issues/1',
               'differences': differential.observed_differences(record)}
        with tempfile.TemporaryDirectory() as output:
            path = Path(output, 'ledger.json')
            path.write_text(json.dumps([row | {'reference': 'docs/dev/b3/backend.md'}]))
            with self.assertRaisesRegex(ValueError, 'tool error needs a fork issue URL'):
                differential.load_ledger(path)
            path.write_text(json.dumps([row]))
            ledger = differential.load_ledger(path)
        self.assertEqual(self.report_exit([record], ledger, ids), 0)
        cancelled = {'id': 'tool.dfy', 'class': differential.INCONCLUSIVE,
                     'variants': [variant | {'details': ['B3: Cancelled']}]}
        # A cancellation is not a reviewed defect, even when a row matches it.
        matching = {'tool.dfy': row | {'differences': differential.observed_differences(cancelled)}}
        self.assertEqual(differential.audit([cancelled], matching, ids)[1], ['tool.dfy: ' + differential.TOOL_ERROR])
        self.assertEqual(self.report_exit([cancelled], matching, ids), 1)

    def test_deadline_entry_excuses_only_b3_at_the_cap(self):
        capped = {'class': differential.INCONCLUSIVE, 'details': ['B3: process deadline'],
                  'error': differential.DEADLINE_ERROR, 'timed_out': ['b3'], 'b3_seconds': 900.4}
        finished = {'class': differential.AGREE_PROVED, 'details': []}
        record = {'id': 'slow.dfy', 'class': differential.INCONCLUSIVE, 'variants': [finished, capped]}
        ids = {'slow.dfy'}
        row = {'program': 'slow.dfy', 'explanation': 'fixture', 'reference': 'docs/dev/b3/acceptance/deadlines.json',
               'differences': differential.observed_differences(record)}
        ledger = {'slow.dfy': row}
        entry = {'program': 'slow.dfy', 'variant': 2, 'reason': differential.DEADLINE_REASON}
        deadlines = {('slow.dfy', 2): entry}
        interrupted = 'slow.dfy: ' + differential.DEADLINE_ERROR
        self.assertEqual(differential.audit([record], ledger, ids)[1], [interrupted])
        self.assertEqual(differential.audit([record], ledger, ids, deadlines), ([], []))
        # The entry excuses only the interruption: the difference still needs its ledger row.
        self.assertEqual(differential.audit([record], {}, ids, deadlines)[1], ['unexplained difference: slow.dfy'])
        # The excuse is per invocation, and only for B3 alone at the default cap.
        other = {('slow.dfy', 1): entry | {'variant': 1}}
        self.assertEqual(differential.audit([record], ledger, ids, other)[1],
                         ['stale deadline entry: slow.dfy variant 1', interrupted])
        for change in ({'timed_out': ['native']}, {'timed_out': ['native', 'b3']}, {'b3_seconds': 120.2}):
            early = record | {'variants': [finished, capped | change]}
            self.assertEqual(differential.audit([early], ledger, ids, deadlines)[1],
                             ['stale deadline entry: slow.dfy variant 2', interrupted])
        # A listed invocation that finishes is scored normally, and its entry is stale.
        done = record | {'class': differential.AGREE_PROVED, 'variants': [finished, finished]}
        self.assertEqual(differential.audit([done], {}, ids, deadlines)[1], ['stale deadline entry: slow.dfy variant 2'])
        self.assertEqual(differential.audit([record], ledger, ids, {('slow.dfy', 3): entry | {'variant': 3}})[1],
                         ['stale deadline entry: slow.dfy variant 3', interrupted])
        self.assertEqual(differential.audit([], {}, set(), deadlines)[1],
                         ['stale deadline entry (program removed): slow.dfy variant 2'])
        # A wrong verdict is never excused, even in a listed invocation.
        alarm = record | {'variants': [finished, capped | {'class': differential.ONLY, 'details': ['M (correctness)']}]}
        self.assertEqual(len(differential.audit([alarm], ledger, ids, deadlines)[0]), 1)
        self.assertEqual(self.report_exit([record], ledger, ids), 1)
        with tempfile.TemporaryDirectory() as output, redirect_stdout(io.StringIO()):
            self.assertEqual(differential.report(Path(output), [record], ledger, ids, 1, deadlines), 0)
        # Records written before the timing fields existed carry the full process evidence.
        legacy = {key: value for key, value in capped.items() if key not in ('timed_out', 'b3_seconds')}
        legacy |= {'native': {'exit': 0}, 'b3': {'exit': 'timeout', 'process': {'elapsed_seconds': 901.0}}}
        self.assertTrue(differential.b3_exceeded_deadline(legacy))
        self.assertFalse(differential.b3_exceeded_deadline(legacy | {'b3': {'exit': 'timeout', 'process': {}}}))
        with tempfile.TemporaryDirectory() as output:
            path = Path(output, 'deadlines.json')
            for rows, message in (([entry | {'reason': 'slow'}], 'needs a variant and the reason'),
                                  ([entry | {'variant': 0}], 'needs a variant and the reason'),
                                  ([entry, entry], 'duplicate deadline entry')):
                path.write_text(json.dumps(rows))
                with self.assertRaisesRegex(ValueError, message):
                    differential.load_deadlines(path)
            path.write_text(json.dumps([entry]))
            self.assertEqual(differential.load_deadlines(path), deadlines)

    def test_one_b3_only_implementation_fails_a_mixed_program(self):
        native = result('Errors', 4, 'input.dfy(1,15): Error: assertion might not hold')
        b3 = result('Verified', 4, 'input.dfy(8,15): Error: assertion might not hold')
        for run, outcome in ((native, 'Errors'), (b3, 'Failed')):
            run['verification']['verificationResults'].append({'name': 'N (correctness)', 'outcome': outcome})
        self.assertEqual(differential.classify(native, b3, None),
                         (differential.ONLY, ['M (correctness)']))

    def test_inconclusive_is_distinct_from_failed(self):
        native = result('Errors', 4, 'input.dfy(1,15): Error: assertion might not hold')
        b3 = result('Inconclusive', 4, 'input.dfy(1,15): Error: assertion might not hold')
        self.assertEqual(differential.classify(native, b3, lambda *_: None)[0], differential.INCONCLUSIVE)

    def test_unsupported_is_distinct_from_inconclusive(self):
        native = result('Correct', 0)
        b3 = result('Unsupported', 4, 'input.dfy(1,15): Error: The B3 backend does not support M: a polymorphic map')
        self.assertEqual(differential.classify(native, b3, None), (differential.UNSUPPORTED, ['a polymorphic map']))

    def test_missing_log_is_not_agreement(self):
        native = result('Correct', 0)
        b3 = result('Verified', 0)
        b3['verification'] = None
        with self.assertRaisesRegex(ValueError, 'missing structured verification log'):
            differential.classify(native, b3, None)

    def test_unreadable_log_is_recorded_and_never_a_pass(self):
        # cli/defaultTimeLimit.dfy: a run stopped at the cap left an empty JSON log, which crashed the runner.
        runner = differential.acceptance.Runner(SimpleNamespace(dafny=sys.executable, case_timeout=0.5),
                                                 {'default_options': []})

        def fake(content, exit_code, sleep=0):
            program = ('import sys, time\n'
                       'log = sys.argv[sys.argv.index("--log-format") + 1].split("LogFileName=", 1)[1]\n'
                       f'content = {content!r}\n'
                       'if content is not None: open(log, "w").write(content)\n'
                       'print("Dafny program verifier finished with 1 verified, 0 errors", flush=True)\n'
                       f'time.sleep({sleep}); sys.exit({exit_code})\n')
            runner.command = lambda *_: [sys.executable, '-c', program]
            return runner.run({}, 'b3', structured=True)

        # Control: the fake writes a log that the runner reads.
        good = '{"verificationResults": [{"name": "M (correctness)", "outcome": "Correct"}]}'
        run = fake(good, 0)
        self.assertEqual(run['verification_log'], 'parsed')
        self.assertEqual(run['verification'], json.loads(good))
        for content, state in ((None, 'missing'), ('', 'empty'), (good[:30], 'unparsed: ')):
            run = fake(content, 0)
            self.assertIsNone(run['verification'])
            self.assertTrue(run['verification_log'].startswith(state), run['verification_log'])
            with self.assertRaisesRegex(ValueError, r'missing structured verification log \(B3: ' + state):
                differential.classify(result('Correct', 0), run, None)
        capped = fake('', 0, sleep=30)
        self.assertEqual((capped['exit'], capped['verification_log']), ('timeout', 'empty'))

        # Through the program loop: both runs stay in the record, and a capped
        # or unreadable run is never an agreement.
        def program_record(native, b3):
            fixture = SimpleNamespace(args=SimpleNamespace(measure=False),
                                      run=lambda case, backend, *_, **__: dict({'native': native, 'b3': b3}[backend]))
            return differential.run_program(fixture, {'id': 'x.dfy', 'groups': ['lit'],
                                                      'variants': [{'inputs': ['x.dfy'], 'options': []}]})
        native = result('Correct', 0)
        record = program_record(native, capped)
        item, = record['variants']
        self.assertEqual((item['class'], item['details'], item['error'], item['timed_out']),
                         (differential.INCONCLUSIVE, ['B3: process deadline'], differential.DEADLINE_ERROR, ['b3']))
        self.assertEqual(item['b3']['verification_log'], 'empty')
        for side in ('native', 'b3'):
            unreadable = fake(good[:30], 0)
            pair = (unreadable, result('Verified', 0)) if side == 'native' else (native, unreadable)
            item, = program_record(*pair)['variants']
            self.assertNotIn('class', item)
            self.assertIn('missing structured verification log', item['error'])
            self.assertEqual(item[side]['verification_log'][:10], 'unparsed: ')
        # Control: readable logs on both sides agree.
        self.assertEqual(program_record(native, result('Verified', 0))['class'], differential.AGREE_PROVED)

    def test_option_rejection_without_location_is_shared(self):
        # github-issue-241-resolution-options.dfy: both backends reject the options before resolution.
        message = 'Error: --resolution-threads requires --type-system-refresh.\n'
        native = {'exit': 2, 'stdout': message, 'profile': [], 'verification': None}
        self.assertEqual(differential.classify(native, dict(native), None),
                         (differential.AGREE_FAILED, ['shared frontend rejection']))
        # Controls: different rejections, or a usage error, are not agreement.
        with self.assertRaisesRegex(ValueError, 'unexpected verifier exit pair 2, 2'):
            differential.classify(native, native | {'stdout': 'Error: another rejection\n'}, None)
        with self.assertRaisesRegex(ValueError, 'unexpected verifier exit pair 2, 2'):
            differential.classify(native | {'stdout': ''}, native | {'stdout': ''}, None)
        with self.assertRaisesRegex(ValueError, 'unexpected verifier exit pair 1, 1'):
            differential.classify(native | {'exit': 1}, native | {'exit': 1}, None)
        # github-issue-241-translation-workers.dfy: a command-line rejection that the RUN line expects.
        usage = {'exit': 1, 'stdout': '--translation-workers must be a positive integer.\n', 'profile': [],
                 'verification': None}
        self.assertEqual(differential.classify(usage, dict(usage), None, 1),
                         (differential.AGREE_FAILED, ['shared command-line rejection']))
        # Controls: without that expectation, or with different output, exit code 1 is not agreement.
        with self.assertRaisesRegex(ValueError, 'unexpected verifier exit pair 1, 1'):
            differential.classify(usage, dict(usage), None)
        with self.assertRaisesRegex(ValueError, 'unexpected verifier exit pair 1, 1'):
            differential.classify(usage, usage | {'stdout': 'Usage: other\n'}, None, 1)
        capability = usage | {'stdout': 'CLI: Error: --verification-backend b3 cannot be combined with --x\n'}
        self.assertEqual(differential.classify(usage, capability, None, 1)[0], differential.UNSUPPORTED)
        path = differential.LIT / 'example.dfy'
        variant, = differential.lit_variants(path, '%exits-with 1 %verify "%s" 2> "%t"')
        self.assertEqual(variant['expected_exit'], 1)
        variant, = differential.lit_variants(path, '%exits-with 2 %verify "%s"')
        self.assertNotIn('expected_exit', variant)

    def test_descriptor_redirection_is_not_an_argument(self):
        # github-issue-241-translation-workers.dfy: `2> "%t"` passed a stray `2` to Dafny.
        path = differential.LIT / 'example.dfy'
        variant, = differential.lit_variants(path, '%exits-with 1 %verify --translation-workers 0 "%s" 2> "%t.zero.out"')
        self.assertEqual(variant['options'][-2:], ['--translation-workers', '0'])
        variant, = differential.lit_variants(path, '%verify "%s" 2>&1 > "%t"')
        self.assertEqual(variant['inputs'], [path.relative_to(ROOT).as_posix()])
        # Control: a number separated from the redirection stays an argument.
        variant, = differential.lit_variants(path, '%verify --verification-time-limit 0 "%s" > "%t"')
        self.assertEqual(variant['options'][-2:], ['--verification-time-limit', '0'])

    def test_fixture_from_an_earlier_run_line_is_excluded(self):
        # comp/separate-compilation/standard-libaries/user.dfy reads Outputs.doo, which line 2 builds.
        path = differential.LIT / 'comp/separate-compilation/standard-libaries/user.dfy'
        variants, _, exclusions = differential.file_variants(path, path.read_text(encoding='utf-8'))
        inputs = [variant['inputs'] for variant in variants]
        self.assertEqual(inputs, [[path.with_name('Inputs').joinpath('library.dfy').relative_to(ROOT).as_posix()]])
        fixture = 'verification needs a fixture that an earlier RUN line generates: '
        self.assertEqual({(row['line'], row['reason']) for row in exclusions},
                         {(line, fixture + path.with_name('Outputs.doo').relative_to(ROOT).as_posix()) for line in (3, 8)})
        # The library that `build -t:lib` writes beside its source, without --output.
        text = ('// RUN: %baredafny build %args -t:lib %S/Inputs/library.dfy\n'
                '// RUN: %baredafny build %args -t:lib %s --library %S/Inputs/library.doo\n')
        _, _, exclusions = differential.file_variants(path, text)
        self.assertEqual([row['line'] for row in exclusions], [2])
        self.assertTrue(exclusions[0]['reason'].startswith(fixture))
        # The fixture is excluded even when a stale copy exists, as library.dfy does here.
        library = path.with_name('Inputs') / 'library.dfy'
        with self.assertRaisesRegex(ValueError, 'earlier RUN line generates'):
            differential.lit_variants(path, '%verify "%s" --library "%S/Inputs/library.dfy"', frozenset({library}))
        # Controls: a checked-in library, or an output of a later line, is not a fixture; a missing one is missing.
        text = ('// RUN: %verify "%s" --library "%S/Inputs/library.dfy"\n'
                '// RUN: %build --no-verify -t:lib "%S/Inputs/library.dfy" --output "%S/Inputs/library"\n'
                '// RUN: %verify "%s" --library "%S/Inputs/absent.doo"\n')
        variants, _, exclusions = differential.file_variants(path, text)
        self.assertEqual(len(variants), 1)
        self.assertEqual([(row['line'], row['reason'].split(':')[0]) for row in exclusions],
                         [(3, 'verification input is missing')])
        self.assertNotIn('--translate-standard-library=false',
                         differential.lit_variants(path, '%run "%s" --translate-standard-library=false')[0]['options'])

    def test_ledger_is_exact(self):
        diff = {'class': differential.UNSUPPORTED, 'details': ['a polymorphic map']}
        record = {'id': 'input.dfy', 'class': diff['class'], 'variants': [diff]}
        row = {'differences': [{'variant': 1, **diff}], 'explanation': 'Polymorphic map', 'reference': '#121'}
        ids = {'input.dfy', 'another.dfy'}
        self.assertEqual(differential.audit([record], {}, ids)[1], ['unexplained difference: input.dfy'])
        self.assertEqual(differential.audit([record], {'input.dfy': row}, ids), ([], []))
        self.assertEqual(differential.audit([record], {'input.dfy': row, 'another.dfy': row}, ids), ([], []))
        agreement = {'id': 'input.dfy', 'class': differential.AGREE_PROVED,
                     'variants': [{'class': differential.AGREE_PROVED, 'details': []}]}
        self.assertEqual(differential.audit([agreement], {'input.dfy': row}, ids)[1], ['stale ledger row: input.dfy'])
        changed = {'id': 'input.dfy', 'variants': [diff | {'details': ['a backward goto']}]}
        self.assertEqual(differential.audit([changed], {'input.dfy': row}, ids)[1], ['stale ledger row: input.dfy'])
        self.assertEqual(differential.audit([], {'removed.dfy': row}, ids)[1],
                         ['stale ledger row (program removed): removed.dfy'])
        self.assertEqual(self.report_exit([record], {}, ids), 1)
        self.assertEqual(self.report_exit([record], {'input.dfy': row}, ids), 0)
        self.assertEqual(self.report_exit([agreement], {'input.dfy': row}, ids), 1)

    def test_select_and_shard_partition_programs(self):
        programs = {str(i): {'id': str(i), 'groups': ['lit']} for i in range(50)}
        shards = [differential.select(programs, ['lit'], None, (index, 4), None) for index in range(4)]
        self.assertCountEqual([row['id'] for shard in shards for row in shard], programs.keys())
        self.assertEqual(len(differential.select(programs, ['lit'], ['1*'], (0, 1), 2)), 2)
        self.assertEqual(differential.select(programs, ['stdlib'], None, (0, 1), None), [])

    def test_run_line_preserves_inputs_and_verifier_settings(self):
        path = differential.LIT / 'name with space' / 'example.dfy'
        variants = differential.lit_variants(path,
            '! %verify --solver-path "%review-z3" --cores 3 --filter-symbol "A method" "%s" &> "%t"')
        self.assertEqual(len(variants), 1)
        self.assertEqual(variants[0]['inputs'], [path.relative_to(ROOT).as_posix()])
        self.assertIn('--cores:2', variants[0]['options'])
        self.assertEqual(variants[0]['options'][-2:], ['--filter-symbol', 'A method'])

    def test_resolver_wrapper_runs_both_modes_and_honors_no_verify(self):
        path = differential.LIT / 'example.dfy'
        variants = differential.lit_variants(path, '%testDafnyForEachResolver "%s"')
        self.assertEqual(len(variants), 2)
        self.assertIn('--type-system-refresh=false', variants[0]['options'])
        self.assertIn('--type-system-refresh', variants[1]['options'])
        self.assertEqual(differential.lit_variants(path, '%run --no-verify "%s"'), [])
        self.assertEqual(differential.lit_variants(path, '%testDafnyForEachResolver "%s" -- --no-verify'), [])

    def test_file_options_do_not_become_verification_roots(self):
        path = differential.LIT / 'example.dfy'
        variant, = differential.lit_variants(path,
            '%verify --filter-position-batch "%s" --library "%S/library.dfy" "%s"')
        self.assertEqual(variant['inputs'], [path.relative_to(ROOT).as_posix()])
        self.assertEqual(variant['options'][-4:],
                         ['--filter-position-batch', str(path), '--library', str(path.parent / 'library.dfy')])

    def test_compiler_wrapper_uses_the_run_lines_file(self):
        path = differential.LIT / 'example.dfy'
        variant, = differential.lit_variants(path, '%testDafnyForEachCompiler "%S/other.dfy"')
        self.assertEqual(variant['inputs'], [path.with_name('other.dfy').relative_to(ROOT).as_posix()])

    def test_b3_run_arguments_are_replaced_symmetrically(self):
        path = differential.LIT / 'example.dfy'
        native, = differential.lit_variants(path, '%verify "%s"')
        b3, = differential.lit_variants(path,
            '%verify --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s"')
        self.assertEqual(native, b3)

    def test_run_additional_inputs_preserve_only_dafny_sources(self):
        path = differential.LIT / 'example.dfy'
        variant, = differential.lit_variants(path,
            '%run --target cpp "%s" --input ExternDefs.h --input=other.dfy --include-runtime')
        self.assertEqual(variant['inputs'], [p.relative_to(ROOT).as_posix()
                                           for p in (path, path.with_name('other.dfy'))])
        self.assertNotIn('--input', variant['options'])
        self.assertNotIn('--include-runtime', variant['options'])
        variant, = differential.lit_variants(path, '%baredafny build --compile-suffix --target=rs "%s"')
        self.assertNotIn('--compile-suffix', variant['options'])

    def test_legacy_run_line_with_modern_verification_equivalents(self):
        path = differential.LIT / 'example.dfy'
        variant, = differential.lit_variants(path,
            '%dafny /compile:0 /autoTriggers:0 /restartProver /dprint:"%t.dfy" "%s" > "%t"')
        self.assertEqual(variant['inputs'], [path.relative_to(ROOT).as_posix()])
        self.assertIn('--manual-triggers=true', variant['options'])
        self.assertIn('--boogie=/restartProver', variant['options'])
        self.assertIn('--type-system-refresh=false', variant['options'])
        self.assertEqual(differential.lit_variants(path, '%dafny /noVerify "%s"'), [])
        with self.assertRaisesRegex(ValueError, 'legacy option verifySnapshots'):
            differential.lit_variants(path, '%dafny /verifySnapshots:2 "%s"')

    def test_timeout_reaps_the_verifier_and_its_children(self):
        runner = differential.acceptance.Runner(SimpleNamespace(dafny=sys.executable, case_timeout=0.5),
                                                 {'default_options': []})
        child = 'import time; time.sleep(30)'
        program = (
            'import subprocess, sys, time\n'
            f'print(subprocess.Popen([sys.executable, "-c", {child!r}]).pid, flush=True)\n'
            'time.sleep(30)\n'
        )
        runner.command = lambda *_: [sys.executable, '-c', program]
        run = runner.run({}, 'b3', structured=True)
        self.assertEqual(run['exit'], 'timeout')
        self.assertIn(int(run['stdout']), run['process']['descendants_at_cleanup'])
        self.assertEqual(run['process']['residual_pids'], [])

    def test_solver_probe_forwards_stream_and_counts_checks(self):
        probe = ROOT / 'Scripts/b3-differential-probe.py'
        echo = 'import sys; sys.stdout.buffer.write(sys.stdin.buffer.read())'
        smt = b'; (check-sat) in a comment\n(assert true)\n(check-sat)\n(check-sat-assuming (true))\n'
        with tempfile.TemporaryDirectory() as directory:
            completed = subprocess.run([sys.executable, str(probe), 'solver', directory,
                                        sys.executable, '-c', echo, '-in'],
                                       input=smt, capture_output=True, timeout=10, check=True)
            self.assertEqual(completed.stdout, smt)
            receipt, = Path(directory).glob('solver-*.json')
            self.assertEqual(json.loads(receipt.read_text())['checks'], 2)
            self.assertFalse(list(Path(directory).glob('*.pending')))

    def test_solver_probe_exposes_child_eof_before_input_closes(self):
        probe = ROOT / 'Scripts/b3-differential-probe.py'
        solver = 'import sys; sys.stdin.buffer.readline()'
        with tempfile.TemporaryDirectory() as directory:
            command = [sys.executable, str(probe), 'solver', directory, sys.executable, '-c', solver, '-in']
            with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as process:
                try:
                    process.stdin.write(b'(exit)\n')
                    process.stdin.flush()
                    self.assertTrue(select.select([process.stdout], [], [], 5)[0])
                    self.assertEqual(process.stdout.read(), b'')
                finally:
                    process.stdin.close()
                self.assertEqual(process.wait(timeout=5), 0)


if __name__ == '__main__':
    unittest.main()
