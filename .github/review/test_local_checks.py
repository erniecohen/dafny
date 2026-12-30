"""Keep the local check inventory and replay commands in sync with CI."""
import io
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

SCRIPT = Path(__file__).with_name('local-checks.py').resolve()
local = SimpleNamespace(**runpy.run_path(str(SCRIPT)))
REVIEW = 'review.yml'


class LocalChecksTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sources = local.load_sources()
        cls.jobs = local.inventory(cls.sources)

    def changed_workflow(self, filename, old, new):
        sources = self.sources.copy()
        self.assertIn(old, sources[filename])
        sources[filename] = sources[filename].replace(old, new, 1)
        return local.inventory(sources)

    def test_live_inventory(self):
        self.assertEqual(local.check_coverage(self.jobs), [])
        covered = {(check.workflow, check.job, step) for check in local.CHECKS.values()
                   for step in check.steps}
        self.assertEqual(covered, {(workflow, job, step)
                                   for (workflow, job), steps in local.LOCAL.items()
                                   for step in steps})

    def test_new_command_step(self):
        jobs = self.changed_workflow(
            REVIEW, '      - name: Pipeline unit tests with Debug contract assertions\n',
            '      - run: echo new check\n      - name: Pipeline unit tests with Debug contract assertions\n')
        self.assertIn('Unclassified step: review.yml/regression-shards/run: echo new check',
                      local.check_coverage(jobs))

    def test_new_step_in_reusable_workflow(self):
        jobs = self.changed_workflow(
            'typeencoding-map.yml', '      - name: Check comparison bookkeeping\n',
            '      - name: New comparison\n        run: echo new check\n'
            '      - name: Check comparison bookkeeping\n')
        self.assertIn('Unclassified step: typeencoding-map.yml/build/New comparison',
                      local.check_coverage(jobs))

    def test_new_job_in_new_pull_request_workflow(self):
        sources = dict(self.sources, **{'extra.yaml': '''
name: Extra
on: [pull_request, workflow_dispatch]
jobs:
  new-check:
    steps:
      - run: echo new check
'''})
        self.assertIn('Unclassified job: extra.yaml/new-check',
                      local.check_coverage(local.inventory(sources)))

    def test_removed_covered_step(self):
        before, after = ('      - name: Pipeline unit tests with Debug contract assertions\n',
                         '      - name: Check that the shards partition the named regressions\n')
        step = before + self.sources[REVIEW].split(before, 1)[1].split(after, 1)[0]
        jobs = self.changed_workflow(REVIEW, step, '')
        self.assertIn('Missing local step: review.yml/regression-shards/'
                      'Pipeline unit tests with Debug contract assertions', local.check_coverage(jobs))

    def test_changed_option_on_repeated_command(self):
        jobs = self.changed_workflow(
            REVIEW, 'check-boogie-provenance.py out/dafny)',
            'check-boogie-provenance.py out/dafny --feed another-feed)')
        self.assertIn('Repeated Boogie provenance command differs: Zip', local.check_coverage(jobs))

    def test_changed_option_on_extracted_command_reaches_plan(self):
        jobs = self.changed_workflow(
            REVIEW, 'Source/DafnyPipeline.Test -c Debug', 'Source/DafnyPipeline.Test -c Release')
        replay = local.Replay(jobs, self.args(Path('output')))
        self.assertIn('Source/DafnyPipeline.Test -c Release',
                      list(replay.plan('pipeline-debug'))[0][-1][1])

    @staticmethod
    def args(out):
        return SimpleNamespace(out=out, dafny=out / 'install' / 'Dafny.dll', solvers={}, archives={})

    def test_dry_run_all_commands_are_valid_bash(self):
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory) / 'no side effects'
            replay = local.Replay(self.jobs, self.args(out))
            for name in local.CHECKS:
                with self.subTest(name=name):
                    for group in replay.plan(name):
                        for _, body, _ in group:
                            self.assertNotIn('${{', body)
                            result = subprocess.run(['bash', '-n'], input=body, text=True, capture_output=True)
                            self.assertEqual(result.returncode, 0, result.stderr)
            with patch.object(local.subprocess, 'run') as run, patch('sys.stdout', new_callable=io.StringIO):
                self.assertEqual(local.main(['run', *local.CHECKS, '--out', str(out), '--dry-run']), 0)
                run.assert_not_called()
            self.assertFalse(out.exists())

    def test_library_matrix_and_archive_conditions(self):
        groups = list(local.Replay(self.jobs, self.args(Path('output'))).plan('stdlib'))
        self.assertEqual(len(groups), 4)
        commands = ['\n'.join(body for _, body, _ in group) for group in groups]
        self.assertEqual(sum('check-binary-contents' in body for body in commands), 1)
        self.assertEqual(sum('check-orders-contents' in body for body in commands), 1)
        self.assertEqual(sum('check-binary-all' in body for body in commands), 1)
        self.assertEqual(sum('examples/nondeterministic/dfyconfig.toml' in body for body in commands), 1)
        for version in ('5.1.0', local.Replay(self.jobs, self.args(Path('output'))).harness):
            for mode in ('off', 'on'):
                self.assertEqual(sum('expected-std-verdicts-z3-$Z3V$suffix.tsv" std-verdicts.tsv' in body
                                     and f'export Z3V={version}' in body and f"--mode '{mode}'" in body
                                     for body in commands), 1)

    def test_fake_dotnet_is_sequential_and_failure_sets_exit_status(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            dotnet = root / 'dotnet'
            dotnet.write_text('''#!/bin/sh
mkdir "$FAKE_LOCK" || exit 98
printf '%s\\n' "$*" >> "$FAKE_LOG"
rmdir "$FAKE_LOCK"
case "$*" in *DafnyCore.Test*) exit 7;; esac
''')
            dotnet.chmod(0o755)
            log = root / 'invocations'
            result = subprocess.run(
                [sys.executable, str(SCRIPT), 'run', 'core-debug', 'pipeline-debug',
                 '--out', str(root / 'output directory')],
                env={**os.environ, 'PATH': str(root) + os.pathsep + os.environ['PATH'],
                     'FAKE_LOCK': str(root / 'command-active'), 'FAKE_LOG': str(log)},
                text=True, capture_output=True)
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn('exit 7', result.stdout)
            self.assertTrue(result.stdout.rstrip().endswith('exit 0'))
            first, second = log.read_text().splitlines()
            self.assertIn('Source/DafnyCore.Test -c Debug', first)
            self.assertIn('Source/DafnyPipeline.Test -c Debug', second)

    def test_runtime_make_and_dafny_launcher_with_fake_tools(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            log = root / 'invocations'
            scripts = {
                'make': '''#!/bin/sh
printf '%s\\n' "$3" "$4" "$5" >> "$FAKE_LOG"
eval "${4#DAFNY=} --version"
''',
                'dotnet': '''#!/bin/sh
printf '%s\\n' "$1" "$2" >> "$FAKE_LOG"
''',
            }
            for name, body in scripts.items():
                path = root / name
                path.write_text(body)
                path.chmod(0o755)
            dll = root / 'some install/Dafny.dll'
            result = subprocess.run(
                [sys.executable, str(SCRIPT), 'run', 'runtime-verify', 'runtime-format',
                 '--dafny', str(dll), '--z3', str(root / 'my solver'),
                 '--z3', f'{local.Replay(self.jobs, self.args(root)).harness}={root / "harness solver"}',
                 '--out', str(root / 'output directory')],
                env={**os.environ, 'PATH': str(root) + os.pathsep + os.environ['PATH'], 'FAKE_LOG': str(log)},
                text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            expected = '--type-system-refresh=true --general-traits=datatype --general-newtypes=true'
            calls = log.read_text()
            self.assertEqual(calls.count(str(dll) + '\n--version\n'), 3)
            self.assertEqual(calls.count('\ncheck-format\n'), 1)
            self.assertIn(f'VERIFY_OPTIONS={expected} --solver-path {root}/my\\ solver --cores 2', calls)
            self.assertIn(f'VERIFY_OPTIONS={expected} --solver-path {root}/harness\\ solver --cores 2', calls)

    def test_verdicts_merge_the_fake_suite_shards_before_comparing(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            fake = root / 'python3'
            fake.write_text('#!' + sys.executable + """
import sys
from pathlib import Path
script, operation, *args = sys.argv[1:]
if script.endswith('lit-verdicts.py'):
    if operation == 'plan':
        Path(args[1]).write_text('one\\ntwo\\nthree\\nfour\\n')
    if operation == 'run':
        Path(args[4]).write_text(args[4] + '\\n')
elif script.endswith('additional-axioms.py') and operation == 'gate':
    mode = args[args.index('--mode') + 1]
    wanted = [f'verdicts-{mode}-{shard}.tsv' for shard in range(4)]
    assert Path(args[2]).read_text().splitlines() == wanted
else:
    assert script.endswith(('additional-axioms.py', 'program-resources.py'))
""")
            fake.chmod(0o755)
            output = root / 'proof output'
            result = subprocess.run(
                [sys.executable, str(SCRIPT), 'run', 'verdicts', '--out', str(output),
                 '--z3', str(root / 'fake solver')],
                env={**os.environ, 'PATH': str(root) + os.pathsep + os.environ['PATH']},
                text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            for mode in ('off', 'on'):
                self.assertTrue((output / 'verdicts' / mode / 'verdicts.tsv').is_file())
