import importlib.util
import re
import shutil
import subprocess
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location('runners', Path(__file__).with_name('check-self-hosted-runners.py'))
runners = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runners)


class RunnerPolicyTests(unittest.TestCase):
    def test_checkouts_preserve_tracked_files_and_clean_each_target(self):
        count = 0
        for workflow in (Path(__file__).parents[1] / 'workflows').glob('*.yml'):
            calls = re.findall(r'^      - uses: actions/checkout@v4\n((?:        [^\n]*\n)*)'
                               r'      - name: Remove untracked checkout state\n((?:        [^\n]*\n)*)',
                               workflow.read_text(), re.M)
            self.assertEqual(len(calls), workflow.read_text().count('uses: actions/checkout@v4'), workflow.name)
            for checkout, cleanup in calls:
                with self.subTest(workflow=workflow.name, checkout=checkout):
                    self.assertIn('          clean: false\n', checkout)
                    self.assertIn('        shell: bash\n', cleanup)
                    self.assertIn('        run: git clean -ffdx\n', cleanup)
                    for key, indent in [('if', 8), ('path', 10)]:
                        value = re.search(r'^' + ' ' * indent + key + r': (.+)$', checkout, re.M)
                        target = 'if' if key == 'if' else 'working-directory'
                        actual = re.search(r'^        ' + target + r': (.+)$', cleanup, re.M)
                        self.assertEqual(actual[1] if actual else None, value[1] if value else None)
            count += len(calls)
        self.assertEqual(count, 94)

    def test_build_server_environment_and_unconditional_post_shutdown(self):
        node = shutil.which('node')
        if not node:
            self.skipTest('Node is provided by the Actions runner')
        action = Path(__file__).parents[1] / 'actions/self-hosted-job'
        text = (action / 'index.cjs').read_text()
        self.assertIn('    configureBuildEnvironment();', text)
        self.assertIn('post-if: always()', (action / 'action.yml').read_text())
        script = r"""
const assert = require('node:assert/strict');
const fs = require('node:fs');
const vm = require('node:vm');
const source = fs.readFileSync(process.argv[1], 'utf8');
(async () => {
  for (const result of [{status: 0}, {status: 1}, {status: null, error: {code: 'ENOENT'}}]) {
    const writes = [];
    const calls = [];
    const env = {GITHUB_ENV: 'job-env', MSBUILDDISABLENODEREUSE: '0', UseSharedCompilation: 'true'};
    const sandbox = {module: {exports: {}}, process: {env},
      require: name => name === 'node:fs' ? {
        appendFileSync: (file, value) => { assert.equal(file, 'job-env'); writes.push(value); },
        existsSync: () => false, realpathSync: () => 'temp'
      } : name === 'node:child_process' ? {
        spawnSync: (command, args, options) => {
          if (command === 'ps') return {status: 1, stdout: ''};
          calls.push([command, Array.from(args)]);
          assert.equal(options.stdio, 'ignore');
          assert.equal(options.timeout, 30000);
          assert.equal(options.cwd, 'runner-temp');
          return result;
        }
      } : require(name)};
    vm.runInNewContext(source, sandbox);
    sandbox.module.exports.configureBuildEnvironment();
    assert.equal(env.MSBUILDDISABLENODEREUSE, '1');
    assert.equal(env.UseSharedCompilation, 'false');
    assert.equal(writes.join(''), 'MSBUILDDISABLENODEREUSE=1\nUseSharedCompilation=false\n');
    // No checkout or temporary directory: shutdown still runs and tolerates failure.
    Object.assign(env, {STATE_keeper: '123', STATE_keeperIdentity: 'different',
      GITHUB_WORKSPACE: 'repo', RUNNER_TEMP: 'runner-temp'});
    await sandbox.module.exports.main();
    assert.deepEqual(calls, [['dotnet', ['build-server', 'shutdown']]]);
  }
})().catch(error => { console.error(error); process.exitCode = 1; });
"""
        subprocess.run([node, '-e', script, str(action / 'index.cjs')], check=True, timeout=5)

    def test_all_workflows(self):
        count, errors = runners.check(Path(__file__).parents[1] / 'workflows')
        self.assertGreater(count, 50)
        self.assertEqual(errors, [])

    def _run_ready_handshake(self, mode):
        node = shutil.which('node')
        if not node:
            self.skipTest('Node is provided by the Actions runner')
        action = Path(__file__).parents[1] / 'actions/self-hosted-job/index.cjs'
        # Real files and the complete main/post paths; only process ancestry,
        # keeper processes and polling timers are simulated. No host slot is used.
        script = r"""
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const source = fs.readFileSync(process.argv[1], 'utf8');
const mode = process.argv[2], root = process.argv[3];
const runnerTemp = path.join(root, 'runner-temp'), sharedTmp = path.join(root, 'shared-tmp');
fs.mkdirSync(runnerTemp); fs.mkdirSync(sharedTmp);
const sentinel = path.join(sharedTmp, 'keep'); fs.writeFileSync(sentinel, 'unrelated');
const turn = () => new Promise(resolve => setImmediate(resolve));
function job(number) {
  const workspace = path.join(root, 'workspace-' + number), repo = path.join(workspace, 'repo');
  fs.mkdirSync(repo, {recursive: true});
  const untouched = path.join(repo, 'not-admitted'); fs.writeFileSync(untouched, 'keep until admitted');
  const env = {RUNNER_TEMP: runnerTemp, TMPDIR: sharedTmp, GITHUB_WORKSPACE: repo,
    RUNNER_WORKSPACE: workspace, GITHUB_STATE: path.join(root, 'state-' + number),
    GITHUB_ENV: path.join(root, 'env-' + number), ADMISSION_LOCK_DIR: path.join(root, 'locks'),
    INPUT_SLOTS: '1', 'INPUT_RESERVE-MB': '100', 'INPUT_DEFAULT-PEAK-MB': '1000',
    'INPUT_PEAK-MIN-SAMPLES': '3', 'INPUT_PEAK-HISTORY-DAYS': '30', 'INPUT_PROBE-TIMEOUT-S': '2',
    'INPUT_SLOT-POLL-S': '1', 'INPUT_MEMORY-BACKOFF-S': '[1]'};
  if (mode === 'unset') delete env.TMPDIR;
  const j = {env, repo, untouched, timers: [], messages: [], events: {}, killed: [], done: false};
  const keeper = {pid: 200 + number, on: (event, callback) => { j.events[event] = callback; },
    kill: signal => j.killed.push(signal), unref: () => { j.unref = true; }};
  const sandbox = {module: {exports: {}}, __dirname: path.dirname(process.argv[1]),
    console: {log: message => j.messages.push(message)}, setTimeout: resolve => j.timers.push(resolve),
    process: {env, ppid: 100 + number, platform: 'darwin', arch: 'arm64',
      kill: (pid, signal) => { assert.equal(pid, keeper.pid); j.killed.push(signal); }},
    require: name => name === 'node:child_process' ? {
      spawn: (command, args) => {
        assert.equal(command, 'python3'); j.ready = args[2]; return keeper;
      },
      spawnSync: (command, args) => {
        if (command === 'ps') return {status: 0, stdout: args[1] === String(100 + number)
          ? 'owner Runner.Worker' : 'keeper-' + keeper.pid};
        if (command === 'git' && mode === 'post-failure') return {status: 1};
        assert.equal(command, 'dotnet'); return {status: 0};
      }
    } : require(name)};
  vm.runInNewContext(source, sandbox);
  j.action = sandbox.module.exports;
  j.promise = j.action.main().then(() => { j.done = true; }, error => { j.done = true; j.error = error; });
  j.poll = async () => { assert.ok(j.timers.length, 'job must be polling'); j.timers.shift()(); await turn(); };
  j.grant = () => fs.writeFileSync(j.ready, '');
  j.post = async () => {
    for (const line of fs.readFileSync(env.GITHUB_STATE, 'utf8').trim().split('\n')) {
      const at = line.indexOf('='); env['STATE_' + line.slice(0, at)] = line.slice(at + 1);
    }
    await j.action.main();
  };
  return j;
}
function admitted(j) {
  assert.ifError(j.error); assert.ok(j.done); assert.ok(j.unref);
  assert.ok(j.messages.some(message => message.startsWith('Admitted')));
  assert.equal(j.env.MSBUILDDISABLENODEREUSE, '1');
  assert.equal(j.env.UseSharedCompilation, 'false');
  assert.ok(!fs.existsSync(j.untouched));
}
(async () => {
  const a = job(1);
  assert.ok(!a.done && !a.unref && fs.existsSync(a.untouched));
  if (mode === 'cancel') {
    a.events.exit(); await a.poll(); await a.promise;
    assert.match(a.error.message, /exited before acquiring/);
    assert.ok(!a.messages.some(message => message.startsWith('Admitted')));
    assert.ok(fs.existsSync(a.untouched));
    assert.ok(!fs.existsSync(path.dirname(a.ready)));
    assert.deepEqual(a.killed, ['SIGTERM']); return;
  }
  if (mode === 'shared') {
    const b = job(2);
    a.grant(); await b.poll();
    assert.ok(!b.done, 'waiting job was admitted by another keeper');
    assert.ok(!b.unref && fs.existsSync(b.untouched));
    assert.ok(!fs.existsSync(b.env.GITHUB_ENV));
    assert.ok(!b.messages.some(message => message.startsWith('Admitted')));
    await a.poll(); await a.promise; admitted(a);
    // Grant the second job independently, then clean the first while it holds.
    b.grant(); await b.poll(); await b.promise; admitted(b);
    assert.notEqual(a.ready, b.ready);
    await a.post(); assert.ok(!fs.existsSync(path.dirname(a.ready)));
    assert.ok(fs.existsSync(b.ready)); await b.post();
    assert.ok(!fs.existsSync(path.dirname(b.ready)));
    assert.deepEqual(a.killed, ['SIGTERM']); assert.deepEqual(b.killed, ['SIGTERM']);
  } else {
    a.grant(); await a.poll(); await a.promise; admitted(a);
    assert.equal(path.dirname(path.dirname(a.ready)), runnerTemp);
    if (mode === 'post-failure') {
      fs.mkdirSync(path.join(a.repo, '.git'));
      await assert.rejects(a.post(), /Checkout output cleanup failed/);
    } else await a.post();
    assert.ok(!fs.existsSync(path.dirname(a.ready)));
    assert.deepEqual(a.killed, ['SIGTERM']);
  }
  assert.equal(fs.readFileSync(sentinel, 'utf8'), 'unrelated');
})().catch(error => { console.error(error); process.exitCode = 1; });
"""
        with tempfile.TemporaryDirectory() as directory:
            subprocess.run([node, '-e', script, str(action), mode, directory], check=True, timeout=5)

    def test_own_keeper_grant_admits_and_post_removes_only_its_marker(self):
        self._run_ready_handshake('own')

    def test_shared_tmpdir_does_not_admit_another_keepers_waiting_job(self):
        self._run_ready_handshake('shared')

    def test_grant_does_not_require_tmpdir(self):
        self._run_ready_handshake('unset')

    def test_post_failure_still_removes_grant_directory_and_stops_keeper(self):
        self._run_ready_handshake('post-failure')

    def test_keeper_exit_before_grant_removes_directory_without_admitting(self):
        self._run_ready_handshake('cancel')

    def test_every_admission_requires_all_repository_policy_variables(self):
        import re
        count = 0
        for workflow in (Path(__file__).parents[1] / 'workflows').glob('*.yml'):
            text = workflow.read_text()
            calls = re.findall(r'      - uses: erniecohen/dafny/\.github/actions/self-hosted-job@[^\n]+(?:\n        [^\n]*)*', text)
            for call in calls:
                for name in ('slots', 'reserve-mb', 'default-peak-mb', 'peak-min-samples',
                             'peak-history-days', 'probe-timeout-s', 'slot-poll-s', 'memory-backoff-s',
                             'heavy-wait-max-s', 'aged-wait-s', 'aged-priority-max-s', 'night-reserve-mb', 'night-hours'):
                    variable = 'SELF_HOSTED_JOB_' + name.upper().replace('-', '_')
                    self.assertIn(name + ': ${{ vars.' + variable + ' }}', call, workflow.name)
                self.assertNotIn('MIN_FREE_PERCENT', call)
                self.assertNotIn('MAX_PRESSURE', call)
                self.assertIn("kind: ci:${{ github.workflow }}", call, workflow.name)
            count += len(calls)
        self.assertEqual(count, 85)

    def test_small_jobs_declare_their_own_name_and_peak(self):
        """Admission looks a small job up in its history by this name."""
        import re
        found = []
        for workflow in sorted((Path(__file__).parents[1] / 'workflows').glob('*.yml')):
            for job in re.split(r'^(?=  [\w-]+:\n)', workflow.read_text(), flags=re.M):
                small = re.findall(r'^          small-job: (.+)$', job, re.M)
                if small:
                    self.assertEqual(small, re.findall(r'^    name: (.+)$', job, re.M), workflow.name)
                    self.assertEqual(re.findall(r'^          expected-peak-mb: (.+)$', job, re.M), ['400'], small)
                    found.append((workflow.name, small[0]))
        self.assertEqual(found, [
            ('obligation-proofs.yml', 'Tree reuse'), ('obligation-proofs.yml', 'Verdict'),
            ('review.yml', 'Tree reuse'), ('review.yml', 'Verdicts (axioms ${{ matrix.axioms }})'),
            ('review.yml', 'Additional-axiom resource comparisons'), ('review.yml', 'Verdict')])

    def test_admission_prepares_workspace_after_acquiring_slot(self):
        action = Path(__file__).parents[1] / 'actions/self-hosted-job/index.cjs'
        text = action.read_text()
        call = 'prepareWorkspace(process.env.GITHUB_WORKSPACE, process.env.RUNNER_WORKSPACE);'
        self.assertIn(call, text)
        self.assertLess(text.index('keeper.unref();'), text.index(call))

    def test_rejects_hosted_labels_expressions_and_matrix_selectors(self):
        for label in ['ubuntu-24.04', 'macos-latest', 'windows-latest',
                      "${{ matrix.os }}", "${{ inputs.mac && 'fork-ci' || 'ubuntu-24.04' }}", '*labels']:
            with self.subTest(label=label), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                (root / 'workflow.yml').write_text(f'on: push\njobs:\n  test:\n    runs-on: {label}\n')
                self.assertEqual(len(runners.check(root)[1]), 1)

    def test_rejects_external_reusable_workflows(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'workflow.yml').write_text('on: push\njobs:\n  test:\n    uses: example/repo/.github/workflows/test.yml@main\n')
            self.assertEqual(len(runners.check(root)[1]), 1)

    def test_rejects_unbounded_checkout_and_retired_label(self):
        for prohibited in ['fetch-depth: 0', "'fetch-depth': '0'", '-'.join(('mac', 'studio'))]:
            with self.subTest(prohibited=prohibited), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                (root / 'workflow.yml').write_text('on: push\njobs:\n  test:\n    runs-on: ' +
                    runners.LABELS + '\n    # ' + prohibited + '\n')
                self.assertTrue(runners.check(root)[1])

class SolverPlatformTests(unittest.TestCase):
    def test_workflow_downloads_keep_pinned_macos_solvers(self):
        pins = {
            'z3-5.1.0-arm64-osx-13.3': '81d29e934fd863079a74af35eecaeaef8047e0e12414d33ca322b358d68383db',
            'z3-4.12.1-arm64-macos-15-bin': '5941a521e8868db9b57ed81d1cc0cc408b37e55443087bcb6eb207583b47183f',
            'z3-4.16.0-arm64-macos-15-bin': '9315fa2fb5087e3e21be98b11d58e4b443e023ed6627565c12b2f33f325f77eb',
        }
        import re
        for workflow in (Path(__file__).parents[1] / 'workflows').glob('*.yml'):
            text = workflow.read_text()
            with self.subTest(workflow=workflow.name):
                self.assertNotRegex(text, r'z3-[^\s"\']*(?:glibc|ubuntu)')
                for archive, digest in pins.items():
                    if archive in text:
                        self.assertIn(digest, text)
                self.assertNotRegex(text, r'--(?:jobs|cores) [4-9]\b')

class ParallelismPolicyTests(unittest.TestCase):
    def test_review_drivers_do_not_request_more_than_three_workers(self):
        import ast
        directory = Path(__file__).parent
        for script in directory.glob('*.py'):
            if script.name.startswith('test_'):
                continue
            tree = ast.parse(script.read_text())
            with self.subTest(script=script.name):
                for node in ast.walk(tree):
                    if isinstance(node, ast.Call):
                        for kw in node.keywords:
                            if kw.arg in ('jobs', 'cores') and isinstance(kw.value, ast.Constant) and isinstance(kw.value.value, int):
                                self.assertLessEqual(kw.value.value, 3)
                        if any(isinstance(arg, ast.Constant) and arg.value in ('--jobs', '--cores') for arg in node.args):
                            for kw in node.keywords:
                                if kw.arg == 'default' and isinstance(kw.value, ast.Constant) and isinstance(kw.value.value, int):
                                    self.assertLessEqual(kw.value.value, 3)
                    if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                        for arg, value in zip(node.args.args[-len(node.args.defaults):], node.args.defaults):
                            if arg.arg in ('jobs', 'cores') and isinstance(value, ast.Constant) and isinstance(value.value, int):
                                self.assertLessEqual(value.value, 3)
                    if isinstance(node, (ast.List, ast.Tuple)):
                        for before, after in zip(node.elts, node.elts[1:]):
                            if isinstance(before, ast.Constant) and before.value in ('--jobs', '--cores') and isinstance(after, ast.Constant):
                                if isinstance(after.value, str) and after.value.isdigit():
                                    self.assertLessEqual(int(after.value), 3)
