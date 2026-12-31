"""Exercise the check of a release tag's admission pins with real repositories (issue 1140)."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import textwrap
import unittest

HERE = Path(__file__).parent
SCRIPT = HERE / 'release-tag-pins.py'
MAINTENANCE = HERE.parent / 'workflows/maintenance.yml'
ACTION = 'erniecohen/dafny/.github/actions/self-hosted-job'
OLD, NEW = '1' * 40, '2' * 40
LINE = 'review/4.11.0'


def uses(ref):
    return f'jobs:\n  a:\n    steps:\n      - uses: {ref}\n        with:\n          slots: 1\n'


class PinTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix='tag-pins-')
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.origin = self.root / 'origin'
        self.origin.mkdir()
        self.git('init', '-q', '-b', LINE)
        for key, value in [('user.name', 'Pin test'), ('user.email', 'test@example.invalid'),
                           ('commit.gpgsign', 'false'), ('core.hooksPath', '/dev/null'),
                           ('uploadpack.allowAnySHA1InWant', 'true')]:
            self.git('config', key, value)
        self.old = self.commit(uses(f'{ACTION}@{OLD}'))
        self.current = self.commit(uses(f'{ACTION}@{NEW}'))

    def git(self, *args, cwd=None):
        return subprocess.check_output(['git', *args], cwd=cwd or self.origin, text=True).strip()

    def commit(self, review, other=None):
        folder = self.origin / '.github/workflows'
        folder.mkdir(parents=True, exist_ok=True)
        # By default the other workflow has the same pin.
        for name, text in [('review.yml', review), ('other.yaml', review if other is None else other)]:
            (folder / name).write_text(text)
        self.git('add', '.')
        self.git('commit', '-qm', 'Pin fixture', '--allow-empty')
        return self.git('rev-parse', 'HEAD')

    def candidate(self, *args):
        """Commit a tree, then put the line back at the current pins."""
        sha = self.commit(*args)
        self.commit(uses(f'{ACTION}@{NEW}'))
        return sha

    def clone(self, *options):
        clone = self.root / f'clone{len(list(self.root.iterdir()))}'
        subprocess.run(['git', 'clone', '-q', *options, self.origin.as_uri(), str(clone)], check=True)
        return clone

    def check(self, *args, cwd=None):
        return subprocess.run([sys.executable, str(SCRIPT), *args], cwd=cwd or self.clone(),
                              capture_output=True, text=True)

    def assert_refused(self, result, *texts):
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertEqual(result.stdout.count('\n'), 1, result.stdout)
        for text in texts:
            self.assertIn(text, result.stdout)

    def test_current_pins_pass(self):
        for args in [(), (self.current,), (self.current[:12],)]:
            with self.subTest(args=args):
                result = self.check(*args)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn(NEW, result.stdout)

    def test_older_pin_is_refused_with_what_to_do(self):
        self.assert_refused(self.check(self.old), self.old, OLD, NEW, 'review.yml and 1 more',
                            'Tag a later commit', 'update the pins on a branch', '"Release tags" in REVIEW.md')
        self.assertIn('### Release tags\n', (HERE.parents[1] / 'REVIEW.md').read_text())

    def test_one_older_pin_among_current_ones_is_refused(self):
        new = uses(f'{ACTION}@{NEW}')
        for name, args in [('other.yaml', (new, uses(f'{ACTION}@{OLD}'))),
                           ('review.yml', (new + f'      - uses: "{ACTION}@{OLD}" # old\n', new))]:
            with self.subTest(name=name):
                self.assert_refused(self.check(self.candidate(*args)), f'{OLD} in {name}')

    def test_other_references_are_refused(self):
        for ref in ['./.github/actions/self-hosted-job', f'{ACTION}@main', f'{ACTION}@{NEW[:12]}',
                    f'someone/dafny/.github/actions/self-hosted-job@{NEW}']:
            with self.subTest(ref=ref):
                self.assert_refused(self.check(self.candidate(uses(ref))), ref)

    def test_release_workflow_without_the_action_is_refused(self):
        sha = self.candidate(f'jobs: {{}}\n# - uses: {ACTION}@{NEW}\n', uses(f'{ACTION}@{NEW}'))
        self.assert_refused(self.check(sha), 'review.yml of commit', 'does not use')

    def test_line_without_one_pin_is_refused(self):
        new = uses(f'{ACTION}@{NEW}')
        for args in [(new, uses(f'{ACTION}@{OLD}')), ('jobs: {}\n',), (uses(f'{ACTION}@main'),)]:
            with self.subTest(args=args):
                self.commit(*args)
                self.assert_refused(self.check(), 'at the head of review/4.11.0 do not pin one commit')

    def test_line_is_read_from_the_remote_each_time(self):
        clone = self.clone()
        self.assertEqual(self.check(self.current, cwd=clone).returncode, 0)
        self.commit(uses(f'{ACTION}@{"3" * 40}'))
        self.assert_refused(self.check(self.current, cwd=clone), '3' * 40)

    def test_shallow_clone_fetches_an_older_commit_and_stays_shallow(self):
        self.commit(uses(f'{ACTION}@{NEW}'))
        clone = self.clone('--depth=1')
        self.assert_refused(self.check(self.old, cwd=clone), OLD)
        self.assertEqual(self.check(self.current, cwd=clone).returncode, 0)
        # Its parent, which was fetched before, is not connected to it.
        self.assertEqual(self.git('rev-list', '--count', self.current, cwd=clone), '1')

    def test_complete_clone_keeps_its_history(self):
        clone = self.clone()
        head = self.commit(uses(f'{ACTION}@{NEW}'))
        self.assertEqual(self.check(self.current, cwd=clone).returncode, 0)
        self.assertEqual(self.git('rev-parse', '--is-shallow-repository', cwd=clone), 'false')
        self.assertEqual(self.git('rev-list', '--count', head, cwd=clone), '3')

    def test_unreadable_inputs_are_refused(self):
        self.assert_refused(self.check('nonsense'), "'nonsense' is not a commit")
        self.assert_refused(self.check('--line', 'review/none'), 'the head of review/none cannot be read')

    def step(self, commit, script=None):
        """Run the workflow's own step in a depth-1 checkout of the line."""
        text = MAINTENANCE.read_text()
        body = text[text.index('        id: pins\n'):]
        body = textwrap.dedent(re.search(r'        run: \|\n((?: {10}.*\n)+)', body)[1])
        clone = self.clone('--depth=1')
        (clone / '.github/review').mkdir()
        (clone / '.github/review/release-tag-pins.py').write_text(script or SCRIPT.read_text())
        output = self.root / 'output'
        output.write_text('')
        env = {**os.environ, 'SHA': commit, 'LINE': LINE, 'GITHUB_OUTPUT': str(output)}
        result = subprocess.run(['bash', '-e', '-c', body], cwd=clone, env=env, capture_output=True, text=True)
        return result.returncode, output.read_text(), result.stdout

    def test_maintenance_step_records_a_refusal(self):
        self.assertEqual(self.step(self.current)[:2], (0, ''))
        code, output, log = self.step(self.old)
        self.assertEqual(code, 1)
        self.assertRegex(output, rf'\Averdict=refused: commit {self.old} [^\n]+\n\Z')
        self.assertIn('::error::commit', log)
        code, output, _ = self.step(self.current, 'raise SystemExit(2)\n')
        self.assertEqual((code, output.startswith('verdict=refused: the check')), (1, True))

    def test_maintenance_tags_only_after_the_check(self):
        text = MAINTENANCE.read_text()
        job = text[text.index('\n  release-tag:\n'):text.index('\n  scratch-cleanup:\n')]
        steps = re.split(r'\n      - ', job)[1:]
        pins = next(i for i, step in enumerate(steps) if '\n        id: pins\n' in step)
        commit = next(i for i, step in enumerate(steps) if 'ref: ${{ steps.commit.outputs.sha }}' in step)
        tag = next(i for i, step in enumerate(steps) if '\n        id: tag\n' in step)
        # The check comes before the checkout of a commit that may not have the script.
        self.assertLess(pins, commit)
        self.assertLess(commit, tag)
        self.assertIn('\n        if: steps.commit.outcome == \'success\'\n', steps[pins])
        for step in steps[pins + 1:tag + 1]:
            self.assertIn('\n        if: steps.pins.outcome == \'success\'\n', step + '\n')
        self.assertIn('git push origin "refs/tags/$tag"', steps[tag])
        self.assertIn('steps.pins.outputs.verdict', job)
        self.assertEqual(text.count('git push'), 1)


if __name__ == '__main__':
    unittest.main()
