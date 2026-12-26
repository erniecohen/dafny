import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = Path(__file__).with_name('shallow-fetch.sh')


class ShallowFetchTests(unittest.TestCase):
    def run_script(self, failures, *arguments):
        """Run the script with a git that fails the given number of times, and a sleep that returns at once."""
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            log = directory / 'log'
            log.write_text('')
            git = directory / 'git'
            git.write_text(f'#!/bin/sh\necho "$*" >> "{log}"\n'
                           f'[ "$(wc -l < "{log}")" -gt {failures} ] || exit 128\n')
            sleep = directory / 'sleep'
            sleep.write_text('#!/bin/sh\n')
            git.chmod(0o755)
            sleep.chmod(0o755)
            environment = dict(os.environ, PATH=f'{directory}{os.pathsep}{os.environ["PATH"]}')
            status = subprocess.run(['sh', str(SCRIPT), *arguments], env=environment).returncode
            return status, log.read_text().splitlines()

    def test_success_fetches_once(self):
        self.assertEqual(self.run_script(0, 'abc'),
                         (0, ['fetch --no-tags --refmap= --depth=1 origin abc']))

    def test_depth(self):
        self.assertEqual(self.run_script(0, 'abc', '2'),
                         (0, ['fetch --no-tags --refmap= --depth=2 origin abc']))

    def test_a_transient_failure_is_retried(self):
        for failures in (1, 2):
            status, calls = self.run_script(failures, 'abc')
            self.assertEqual((status, len(calls)), (0, failures + 1))

    def test_a_lasting_failure_is_reported(self):
        status, calls = self.run_script(9, 'abc')
        self.assertEqual((status, len(calls)), (128, 3))

    def test_review_workflow_fetches_through_the_script(self):
        text = (ROOT / '.github/workflows/review.yml').read_text()
        self.assertEqual(re.findall(r'git fetch .*--depth.*', text), [])
        self.assertEqual(text.count('sh .github/review/shallow-fetch.sh '), 3)


if __name__ == '__main__':
    unittest.main()
