from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
LIT = HERE.parents[1] / 'Source/IntegrationTests/TestFiles/LitTests/LitTest'


class ExpectedVerdictsTests(unittest.TestCase):
    def test_the_expected_programs_are_the_suites(self):
        """The job Verdicts fails on a program without a row, and on a row whose program the suite does not run."""
        with tempfile.TemporaryDirectory() as directory:
            plan = Path(directory) / 'plan.tsv'
            subprocess.run([sys.executable, '-W', 'ignore', str(HERE / 'lit-verdicts.py'), 'plan', str(LIT), str(plan)],
                           check=True, stdout=subprocess.DEVNULL)
            planned = [line.split('\t')[0] for line in plan.read_text().splitlines()]
        for name in ('expected-verdicts.tsv', 'expected-verdicts-additional-axioms.tsv'):
            with self.subTest(name):
                expected = [line.split('\t')[0] for line in (HERE / name).read_text().splitlines()
                            if line and not line.startswith('#')]
                self.assertEqual(sorted(set(planned) - set(expected)), [], 'programs of the suite without a row')
                self.assertEqual(sorted(set(expected) - set(planned)), [], 'rows of programs outside the suite')
                self.assertEqual(len(expected), len(set(expected)), 'a program has two rows')


if __name__ == '__main__':
    unittest.main()
