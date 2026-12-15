import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

spec = importlib.util.spec_from_file_location('in_place_translation', Path(__file__).with_name('in-place-translation.py'))
copy = importlib.util.module_from_spec(spec)
spec.loader.exec_module(copy)


class InPlaceTranslationControls(unittest.TestCase):
    def check(self, results):
        with tempfile.TemporaryDirectory() as directory:
            (Path(directory) / 'log.json').write_text(json.dumps({'verificationResults': results}))
            copy.controls(directory)

    @staticmethod
    def results(good='Valid', bad='Invalid', resources=13):
        return [{'name': name, 'vcResults': [{'outcome': outcome, 'resourceCount': resources}]} for
                name, outcome in [('B.Good', good), ('B.Bad', bad)]]

    def test_positive_and_false_assertion(self):
        self.check(self.results())

    def test_missing_or_failing_positive_is_rejected(self):
        for results in [self.results(good='Invalid'), self.results()[1:]]:
            with self.assertRaises(AssertionError):
                self.check(results)

    def test_false_assertion_must_fail(self):
        with self.assertRaises(AssertionError):
            self.check(self.results(bad='Valid'))

    def test_empty_or_solver_free_comparisons_are_rejected(self):
        for results in [[], self.results(resources=0)]:
            with self.assertRaises(AssertionError):
                self.check(results)

    def test_translate_pair_requires_the_import_closure_and_equal_text(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            calls = []

            def fake_run(cmd, cwd=None, capture_output=False, check=False):
                calls.append(cmd)
                if 'translate' in cmd:
                    bpl = next(a for a in cmd if a.startswith('--bprint:'))[len('--bprint:'):]
                    on = '--in-place-translation' in cmd
                    Path(bpl).write_bytes(self.printed[on])
                return subprocess.CompletedProcess(cmd, 0)

            original = copy.subprocess.run
            copy.subprocess.run = fake_run
            try:
                self.printed = {False: b'type Shared.D19;', True: b'type Shared.D19;'}
                copy.translate_pair(root, 'Dafny.dll', 'generator.py')
                self.assertEqual(3, len(calls))
                for printed in [{False: b'type Shared.D18;', True: b'type Shared.D18;'},
                                {False: b'type Shared.D19;', True: b'type Shared.D19; axiom true;'}]:
                    self.printed = printed
                    with self.assertRaises(AssertionError):
                        copy.translate_pair(root, 'Dafny.dll', 'generator.py')
            finally:
                copy.subprocess.run = original


if __name__ == '__main__':
    unittest.main()
