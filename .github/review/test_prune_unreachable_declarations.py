import importlib.util
from pathlib import Path
import subprocess
import tempfile
import unittest

spec = importlib.util.spec_from_file_location('prune_unreachable_declarations',
                                              Path(__file__).with_name('prune-unreachable-declarations.py'))
prune = importlib.util.module_from_spec(spec)
spec.loader.exec_module(prune)

FULL_2 = b'type Shared.D0; type Shared.D1; axiom a;'
FULL_20 = b'type Shared.D0; type Shared.D1; type Shared.D19;'
PRUNED = b'type Shared.D0;'


class PruneUnreachableDeclarationsControls(unittest.TestCase):
    def sizes(self, printed):
        with tempfile.TemporaryDirectory() as directory:
            calls = []

            def fake_run(cmd, cwd=None, capture_output=False, check=False):
                calls.append(cmd)
                if 'translate' in cmd:
                    bpl = next(a for a in cmd if a.startswith('--bprint:'))[len('--bprint:'):]
                    datatypes = 20 if 'repro-20' in str(cwd) else 2
                    Path(bpl).write_bytes(printed[datatypes, '--prune-unreachable-declarations' in cmd])
                return subprocess.CompletedProcess(cmd, 0)

            original = prune.subprocess.run
            prune.subprocess.run = fake_run
            try:
                prune.sizes(Path(directory), 'Dafny.dll', 'generator.py')
            finally:
                prune.subprocess.run = original
            return calls

    @staticmethod
    def printed():
        return {(2, False): FULL_2, (20, False): FULL_20, (2, True): PRUNED, (20, True): PRUNED}

    def test_a_pruned_program_that_does_not_grow(self):
        self.assertEqual(6, len(self.sizes(self.printed())))

    def test_rejections(self):
        cases = [
            {(20, False): b'type Shared.D0;'},                      # the full program lacks the closure
            {(20, True): b'type Shared.D2;', (2, True): b'type Shared.D2;'},  # the leaf's datatype is gone
            {(20, True): b'type Shared.D0; type Shared.D1;'},       # an unreached datatype kept
            {(20, True): b'type Shared.D0; axiom b;'},              # grows with the imported module
            {(2, True): PRUNED + b'x' * 100, (20, True): PRUNED + b'x' * 100},  # nothing dropped
        ]
        for case in cases:
            printed = self.printed()
            printed.update(case)
            with self.subTest(case=case), self.assertRaises(AssertionError):
                self.sizes(printed)


if __name__ == '__main__':
    unittest.main()
