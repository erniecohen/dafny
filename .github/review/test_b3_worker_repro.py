import importlib.util
from pathlib import Path
import tempfile
import unittest


spec = importlib.util.spec_from_file_location(
    'b3_worker_repro', Path(__file__).with_name('check-b3-worker-repro.py'))
repro = importlib.util.module_from_spec(spec)
spec.loader.exec_module(repro)


class B3WorkerReproTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.original = Path(temporary.name) / 'original'
        self.rebuild = Path(temporary.name) / 'rebuild'
        for directory in (self.original, self.rebuild):
            directory.mkdir()
            for name in ('DafnyB3.Worker', 'DafnyB3.Worker.dll', 'z3', 'B3-LICENSE.txt'):
                (directory / name).write_bytes(name.encode('ascii'))

    def test_same_files_match(self):
        repro.compare(self.original, self.rebuild)

    def test_all_differences_are_reported(self):
        (self.rebuild / 'DafnyB3.Worker').write_bytes(b'changed')
        (self.rebuild / 'z3').chmod(0o755)
        (self.rebuild / 'B3-LICENSE.txt').unlink()
        (self.rebuild / 'extra').touch()
        with self.assertRaises(ValueError) as error:
            repro.compare(self.original, self.rebuild)
        for difference in ('DafnyB3.Worker: SHA-256', 'z3: mode', 'B3-LICENSE.txt: missing',
                           'extra: present only in the rebuild'):
            self.assertIn(difference, str(error.exception))

    def test_two_incomplete_payloads_do_not_match(self):
        for directory in (self.original, self.rebuild):
            (directory / 'DafnyB3.Worker').unlink()
        with self.assertRaisesRegex(ValueError, 'Incomplete worker payload'):
            repro.compare(self.original, self.rebuild)
