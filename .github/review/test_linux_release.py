import importlib.util
from pathlib import Path
import tempfile
import unittest
import zipfile

spec = importlib.util.spec_from_file_location('linux_release', Path(__file__).with_name('check-linux-release.py'))
release = importlib.util.module_from_spec(spec)
spec.loader.exec_module(release)


class LinuxReleaseTests(unittest.TestCase):
    def fixture(self, archive, missing=None, bad_binary=None, header=None, nonexecutable=None):
        with zipfile.ZipFile(archive, 'w') as package:
            for name in release.REQUIRED - {missing}:
                entry = zipfile.ZipInfo(name)
                entry.external_attr = (0o644 if name == nonexecutable else 0o755) << 16
                good = b'\x7fELF\x02\x01' + bytes(12) + b'\x3e\x00'
                package.writestr(entry, header if name == bad_binary else good)

    def test_linux_x64_self_contained_layout(self):
        with tempfile.TemporaryDirectory() as directory:
            archive = Path(directory) / 'release.zip'
            self.fixture(archive)
            release.check(archive)

    def test_missing_native_or_worker_runtime_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            archive = Path(directory) / 'release.zip'
            for name in ['dafny/libcoreclr.so', 'dafny/b3/libcoreclr.so', 'dafny/b3/z3']:
                with self.subTest(name=name):
                    self.fixture(archive, missing=name)
                    with self.assertRaisesRegex(ValueError, 'Missing.*' + name):
                        release.check(archive)

    def test_wrong_apphost_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            archive = Path(directory) / 'release.zip'
            for name in ['dafny/dafny', 'dafny/b3/DafnyB3.Worker', 'dafny/b3/z3']:
                for header in [b'no ELF' + bytes(12) + b'\x3e\x00',
                               b'\x7fELF\x02\x01' + bytes(12) + b'\xb7\x00']:
                    with self.subTest(name=name, header=header):
                        self.fixture(archive, bad_binary=name, header=header)
                        with self.assertRaisesRegex(ValueError, 'ELF64 x86-64'):
                            release.check(archive)

    def test_unlaunchable_worker_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            archive = Path(directory) / 'release.zip'
            self.fixture(archive, nonexecutable='dafny/b3/DafnyB3.Worker')
            with self.assertRaisesRegex(ValueError, 'Worker must be executable'):
                release.check(archive)


if __name__ == '__main__':
    unittest.main()
