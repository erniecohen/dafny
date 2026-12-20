import importlib.util
import os
from pathlib import Path
from subprocess import CompletedProcess
import unittest


script = Path(__file__).resolve().parents[2] / 'Scripts' / 'check-b3-install.py'
spec = importlib.util.spec_from_file_location('b3_install', script)
install = importlib.util.module_from_spec(spec)
spec.loader.exec_module(install)


class B3InstallTests(unittest.TestCase):
    def test_success_requires_one_completed_proof_and_zero_exit(self):
        for code, output in [(0, '0 verified, 0 errors'), (0, '11 verified, 0 errors'),
                             (4, '1 verified, 0 errors')]:
            with self.subTest(code=code, output=output), self.assertRaises(ValueError):
                install.check_result('proof', CompletedProcess([], code, output))

    def test_failure_requires_nonzero_exit_diagnostic_and_no_verification(self):
        diagnostic = 'worker not found'
        controls = [(0, diagnostic), (4, 'unrelated failure'),
                    (4, f'{diagnostic}\n1 verified, 1 error'), (-9, diagnostic)]
        for code, output in controls:
            with self.subTest(code=code, output=output), self.assertRaises(ValueError):
                install.check_result('failure', CompletedProcess([], code, output), diagnostic)

    @unittest.skipUnless(os.environ.get('B3_RELEASE_ZIP'), 'requires a built release zip')
    def test_unpacked_release(self):
        install.install_check(Path(os.environ['B3_RELEASE_ZIP']))


if __name__ == '__main__':
    unittest.main()
