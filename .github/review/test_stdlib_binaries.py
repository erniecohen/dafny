"""Exercise the Makefiles' freshness gates with controlled compiler output."""
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest
import zipfile

ROOT = Path(__file__).resolve().parents[2]
MAKEFILE = ROOT / 'Source/DafnyStandardLibraries/src/Std/TargetSpecific/Makefile'
MAIN_MAKEFILE = ROOT / 'Source/DafnyStandardLibraries/Makefile'
TARGETS = ('notarget', 'cs', 'java', 'js', 'go', 'py')
MANIFEST = 'solver_version = "5.1.0"\nhidden-no-verify = false\n'
MAIN_MANIFEST = ('dafny_version = "4.11.0.0"\nsolver_identifier = "Z3"\nsolver_version = "5.1.0"\n'
                 '[options]\nhidden-no-verify = false\ntrack-print-effects = true\n')


class StandardLibraryBinaryTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.target = self.root / 'src/Std/TargetSpecific'
        self.target.mkdir(parents=True)
        shutil.copyfile(MAKEFILE, self.target / 'Makefile')
        (self.root / 'binaries').mkdir()
        (self.root / 'build').mkdir()
        # The stub stands in for compilation only. make, unzip, diff and grep are real.
        self.compiler = self.root / 'compiler.py'
        self.compiler.write_text('''import pathlib, sys, zipfile
assert "--solver-path=pinned-z3" in sys.argv
output = next(arg.split(":", 1)[1] for arg in sys.argv if arg.startswith("--output:"))
source = pathlib.Path(output).name
with zipfile.ZipFile(output, "w") as archive:
    archive.writestr("manifest.toml", pathlib.Path("manifest").read_text())
    archive.writestr("program", pathlib.Path("source-" + source).read_text())
''')
        (self.target / 'manifest').write_text(MANIFEST)
        for target in TARGETS:
            self.archive(target)
            (self.target / ('source-' + self.filename(target))).write_text('current program\n')

    @staticmethod
    def filename(target):
        return 'DafnyStandardLibraries-' + target + '.doo'

    def archive(self, target, manifest=MANIFEST, program='current program\n'):
        with zipfile.ZipFile(self.root / 'binaries' / self.filename(target), 'w') as archive:
            archive.writestr('manifest.toml', manifest)
            archive.writestr('program', program)

    def check(self):
        return subprocess.run([
            'make', 'check-binary-all',
            'DAFNY=' + shlex.join([sys.executable, str(self.compiler)]),
            'VERIFY_OPTIONS=--solver-path=pinned-z3',
        ], cwd=self.target, capture_output=True, text=True)

    def test_current_binaries_pass(self):
        result = self.check()
        self.assertEqual(0, result.returncode, result.stdout + result.stderr)
        for target in TARGETS:
            self.assertTrue((self.root / 'build' / self.filename(target)).exists())

    def test_old_solver_fails_for_every_target(self):
        for target in TARGETS:
            with self.subTest(target=target):
                self.archive(target, manifest=MANIFEST.replace('5.1.0', '4.12.1'))
                result = self.check()
                self.assertNotEqual(0, result.returncode)
                self.assertIn('solver_version', result.stdout)
                self.archive(target)

    def test_changed_source_fails_for_every_target(self):
        for target in TARGETS:
            with self.subTest(target=target):
                source = self.target / ('source-' + self.filename(target))
                source.write_text('changed source program\n')
                result = self.check()
                self.assertNotEqual(0, result.returncode)
                self.assertIn('changed source program', result.stdout)
                source.write_text('current program\n')

    def test_unverified_binaries_fail_even_if_they_match(self):
        manifest = MANIFEST.replace('hidden-no-verify = false', 'hidden-no-verify = true')
        (self.target / 'manifest').write_text(manifest)
        for target in TARGETS:
            self.archive(target, manifest=manifest)
        result = self.check()
        self.assertNotEqual(0, result.returncode)
        self.assertIn('ERROR: doo file built with --hidden-no-verify', result.stdout)

    def test_ci_checks_with_pinned_solver_and_default_axioms(self):
        workflow = (ROOT / '.github/workflows/review.yml').read_text()
        job = workflow.split('\n  stdlib:\n', 1)[1].split('\n  axiom-resources:\n', 1)[0]
        step = job.split('      - name: Check target-specific library binaries\n', 1)[1].split('      - ', 1)[0]
        self.assertIn("if: matrix.z3 == '5.1.0' && matrix.axioms == 'off'", step)
        self.assertIn('check-binary-all', step)
        self.assertIn('DAFNY="$PWD/out/dafny/Dafny"', step)
        self.assertIn('--solver-path $Z3', step)
        self.assertNotIn('NO_VERIFY=true', step)


class MainLibraryBinaryTests(unittest.TestCase):
    """check-binary-contents, which rebuilds the main archive without verification."""
    SOURCE = 'lemma L() {\n  assert ValidChange();\n}\n'

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        shutil.copyfile(MAIN_MAKEFILE, self.root / 'Makefile')
        (self.root / 'binaries').mkdir()
        # The stub stands in for compilation only. As Dafny does without verification, it
        # records hidden-no-verify = true and names no solver.
        self.compiler = self.root / 'compiler.py'
        self.compiler.write_text('''import pathlib, sys, zipfile
assert "--solver-path=pinned-z3" in sys.argv
assert "--hidden-no-verify=true" in sys.argv
output = next(arg.split(":", 1)[1] for arg in sys.argv if arg.startswith("--output:"))
manifest = "".join(line for line in pathlib.Path("manifest").read_text().splitlines(True)
                   if not line.startswith("solver_"))
with zipfile.ZipFile(output, "w") as archive:
    archive.writestr("manifest.toml", manifest.replace("verify = false", "verify = true"))
    archive.writestr("program", pathlib.Path("source").read_text())
''')
        (self.root / 'manifest').write_text(MAIN_MANIFEST)
        (self.root / 'source').write_text(self.SOURCE)
        self.archive()

    def archive(self, manifest=MAIN_MANIFEST, program=SOURCE, extra=()):
        # A fixed old date: only contents may count.
        with zipfile.ZipFile(self.root / 'binaries/DafnyStandardLibraries.doo', 'w') as archive:
            for name, text in (('manifest.toml', manifest), ('program', program), *extra):
                archive.writestr(zipfile.ZipInfo(name, (2001, 2, 3, 4, 5, 6)), text)

    def check(self):
        return subprocess.run([
            'make', 'check-binary-contents',
            'DAFNY=' + shlex.join([sys.executable, str(self.compiler)]),
            'VERIFY_OPTIONS=--solver-path=pinned-z3',
        ], cwd=self.root, capture_output=True, text=True)

    def assert_differs(self, file, *texts):
        result = self.check()
        self.assertNotEqual(0, result.returncode, result.stdout)
        self.assertIn('ERROR: binaries/DafnyStandardLibraries.doo does not match its sources', result.stdout)
        self.assertIn('update-binary', result.stdout)
        report = result.stdout.split('ERROR: ', 1)[1]
        for name in ('manifest.toml', 'program'):
            (self.assertIn if name == file else self.assertNotIn)('/' + name, report)
        for text in texts:
            self.assertIn(text, result.stdout)

    def test_current_binary_passes(self):
        result = self.check()
        self.assertEqual(0, result.returncode, result.stdout + result.stderr)

    def test_changed_proof_step_fails(self):
        (self.root / 'source').write_text(self.SOURCE.replace('ValidChange()', 'Ensures(t, result)'))
        self.assert_differs('program', 'assert ValidChange();', 'assert Ensures(t, result);')

    def test_changed_archive_fails(self):
        self.archive(program=self.SOURCE.replace('  assert ValidChange();\n', ''))
        self.assert_differs('program', 'assert ValidChange();')

    def test_other_solver_fails(self):
        self.archive(manifest=MAIN_MANIFEST.replace('5.1.0', '4.12.1'))
        self.assert_differs('manifest.toml', '4.12.1', '5.1.0')

    def test_changed_option_entry_fails(self):
        self.archive(manifest=MAIN_MANIFEST.replace('print-effects = true', 'print-effects = false'))
        self.assert_differs('manifest.toml', 'track-print-effects = false')

    def test_missing_manifest_entry_fails(self):
        self.archive(manifest=MAIN_MANIFEST.replace('solver_version = "5.1.0"\n', ''))
        self.assert_differs('manifest.toml', 'solver_version')

    def test_unverified_committed_binary_fails(self):
        self.archive(manifest=MAIN_MANIFEST.replace('verify = false', 'verify = true'))
        self.assert_differs('manifest.toml', 'hidden-no-verify = true')

    def test_extra_file_fails(self):
        self.archive(extra=[('termination-contracts.json', '{}')])
        result = self.check()
        self.assertNotEqual(0, result.returncode)
        self.assertIn('termination-contracts.json', result.stdout.split('ERROR: ', 1)[1])

    def test_leftovers_of_an_earlier_check_do_not_count(self):
        self.archive(extra=[('termination-contracts.json', '{}')])
        self.assertNotEqual(0, self.check().returncode)
        self.archive()
        result = self.check()
        self.assertEqual(0, result.returncode, result.stdout + result.stderr)

    def test_failed_rebuild_fails(self):
        self.compiler.write_text('raise SystemExit(3)')
        self.assertNotEqual(0, self.check().returncode)

    def test_ci_checks_after_verification_with_pinned_solver(self):
        workflow = (ROOT / '.github/workflows/review.yml').read_text()
        job = workflow.split('\n  stdlib:\n', 1)[1].split('\n  axiom-resources:\n', 1)[0]
        before, after = job.split('      - name: Check the main and orders library binaries\n', 1)
        self.assertIn('      - name: Verify\n', before)
        step = after.split('      - ', 1)[0]
        self.assertIn("if: matrix.z3 == '5.1.0' && matrix.axioms == 'off'", step)
        self.assertNotIn('continue-on-error', step)
        self.assertIn('make -k -C Source/DafnyStandardLibraries check-binary-contents check-orders-contents', step)
        self.assertIn('DAFNY="$PWD/out/dafny/Dafny"', step)
        self.assertIn('--solver-path $Z3', step)


ORDERS_MANIFEST = '''doo_file_version = "2.0"
dafny_version = "4.11.0.0"
solver_identifier = "Z3"
solver_version = "5.1.0"
[options]
hidden-no-verify = false
[modular_termination]
fork_build_id = "old build"
solver_sha256 = "old binary"
[modular_termination.semantic_options]
allow-axioms = "false"
[[modular_termination.exports]]
module = "Std.Termination.Orders"
contract_sha256 = "237b"
'''


class OrdersLibraryBinaryTests(unittest.TestCase):
    """check-orders-contents, which rebuilds the orders archive with verification."""
    FILES = {'manifest.toml': ORDERS_MANIFEST, 'program': 'module Orders { lemma L() { assert P(); } }\n',
             'termination-contracts.json': '{"interface": "lemma L()"}\n'}

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        shutil.copyfile(MAIN_MAKEFILE, self.root / 'Makefile')
        for directory in ('binaries', 'rebuild'):
            (self.root / directory).mkdir()
        self.compiler = self.root / 'compiler.py'
        self.compiler.write_text('''import pathlib, sys, zipfile
assert "--solver-path=pinned-z3" in sys.argv
assert "--hidden-no-verify=false" in sys.argv
assert "orders/dfyconfig.toml" in sys.argv
output = next(arg.split(":", 1)[1] for arg in sys.argv if arg.startswith("--output:"))
with zipfile.ZipFile(output, "w") as archive:
    for file in pathlib.Path("rebuild").iterdir():
        archive.writestr(file.name, file.read_text())
''')
        # Another build of Dafny, with a new option, writes another record.
        self.rebuild('manifest.toml', ORDERS_MANIFEST.replace('old', 'new').replace(
            'allow-axioms = "false"\n', 'allow-axioms = "false"\nnew-option = "false"\n'))
        for name in ('program', 'termination-contracts.json'):
            self.rebuild(name, self.FILES[name])
        self.archive()

    def rebuild(self, name, text):
        (self.root / 'rebuild' / name).write_text(text)

    def archive(self, changes=()):
        with zipfile.ZipFile(self.root / 'binaries/DafnyStandardLibraries-orders.doo', 'w') as archive:
            for name, text in {**self.FILES, **dict(changes)}.items():
                if text is not None:
                    archive.writestr(name, text)

    def check(self):
        return subprocess.run([
            'make', 'check-orders-contents',
            'DAFNY=' + shlex.join([sys.executable, str(self.compiler)]),
            'VERIFY_OPTIONS=--solver-path=pinned-z3',
        ], cwd=self.root, capture_output=True, text=True)

    def assert_fails(self, *texts):
        result = self.check()
        self.assertNotEqual(0, result.returncode, result.stdout)
        report = result.stdout.split('ERROR: binaries/DafnyStandardLibraries-orders.doo ', 1)[1]
        self.assertIn('update-orders', report)
        for text in texts:
            self.assertIn(text, report)

    def manifest(self, old, new):
        self.assertIn(old, ORDERS_MANIFEST)
        self.archive({'manifest.toml': ORDERS_MANIFEST.replace(old, new)})

    def test_current_binary_with_another_builds_record_passes(self):
        result = self.check()
        self.assertEqual(0, result.returncode, result.stdout + result.stderr)

    def test_changed_source_fails(self):
        self.rebuild('program', 'module Orders { lemma L() { assert Q(); } }\n')
        self.assert_fails('/program')

    def test_changed_archive_fails_for_every_file(self):
        for name in ('program', 'termination-contracts.json'):
            with self.subTest(name=name):
                self.archive({name: 'edited\n'})
                self.assert_fails('/' + name)

    def test_changed_manifest_outside_the_record_fails(self):
        for old, new in (('"5.1.0"', '"4.12.1"'), ('"Z3"', '"other"'), ('no-verify = false', 'no-verify = true'),
                         ('"237b"', '"0000"'), ('"Std.Termination.Orders"', '"Std.Other"')):
            with self.subTest(new=new):
                self.manifest(old, new)
                self.assert_fails('/manifest.toml')

    def test_unexpected_table_of_the_record_fails(self):
        self.archive({'manifest.toml': ORDERS_MANIFEST + '[[modular_termination.premises]]\nid = "P"\n'})
        self.assert_fails('/manifest.toml')

    def test_missing_record_fails(self):
        self.archive({'manifest.toml': ORDERS_MANIFEST.split('[modular_termination]')[0]})
        self.assert_fails('no modular termination record')

    def test_extra_or_missing_file_fails(self):
        for change in ({'extra.json': '{}'}, {'termination-contracts.json': None}):
            with self.subTest(change=change):
                self.archive(change)
                self.assert_fails(next(iter(change)))

    def test_failed_rebuild_fails(self):
        self.compiler.write_text('raise SystemExit(3)')
        self.assertNotEqual(0, self.check().returncode)


if __name__ == '__main__':
    unittest.main()
