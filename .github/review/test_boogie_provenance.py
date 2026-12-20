"""The global-packages guard of Scripts/fetch-boogie-packages.sh, the bundled-Boogie
provenance check, and the release build's private package folder (issue 733)."""
import hashlib
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
import zipfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
spec = importlib.util.spec_from_file_location('provenance', HERE / 'check-boogie-provenance.py')
provenance = importlib.util.module_from_spec(spec)
spec.loader.exec_module(provenance)

COMMIT = '9687b10068385531bd84c50c224de963ddb66dc7'
OTHER = '0123456789abcdef0123456789abcdef01234567'
VERSION = '3.5.5-review.cd626498'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def attribute(text):
    """A custom-attribute blob with one string argument and no named arguments."""
    data = text.encode('ascii')
    return b'\x01\x00' + bytes([len(data)]) + data + b'\x00\x00'


def nupkg(version=VERSION, commit=COMMIT):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'p.nupkg'
        with zipfile.ZipFile(path, 'w') as handle:
            handle.writestr('Boogie.ExecutionEngine.nuspec',
                            f'<package><metadata><id>Boogie.ExecutionEngine</id>'
                            f'<version>{version}</version><repository type="git" '
                            f'url="https://example.invalid/boogie" commit="{commit}" />'
                            '</metadata></package>')
        return path.read_bytes()


class FetchGuardTests(unittest.TestCase):
    """Runs a copy of the fetch script whose feed already holds every pinned package."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / 'repo'
        (self.root / 'Scripts').mkdir(parents=True)
        shutil.copy(REPO / 'Scripts/fetch-boogie-packages.sh', self.root / 'Scripts')
        self.packages = {f'Boogie.{part}.{VERSION}.nupkg': f'{part} bytes'.encode()
                         for part in ['Core', 'ExecutionEngine']}
        feed = self.root / 'Binaries/boogie-packages'
        feed.mkdir(parents=True)
        lines = []
        for name, data in self.packages.items():
            (feed / name).write_bytes(data)
            lines.append(f'{sha(data)}  {name}\n')
        (self.root / 'Scripts/boogie-packages.sha256').write_text(''.join(lines))
        self.cache = Path(self.tmp.name) / 'nuget-packages'
        self.cache.mkdir()

    def tearDown(self):
        self.tmp.cleanup()

    def entry(self, name, data):
        lid, lversion = name[:-len(f'.{VERSION}.nupkg')].lower(), VERSION.lower()
        folder = self.cache / lid / lversion
        folder.mkdir(parents=True)
        (folder / f'{lid}.{lversion}.nupkg').write_bytes(data)
        return folder

    def fetch(self, cache=True):
        env = dict(os.environ)
        env.pop('NUGET_PACKAGES', None)
        if cache:
            env['NUGET_PACKAGES'] = str(self.cache)
        else:
            env['HOME'] = str(self.cache.parent / 'home')
        return subprocess.run(['sh', str(self.root / 'Scripts/fetch-boogie-packages.sh')],
                              env=env, capture_output=True, text=True)

    def test_empty_cache_passes(self):
        result = self.fetch()
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_matching_entries_pass(self):
        for name, data in self.packages.items():
            self.entry(name, data)
        result = self.fetch()
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_altered_entry_fails_naming_package_and_folder_and_keeps_it(self):
        name = f'Boogie.ExecutionEngine.{VERSION}.nupkg'
        folder = self.entry(name, b'a pre-merge build with the same version')
        result = self.fetch()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(name, result.stderr)
        self.assertIn(f'remove {folder}', result.stderr)
        self.assertTrue(folder.is_dir())

    def test_entry_without_package_fails(self):
        name = f'Boogie.Core.{VERSION}.nupkg'
        folder = self.entry(name, b'')
        next(folder.glob('*.nupkg')).unlink()
        result = self.fetch()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(f'remove {folder}', result.stderr)

    def test_default_folder_is_under_home(self):
        home = self.cache.parent / 'home'
        folder = home / '.nuget/packages/boogie.core' / VERSION
        folder.mkdir(parents=True)
        (folder / f'boogie.core.{VERSION}.nupkg').write_bytes(b'stale')
        result = self.fetch(cache=False)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(str(folder), result.stderr)


class ProvenanceTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def bundle(self, *stamps):
        folder = self.root / 'dafny'
        folder.mkdir(exist_ok=True)
        content = b'MZ' + b''.join(b'padding' + attribute(s) for s in stamps)
        (folder / 'Boogie.ExecutionEngine.dll').write_bytes(content)
        return folder

    def pin(self, data):
        feed = self.root / 'feed'
        feed.mkdir(exist_ok=True)
        name = f'Boogie.ExecutionEngine.{VERSION}.nupkg'
        (feed / name).write_bytes(data)
        sums = self.root / 'sums'
        sums.write_text(f'{sha(b"core")}  Boogie.Core.{VERSION}.nupkg\n'
                        f'{sha(data)}  {name}\n')
        return sums, feed

    def test_pinned_commit_passes(self):
        folder = self.bundle('3.5.5.0', f'{VERSION}+{COMMIT}')
        self.assertEqual(provenance.check(folder, VERSION, COMMIT), f'{VERSION}+{COMMIT}')

    def test_wrong_commit_fails(self):
        folder = self.bundle(f'{VERSION}+{OTHER}')
        with self.assertRaisesRegex(ValueError, OTHER):
            provenance.check(folder, VERSION, COMMIT)

    def test_wrong_version_fails(self):
        folder = self.bundle(f'3.5.5-review.00000000+{COMMIT}')
        with self.assertRaisesRegex(ValueError, 'pinned Boogie package'):
            provenance.check(folder, VERSION, COMMIT)

    def test_missing_or_ambiguous_stamp_fails(self):
        with self.assertRaisesRegex(ValueError, 'one informational version'):
            provenance.check(self.bundle('3.5.5.0'), VERSION, COMMIT)
        with self.assertRaisesRegex(ValueError, 'one informational version'):
            provenance.check(self.bundle(f'{VERSION}+{COMMIT}', f'{VERSION}+{OTHER}'),
                             VERSION, COMMIT)

    def test_pin_comes_from_the_checked_nuspec(self):
        sums, feed = self.pin(nupkg())
        package = provenance.pinned_package(sums, feed)
        self.assertEqual(provenance.pinned_identity(package), (VERSION, COMMIT))

    def test_unpinned_package_bytes_are_rejected(self):
        sums, feed = self.pin(nupkg())
        (feed / f'Boogie.ExecutionEngine.{VERSION}.nupkg').write_bytes(nupkg(commit=OTHER))
        with self.assertRaisesRegex(ValueError, 'expected'):
            provenance.pinned_package(sums, feed)

    def test_command_line(self):
        sums, feed = self.pin(nupkg())
        script = HERE / 'check-boogie-provenance.py'
        for stamp, code in [(COMMIT, 0), (OTHER, 1)]:
            folder = self.bundle(f'{VERSION}+{stamp}')
            result = subprocess.run(['python3', str(script), str(folder), '--sums', str(sums),
                                     '--feed', str(feed)], capture_output=True, text=True)
            self.assertEqual(result.returncode, code, result.stderr)

    def test_repository_pins_the_checked_package(self):
        """The release check finds its pin in this repository's checksum list."""
        sums = REPO / 'Scripts/boogie-packages.sha256'
        names = [line.split()[1] for line in sums.read_text().splitlines() if line.strip()]
        self.assertEqual(len([n for n in names if n.startswith('Boogie.ExecutionEngine.3')]), 1)


class ReleaseIsolationTests(unittest.TestCase):
    def test_binaries_job_restores_into_its_own_folder_and_checks_provenance(self):
        text = (REPO / '.github/workflows/review.yml').read_text()
        job = text[text.index('\n  binaries:\n'):text.index('\n  verdict:\n')]
        isolate = job.index('echo "NUGET_PACKAGES=$job_tmp/nuget-packages" >> "$GITHUB_ENV"')
        self.assertLess(isolate, job.index('sh Scripts/fetch-boogie-packages.sh'))
        self.assertLess(isolate, job.index('dotnet publish'))
        for folder in ['out/dafny', 'out/linux/dafny']:
            self.assertIn(f'provenance=$(python3 .github/review/check-boogie-provenance.py {folder})', job)

    def test_release_macos_restores_into_its_own_folder_and_checks_provenance(self):
        script = (HERE / 'release-macos.sh').read_text()
        isolate = script.index('export NUGET_PACKAGES')
        self.assertLess(isolate, script.index('sh Scripts/fetch-boogie-packages.sh'))
        self.assertLess(isolate, script.index('dotnet publish'))
        self.assertLess(script.index('python3 src/.github/review/check-boogie-provenance.py out/dafny'),
                        script.index('zip -qr'))


if __name__ == '__main__':
    unittest.main()
