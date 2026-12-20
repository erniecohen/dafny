#!/usr/bin/env python3
"""Check that a published Dafny bundles the pinned Boogie build.

A restore can take a Boogie package from the global packages folder instead of the
checksum-pinned feed in Binaries/boogie-packages, and a stale entry there may carry the
same version string as the pinned package but come from another commit.  This check reads
the AssemblyInformationalVersion of the bundled Boogie.ExecutionEngine.dll, which the
Boogie build stamps as <version>+<commit>, and compares it with the version and commit
named by the nuspec of the pinned Boogie.ExecutionEngine package, whose bytes are first
checked against Scripts/boogie-packages.sha256.

    check-boogie-provenance.py <published dafny directory>
"""
import argparse
import hashlib
from pathlib import Path
import re
import sys
import zipfile

ASSEMBLY = 'Boogie.ExecutionEngine.dll'
PACKAGE = 'Boogie.ExecutionEngine'
INFORMATIONAL = re.compile(r'[0-9][0-9A-Za-z.\-]*\+([0-9a-f]{40})')


def pinned_package(sums, feed):
    """The pinned Boogie.ExecutionEngine package, after checking its bytes."""
    for line in Path(sums).read_text().splitlines():
        fields = line.split()
        if len(fields) != 2:
            continue
        digest, name = fields
        if name.startswith(PACKAGE + '.') and name[len(PACKAGE) + 1:][:1].isdigit():
            path = Path(feed) / name
            got = hashlib.sha256(path.read_bytes()).hexdigest()
            if got != digest:
                raise ValueError(f'{path}: sha256 {got}, expected {digest}')
            return path
    raise ValueError(f'{sums} pins no {PACKAGE} package')


def pinned_identity(package):
    """(version, commit) from the package's nuspec."""
    with zipfile.ZipFile(package) as handle:
        names = [n for n in handle.namelist() if n.endswith('.nuspec') and '/' not in n]
        if len(names) != 1:
            raise ValueError(f'{package}: expected one nuspec, found {len(names)}')
        nuspec = handle.read(names[0]).decode('utf-8')
    version = re.search(r'<version>([^<]+)</version>', nuspec)
    commit = re.search(r'<repository\b[^>]*\bcommit="([0-9a-f]{40})"', nuspec)
    if not version or not commit:
        raise ValueError(f'{package}: the nuspec names no version or no repository commit')
    return version.group(1), commit.group(1)


def informational_versions(content):
    """Every custom-attribute string of the form <version>+<40-hex commit>.

    A custom attribute blob with one string argument is the prolog 01 00, the string's
    length (one byte below 0x80), the UTF-8 string, and two bytes of named arguments.
    """
    found = set()
    for match in re.finditer(rb'\x01\x00([\x01-\x7f])', content):
        start = match.end()
        text = content[start:start + match.group(1)[0]]
        try:
            text = text.decode('ascii')
        except UnicodeDecodeError:
            continue
        if INFORMATIONAL.fullmatch(text):
            found.add(text)
    return found


def check(directory, version, commit):
    """The bundled assembly's informational version; raises unless it is version+commit."""
    paths = sorted(Path(directory).rglob(ASSEMBLY))
    if len(paths) != 1:
        raise ValueError(f'{directory}: expected one {ASSEMBLY}, found {len(paths)}')
    found = informational_versions(paths[0].read_bytes())
    if len(found) != 1:
        raise ValueError(f'{paths[0]}: expected one informational version, found {sorted(found)}')
    stamped = found.pop()
    if stamped != f'{version}+{commit}':
        raise ValueError(f'{ASSEMBLY} is {stamped}, but the pinned Boogie package is '
                         f'{version}+{commit}: the restore took Boogie from somewhere other '
                         'than the pinned packages')
    return stamped


def main():
    root = Path(__file__).resolve().parents[2]
    parser = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    parser.add_argument('directory', type=Path)
    parser.add_argument('--sums', type=Path, default=root / 'Scripts/boogie-packages.sha256')
    parser.add_argument('--feed', type=Path, default=root / 'Binaries/boogie-packages')
    args = parser.parse_args()
    try:
        version, commit = pinned_identity(pinned_package(args.sums, args.feed))
        stamped = check(args.directory, version, commit)
    except (OSError, ValueError, zipfile.BadZipFile) as error:
        print(f'Boogie provenance: {error}', file=sys.stderr)
        return 1
    print(f'{ASSEMBLY} informational version {stamped}, the pinned Boogie commit')
    return 0


if __name__ == '__main__':
    sys.exit(main())
