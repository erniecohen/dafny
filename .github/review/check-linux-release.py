#!/usr/bin/env python3
"""Inspect the cross-published Linux archive without executing its apphost."""
import argparse
from pathlib import Path
import zipfile

REQUIRED = {'dafny/' + name for name in [
    'dafny', 'Dafny.dll', 'DafnyCore.dll', 'DafnyPipeline.dll', 'Dafny.deps.json',
    'Dafny.runtimeconfig.json', 'System.Private.CoreLib.dll', 'libcoreclr.so',
    'libhostfxr.so', 'libhostpolicy.so', 'LICENSE.txt', 'NOTICES.txt', 'REVIEW.md']}
ELF_EXECUTABLES = ['dafny/dafny', 'dafny/b3/DafnyB3.Worker', 'dafny/b3/z3']
REQUIRED.update(ELF_EXECUTABLES)
REQUIRED.update('dafny/b3/' + name for name in [
    'DafnyB3.Worker.dll', 'DafnyB3.Worker.deps.json', 'DafnyB3.Worker.runtimeconfig.json',
    'DafnyB3.Protocol.dll', 'DafnyB3.Solver.dll', 'DafnyRuntime.dll',
    'System.Private.CoreLib.dll', 'libcoreclr.so', 'libhostfxr.so', 'libhostpolicy.so',
    'B3-LICENSE.txt', 'Z3-LICENSE.txt'])


def check(archive):
    with zipfile.ZipFile(archive) as package:
        if package.testzip() is not None:
            raise ValueError('Corrupt Linux release archive')
        missing = REQUIRED - set(package.namelist())
        if missing:
            raise ValueError('Missing Linux release files: ' + ', '.join(sorted(missing)))
        for name in ELF_EXECUTABLES:
            with package.open(name) as executable:
                header = executable.read(20)
            if header[:6] != b'\x7fELF\x02\x01' or header[18:20] != b'\x3e\x00':
                raise ValueError(f'{name} must be little-endian ELF64 x86-64')
            if not package.getinfo(name).external_attr >> 16 & 0o111:
                raise ValueError(f'{name} must be executable')
        print(f'Linux release: {len(package.namelist())} entries; required files and ELF64 x86-64 executables checked')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    check(parser.parse_args().archive)
