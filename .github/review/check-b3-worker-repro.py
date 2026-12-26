#!/usr/bin/env python3
"""Rebuild a release's B3 worker in a clean checkout and compare its payload."""
import argparse
import hashlib
from pathlib import Path
import stat
import subprocess
import sys
import tempfile


def inventory(directory):
    files = {}
    for path in sorted(directory.rglob('*')):
        if path.is_symlink():
            raise ValueError(f'Unexpected symbolic link in worker payload: {path}')
        if path.is_file():
            with path.open('rb') as stream:
                files[path.relative_to(directory)] = (
                    stat.S_IMODE(path.stat().st_mode), hashlib.file_digest(stream, 'sha256').hexdigest())
    required = {Path(name) for name in ('DafnyB3.Worker', 'DafnyB3.Worker.dll', 'z3')}
    if missing := required - files.keys():
        raise ValueError(f'Incomplete worker payload in {directory}: ' + ', '.join(map(str, sorted(missing))))
    return files


def compare(original, rebuild):
    first = inventory(original)
    second = inventory(rebuild)
    differences = []
    for path in sorted(first.keys() | second.keys()):
        if path not in first:
            differences.append(f'{path}: present only in the rebuild')
        elif path not in second:
            differences.append(f'{path}: missing from the rebuild')
        elif first[path] != second[path]:
            mode, digest = first[path]
            rebuilt_mode, rebuilt_digest = second[path]
            if mode != rebuilt_mode:
                differences.append(f'{path}: mode {mode:04o} -> {rebuilt_mode:04o}')
            if digest != rebuilt_digest:
                differences.append(f'{path}: SHA-256 {digest} -> {rebuilt_digest}')
    if differences:
        raise ValueError('B3 worker rebuild differs:\n' + '\n'.join(differences))
    print(f'B3 worker rebuild: all {len(first)} files match in bytes and permissions')


def check(rid, distribution, revision, solver, translator):
    source = Path.cwd()
    with tempfile.TemporaryDirectory(prefix='b3-worker-repro-') as temporary:
        directory = Path(temporary).resolve()
        checkout = directory / 'checkout'
        rebuild = directory / 'rebuild'
        subprocess.run(['git', 'worktree', 'add', '--detach', str(checkout), 'HEAD'],
                       cwd=source, check=True)
        try:
            subprocess.run(['sh', '.github/review/package-b3-worker.sh', rid, str(rebuild),
                            revision, str(solver.resolve()), str(translator.resolve())],
                           cwd=checkout, check=True)
            compare(distribution / 'b3', rebuild / 'b3')
        finally:
            subprocess.run(['git', 'worktree', 'remove', '--force', str(checkout)],
                           cwd=source, check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('rid')
    parser.add_argument('distribution', type=Path)
    parser.add_argument('revision')
    parser.add_argument('solver', type=Path)
    parser.add_argument('translator', type=Path)
    try:
        check(**vars(parser.parse_args()))
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
