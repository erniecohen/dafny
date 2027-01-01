#!/usr/bin/env python3
"""Exercise an installed B3 release with networking disabled."""
import argparse
from contextlib import contextmanager
import os
import platform
from pathlib import Path
import re
import shlex
import shutil
import stat
import subprocess
import sys
import tempfile
from textwrap import dedent


def check_result(label, result, diagnostic=None):
    output = result.stdout
    verified = re.findall(r'\b(\d+) verified\b', output)
    if diagnostic is None:
        ok = result.returncode == 0 and re.search(r'\b1 verified, 0 errors\s*$', output)
    else:
        ok = result.returncode > 0 and diagnostic in output and not any(map(int, verified))
    if not ok:
        raise ValueError(f'{label} (exit {result.returncode}, expected {diagnostic or "one verified"}):\n{output}')
    print(f'PASS {label} (exit {result.returncode})', flush=True)


@contextmanager
def absent(path):
    backup = path.with_name(path.name + '.saved')
    path.rename(backup)
    try:
        yield backup
    finally:
        backup.replace(path)


@contextmanager
def read_only(directory):
    modes = {path: stat.S_IMODE(path.stat().st_mode)
             for path in [directory, *directory.rglob('*')] if not path.is_symlink()}
    try:
        for path, mode in modes.items():
            path.chmod(mode & ~0o222)
        for path in modes:
            if os.access(path, os.W_OK):
                raise ValueError(f'Cannot exercise a read-only install: {path} is still writable')
        yield
    finally:
        for path, mode in modes.items():
            path.chmod(mode)


def system_tool(name):
    path = shutil.which(name, path='/usr/bin:/bin')
    if path is None:
        raise ValueError(f'Offline acceptance requires {name}')
    return path


def offline_prefix():
    if platform.system() == 'Darwin':
        return ['/usr/bin/sandbox-exec', '-p', '(version 1)(allow default)(deny network*)']
    if platform.system() == 'Linux':
        # Preserve the caller's non-root UID, including for the read-only install check.
        return [system_tool('unshare'), '--map-current-user', '--net', '--']
    raise ValueError('Offline acceptance requires macOS or Linux')


def install_check(archive):
    prefix = offline_prefix()
    with tempfile.TemporaryDirectory(prefix='b3-release-') as temporary:
        root = Path(temporary)
        installation = root / 'installed release café'
        home = root / 'home'
        home.mkdir()
        bin_dir = root / 'bin'
        bin_dir.mkdir()
        env = {
            'HOME': str(home), 'CFFIXED_USER_HOME': str(home), 'DOTNET_CLI_HOME': str(home),
            'XDG_CACHE_HOME': str(home / 'cache'), 'XDG_CONFIG_HOME': str(home / 'config'),
            'XDG_DATA_HOME': str(home / 'data'), 'NUGET_PACKAGES': str(home / 'packages'),
            'NUGET_HTTP_CACHE_PATH': str(home / 'nuget-http-cache'),
            'NUGET_PLUGINS_CACHE_PATH': str(home / 'nuget-plugins-cache'),
            'NUGET_SCRATCH': str(home / 'nuget-scratch'),
            'PATH': str(bin_dir), 'TMPDIR': str(root), 'LANG': 'C.UTF-8',
            'DOTNET_PROCESSOR_COUNT': '2',
        }
        subprocess.run(prefix + [system_tool('unzip'), '-q', str(archive.resolve()), '-d', str(installation)],
                       cwd=root, env=env, check=True, timeout=60)
        dafny = installation / 'dafny' / 'dafny'
        worker = dafny.parent / 'b3' / 'DafnyB3.Worker'
        solver = worker.with_name('z3')
        valid = root / 'project with spaces' / 'valid proof.dfy'
        unicode_source = root / 'projet-é' / 'preuve-雪.dfy'
        for source in (valid, unicode_source):
            source.parent.mkdir()
            source.write_text('method Check(x: int) requires x > 1 { assert x > 0; }\n', encoding='utf-8')
        invalid = unicode_source.with_name('échec-雪.dfy')
        invalid.write_text('method Check() { assert false; }\n', encoding='utf-8')

        def verify(source=valid, *flags, b3=True):
            backend = ['--verification-backend', 'b3'] if b3 else []
            return subprocess.run(prefix + [str(dafny), 'verify', '--cores', '1',
                                  '--verification-time-limit', '15',
                                  *backend, *flags, str(source)],
                                  cwd=root, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True, timeout=25)

        check_result('offline proof with empty caches and spaces in installation and source paths', verify())
        with read_only(dafny.parent):
            check_result('read-only installation with a Unicode source path', verify(unicode_source))
        check_result('invalid assertion', verify(invalid), 'assertion might not hold')
        check_result('missing explicit worker', verify(valid, '--b3-worker', str(worker.with_suffix('.missing'))),
                     'worker not found')
        with absent(solver) as saved:
            # Put a working Z3 on PATH. A native fallback would verify this same input.
            (bin_dir / 'z3').symlink_to(saved)
            check_result('missing bundled solver', verify(), 'found no bundled solver')
            check_result('native control with PATH solver', verify(b3=False))
            check_result('explicit solver override', verify(valid, '--solver-path', str(saved)))
            check_result('B3 solver takes precedence', verify(valid, '--b3-solver', str(saved), '--solver-path', str(solver)))
            check_result('missing explicit solver', verify(valid, '--solver-path', str(solver)),
                         'found no solver')
        (bin_dir / 'z3').unlink()

        with absent(worker) as saved:
            check_result('missing worker', verify(), 'worker not found')
            worker.touch(mode=0o644)
            check_result('unlaunchable worker', verify(), 'the worker failed')
            worker.write_bytes(b'\x00' * 64)
            worker.chmod(0o755)
            check_result('damaged executable worker', verify(), 'the worker failed')
            # Keep the real worker's complete, successful response and change only the version.
            # A v2 host that skips the version check would accept these frames.
            proxy = dedent('''\
                import json, subprocess, sys

                version = int(sys.argv[1])
                with subprocess.Popen(sys.argv[2:], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as child:
                    # EOF on stdin cancels the real worker. Keep the pipe open through its exit.
                    child.stdin.write(sys.stdin.buffer.readline())
                    child.stdin.flush()
                    frames = child.stdout.read().splitlines()
                    if child.wait() != 0:
                        sys.exit('The real worker failed in the protocol control')
                for frame in frames:
                    response = json.loads(frame)
                    response['Version'] = version
                    print(json.dumps(response))
                ''')

            def install_proxy(version):
                command = [sys.executable, '-c', proxy, str(version), str(saved)]
                worker.write_text('#!/bin/sh\nexec ' + shlex.join(command) + ' "$@"\n', encoding='utf-8')

            install_proxy(2)
            check_result('matching worker protocol control', verify())
            install_proxy(1)
            check_result('worker protocol mismatch', verify(), 'Worker protocol version mismatch: expected 2, received 1')
        check_result('restored worker and solver', verify())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    args = parser.parse_args()
    try:
        install_check(args.archive)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
