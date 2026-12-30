#!/usr/bin/env python3
"""Exercise an installed B3 release with networking disabled."""
import argparse
from contextlib import contextmanager
import platform
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile


def check_result(label, result, diagnostic=None):
    output = result.stdout
    verified = re.findall(r'\b(\d+) verified\b', output)
    if diagnostic is None:
        ok = result.returncode == 0 and re.search(r'\b1 verified, 0 errors\s*$', output)
    else:
        ok = result.returncode > 0 and diagnostic in output and not any(map(int, verified))
    if not ok:
        raise ValueError(f'{label} (exit {result.returncode}, expected {diagnostic or "one verified"}):\n{output}')
    print(f'PASS {label}')


@contextmanager
def absent(path):
    backup = path.with_name(path.name + '.saved')
    path.rename(backup)
    try:
        yield backup
    finally:
        backup.replace(path)


def offline_prefix():
    if platform.system() == 'Darwin':
        return ['/usr/bin/sandbox-exec', '-p', '(version 1)(allow default)(deny network*)']
    if platform.system() == 'Linux':
        return ['unshare', '--user', '--map-root-user', '--net', '--']
    raise ValueError('Offline acceptance requires macOS or Linux')


def install_check(archive):
    prefix = offline_prefix()
    with tempfile.TemporaryDirectory(prefix='b3 release café ') as temporary:
        root = Path(temporary)
        subprocess.run(['unzip', '-q', str(archive.resolve()), '-d', str(root)], check=True)
        dafny = root / 'dafny' / 'dafny'
        worker = dafny.parent / 'b3' / 'DafnyB3.Worker'
        solver = worker.with_name('z3')
        project = root / 'isolated project'
        project.mkdir()
        home = root / 'empty home'
        home.mkdir()
        bin_dir = root / 'control bin'
        bin_dir.mkdir()
        env = {'HOME': str(home), 'DOTNET_CLI_HOME': str(home), 'PATH': '/usr/bin:/bin',
               'NUGET_PACKAGES': str(home / 'packages'), 'TMPDIR': str(root),
               'LANG': 'C.UTF-8', 'DOTNET_PROCESSOR_COUNT': '2'}
        valid = project / 'valid.dfy'
        valid.write_text('method Check(x: int) requires x > 1 { assert x > 0; }\n')
        invalid = project / 'invalid.dfy'
        invalid.write_text('method Check() { assert false; }\n')

        def verify(source=valid, *flags, b3=True):
            backend = ['--verification-backend', 'b3'] if b3 else []
            return subprocess.run(prefix + [str(dafny), 'verify', '--cores', '1',
                                  '--verification-time-limit', '15',
                                  *backend, *flags, str(source)],
                                  cwd=project, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True, timeout=25)

        check_result('offline proof from Unicode install path', verify())
        check_result('invalid assertion', verify(invalid), 'assertion might not hold')
        check_result('missing explicit worker', verify(valid, '--b3-worker', str(worker.with_suffix('.missing'))),
                     'worker not found')
        with absent(solver) as saved:
            # Put a working Z3 on PATH. A native fallback would verify this same input.
            (bin_dir / 'z3').symlink_to(saved)
            env['PATH'] = f'{bin_dir}:/usr/bin:/bin'
            check_result('missing bundled solver', verify(), 'found no bundled solver')
            check_result('native control with PATH solver', verify(b3=False))
            check_result('explicit solver override', verify(valid, '--solver-path', str(saved)))
            check_result('B3 solver takes precedence', verify(valid, '--b3-solver', str(saved), '--solver-path', str(solver)))
            check_result('missing explicit solver', verify(valid, '--solver-path', str(solver)),
                         'found no solver')
        (bin_dir / 'z3').unlink()
        (bin_dir / 'z3').symlink_to(solver)

        with absent(worker):
            check_result('missing worker', verify(), 'worker not found')
            worker.touch(mode=0o644)
            check_result('unlaunchable worker', verify(), 'the worker failed')
            # Keep the real worker's complete, successful response and change only the version.
            # A v2 host that skips the version check would accept these frames.
            worker.write_text(
                '#!/bin/sh\nexec ' + shlex.quote(sys.executable) + ' -c ' + shlex.quote(
                    'import json, subprocess, sys\n'
                    # Dafny ends the worker's input only after the answer, and a worker whose input ends before it stops.
                    'worker = subprocess.Popen(sys.argv[1:], stdin=subprocess.PIPE, stdout=subprocess.PIPE)\n'
                    'worker.stdin.write(sys.stdin.buffer.readline())\n'
                    'worker.stdin.flush()\n'
                    'for line in worker.stdout.read().splitlines():\n'
                    '    response = json.loads(line)\n'
                    '    response["Version"] = 1\n'
                    '    print(json.dumps(response))\n'
                ) + ' "$(dirname "$0")/DafnyB3.Worker.saved" "$@"\n'
            )
            worker.chmod(0o755)
            check_result('worker protocol mismatch', verify(), 'Worker protocol version mismatch: expected 2, received 1')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    args = parser.parse_args()
    try:
        install_check(args.archive)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
