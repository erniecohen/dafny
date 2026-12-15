#!/usr/bin/env python3
"""Real-solver equality controls for --in-place-translation (issue 709).

    in-place-translation.py <out> <Dafny.dll> <z3> <source.dfy> <generator.py>

Verifies <source.dfy> in pairs, without and with the option, and requires identical Boogie,
diagnostics, obligations, raw SMT and per-VC resource counts, with a passing and a failing
control.  Then generates the issue's repro with <generator.py> and requires `dafny translate`
to print the same Boogie program without and with the option.
"""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def sibling(name):
    spec = importlib.util.spec_from_file_location(name, Path(__file__).with_name(name + '.py'))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def controls(directory):
    results = json.loads((Path(directory) / 'log.json').read_text())['verificationResults']
    vcs = [(r['name'], v) for r in results for v in r['vcResults']]
    assert vcs and any(v['resourceCount'] > 0 for _, v in vcs), 'no solver work'
    assert any('Good' in name and v['outcome'] == 'Valid' for name, v in vcs), 'positive control missing'
    bad = [v for name, v in vcs if 'Bad' in name]
    assert len(bad) == 1 and bad[0]['outcome'] == 'Invalid', 'assert-false control did not fail'


def verify_pairs(root, dafny, solver, source):
    window = sibling('issue241-module-window')
    boogie = sibling('translation-workers')
    pairs = 0
    for name, extra in [('legacy', ['--type-system-refresh:false']), ('refresh', ['--type-system-refresh:true']),
                        ('monomorphic', ['--type-system-refresh:false', '--boogie', '/typeEncoding:m'])]:
        pair = []
        for on in (False, True):
            # Equal path lengths: the solver log truncates task file names to fit.
            directory = root / ('%s-%s' % (name, 'on_' if on else 'off'))
            args = [source, '--show-snippets:false', '--use-basename-for-filename', '--verification-time-limit', '60',
                    '--bprint', str(directory / 'program.bpl')] + extra
            if on:
                args += ['--in-place-translation']
            code = window.run(directory, dafny, solver, '.', 1, args, cores=2, smt=True)
            assert code == 4, (code, (directory / 'stdout.txt').read_text(), (directory / 'stderr.txt').read_text())
            controls(directory)
            pair.append(directory)
        differences, obligations, streams = window.compare_one(*pair)
        assert not differences, (name, differences)
        assert obligations > 0 and streams > 0, 'empty equality comparison'
        expected, actual = [boogie.modules(str(d / 'program')) for d in pair]
        assert len(expected) > 1 and actual == expected, 'Boogie modules differ or are empty'
        pairs += 1
    return pairs


def translate_pair(root, dafny, generator):
    inputs = root / 'repro'
    subprocess.run([sys.executable, '-I', generator, str(inputs), '--datatypes', '20'], check=True)
    printed = []
    for on in (False, True):
        bpl = root / ('leaf-%s.bpl' % ('on' if on else 'off'))
        executable = ['dotnet', str(Path(dafny).resolve())] if dafny.endswith('.dll') else [str(Path(dafny).resolve())]
        cmd = executable + ['translate', 'cs', '--no-verify', '--bprint:' + str(bpl),
               '--output', str(root / ('leaf-%s' % ('on' if on else 'off'))), 'Leaf.dfy']
        if on:
            cmd.append('--in-place-translation')
        result = subprocess.run(cmd, cwd=inputs, capture_output=True)
        assert result.returncode == 0, result
        printed.append(bpl.read_bytes())
    # The leaf's program holds the whole import closure, the last datatype included.
    assert b'Shared.D19' in printed[0], 'the import closure is missing from the printed program'
    assert printed[0] == printed[1], 'translate printed different Boogie programs'


def run(out, dafny, solver, source, generator):
    Path(out).mkdir(parents=True, exist_ok=True)
    # The lit shell filters its environment. Keep child scratch beside the explicit outputs.
    os.environ.setdefault('TMPDIR', str(Path(out).resolve()))
    with tempfile.TemporaryDirectory(prefix='in-place-', dir=out) as temporary:
        root = Path(temporary)
        pairs = verify_pairs(root, dafny, solver, source)
        translate_pair(root, dafny, generator)
        print('%d verify pairs: identical Boogie, diagnostics, obligations, raw SMT and per-VC resources; '
              'Good passes, Bad fails' % pairs)
        print('translate: identical Boogie for the generated import closure')


if __name__ == '__main__':
    run(*sys.argv[1:])
