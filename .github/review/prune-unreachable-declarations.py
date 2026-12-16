#!/usr/bin/env python3
"""The leaf's translation under --prune-unreachable-declarations (issue 709).

    prune-unreachable-declarations.py <out> <Dafny.dll> <generator.py>

Generates the issue's repro with <generator.py> at 2 and at 20 datatypes and prints the
leaf's Boogie program with `dafny translate`.  Without the option, the program holds the
whole import closure, the last datatype included.  With it, the program is the same at both
sizes and holds no datatype the leaf does not reach: it no longer grows with the module the
leaf imports.
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def translate(inputs, dafny, bpl, prune):
    executable = ['dotnet', str(Path(dafny).resolve())] if dafny.endswith('.dll') else [str(Path(dafny).resolve())]
    cmd = executable + ['translate', 'cs', '--no-verify', '--bprint:' + str(bpl),
                        '--output', str(bpl.with_suffix('')), 'Leaf.dfy']
    if prune:
        cmd.append('--prune-unreachable-declarations')
    result = subprocess.run(cmd, cwd=inputs, capture_output=True)
    assert result.returncode == 0, result
    return bpl.read_bytes()


def sizes(root, dafny, generator):
    printed = {}
    for datatypes in (2, 20):
        inputs = root / ('repro-%d' % datatypes)
        subprocess.run([sys.executable, '-I', generator, str(inputs), '--datatypes', str(datatypes)], check=True)
        for prune in (False, True):
            printed[datatypes, prune] = translate(inputs, dafny, root / ('leaf-%d-%s.bpl' % (datatypes, prune)), prune)
    assert b'Shared.D19' in printed[20, False], 'the import closure is missing from the full program'
    assert b'Shared.D0' in printed[20, True], 'the pruned program lacks the datatype the leaf names'
    assert b'Shared.D1' not in printed[20, True], 'the pruned program holds a datatype the leaf does not reach'
    assert printed[2, True] == printed[20, True], 'the pruned program grows with the imported module'
    assert len(printed[20, True]) < len(printed[2, False]), 'pruning dropped nothing'


def run(out, dafny, generator):
    Path(out).mkdir(parents=True, exist_ok=True)
    # The lit shell filters its environment. Keep child scratch beside the explicit outputs.
    os.environ.setdefault('TMPDIR', str(Path(out).resolve()))
    with tempfile.TemporaryDirectory(prefix='prune-', dir=out) as temporary:
        sizes(Path(temporary), dafny, generator)
        print('translate: the pruned leaf program is the same at 2 and 20 datatypes and holds only what the leaf reaches')


if __name__ == '__main__':
    run(*sys.argv[1:])
