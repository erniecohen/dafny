#!/usr/bin/env python3
"""Exercise factory scopes and an option-off oracle from the review line."""
from pathlib import Path
import hashlib
import os
import subprocess
import sys


def ordinary_variant(text):
    # Keep the (0) characteristics and all instance/generic member shapes.
    # Ordinary C++ lacks GMP witnesses and generated trait inheritance, so omit
    # only that witness and the parent edge; retain the source trait explicitly
    # excluded from native emission. The generic declarations remain compiled.
    producer = text.split('// CLIENT\n', 1)[0]
    producer = producer.replace('  type Positive = n: int | n > 0 witness 17\n', '')
    producer = producer.replace('trait Marker {}', 'trait {:compile false} Marker {}')
    producer = producer.replace(' extends Marker', '')
    # Ordinary C++ misorders the two template headers for a generic instance
    # member of a generic owner. This member uses no owner parameter: retain its
    # complete signature/body on a nongeneric owner instead of dropping it.
    generic = '    method Generic<U(0)>() returns (r: U) { var a := new U[1]; r := a[0]; }\n'
    assert producer.count(generic) == 1
    producer = producer.replace(generic, '')
    producer = producer.rstrip()[:-1] + '  class MemberShapes {\n' + generic + '  }\n}\n'
    return producer + '''module OrdinaryChecks {
  method Default<T(0)>() returns (r: T) {}
  method Echo<U>(x: U) returns (r: U) { r := x; }
  method Main() { var b := Echo<bool>(true); print b, "\\n"; }
}
'''


def main():
    dll, solver, fixture, directory = (Path(a).resolve() for a in sys.argv[1:])
    directory.mkdir(parents=True, exist_ok=True)
    (directory / 'tmp').mkdir(exist_ok=True)
    os.environ['TMPDIR'] = str(directory / 'tmp')
    os.environ['MSBUILDDISABLENODEREUSE'] = '1'
    os.environ['UseSharedCompilation'] = 'false'

    def write(name, text):
        p = directory / name
        p.write_text(text)
        return p

    def run(label, command, source, extra=(), expected=0, target='cpp', recursive=True):
        args = ['dotnet', dll, command, source, '--type-system-refresh', '--member-invariants',
                '--standard-libraries:false', '--relax-definite-assignment', '--unicode-char:false', '--cores', '2',
                '--solver-path', solver, '--verification-time-limit', '30', '--resource-limit', '16000000',
                '--show-snippets:false',
                '--use-basename-for-filename']
        if command == 'run':
            args += ['--target', target, '--output', directory / label, '--optimize-erasable-datatype-wrapper:false']
        if recursive:
            args.append('--recursive-modules')
        p = subprocess.run(list(map(str, args + list(extra))), cwd=directory,
                           capture_output=True, text=True, timeout=110)
        text = p.stdout + p.stderr
        (directory / (label + '.log')).write_text(text)
        if label == 'ordinary':
            oracle = fixture.parent / 'Inputs/git-issue-466-cpp-factory-scopes-off.sha256'
            for line in oracle.read_text().splitlines():
                if not line or line.startswith('#'):
                    continue
                digest, name = line.split()
                assert hashlib.sha256((directory / name).read_bytes()).hexdigest() == digest, name + ': option-off C++ output changed'
        assert p.returncode == expected, f'{label}: exit {p.returncode}; see {label}.log'
        assert not any(s in text.lower() for s in ['out of resource', 'timed out', 'time out'])
        return text

    text = fixture.read_text()
    producer = write('producer.dfy', text.split('// CLIENT\n', 1)[0])
    source = write('scopes.dfy', text)
    output = '0 17 false 0 true 17\n'
    cpp = run('cpp', 'run', source)
    cs = run('cs', 'run', source, target='cs')
    assert cpp == cs and cpp.endswith(output), 'independent scope runtimes differ'
    assert run('axioms', 'run', source, ['--additional-axioms']) == cpp

    wrong = write('negative.dfy', '''include "producer.dfy"
module Negative {
  import Scopes
  method Wrong() { var d: Scopes.D<Scopes.Positive> := Scopes.D(19); var x := d.Default(); assert x <= 0; }
  method Live() { var d: Scopes.D<Scopes.Positive> := Scopes.D(19); var x := d.ArrayDefault(); assert x > 0; assert false; }
}
''')
    for label, flags in [('plain', []), ('axioms', ['--additional-axioms'])]:
        result = run('negative-' + label, 'verify', wrong, flags, 4)
        assert result.count('Error: assertion might not hold') == 2 and '2 errors' in result
    for label, declaration in [
        ('constrained', 'method Bad() { var c := new Scopes.Carrier<Scopes.Positive>(); }'),
        ('forwarded', 'method Bad<T(0)>() { var c := new Scopes.Carrier<T>(); }'),
        ('nonnull-array', 'method Bad() { var c := new Scopes.Carrier<array<int>>(); }'),
    ]:
        rejected = write(label + '.dfy', 'include "producer.dfy"\nmodule Rejected { import Scopes ' + declaration + ' method Main() {} }\n')
        result = run(label, 'run', rejected, ['--no-verify'], 3)
        assert 'trait default factories require an inherited descriptor placement contract' in result
    halted = write('halted.dfy', text.replace('expect first == 0 && second == 0 && third == 0;',
                                           'expect first != 0, "scope runtime control";'))
    for target in ['cs', 'cpp']:
        result = run('halted-' + target, 'run', halted, expected=3, target=target)
        assert 'scope runtime control' in result

    ordinary = write('ordinary.dfy', ordinary_variant(text))
    result = run('ordinary', 'run', ordinary, recursive=False)
    assert result.endswith('true\n'), 'option-off variant did not execute'
    print('recursive C++ factory scopes: runtimes, boundaries and option-off oracle passed')


if __name__ == '__main__':
    main()
