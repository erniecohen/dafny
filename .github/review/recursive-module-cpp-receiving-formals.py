#!/usr/bin/env python3
"""Qualify default-factory requests at receiving formals, not actual types."""
from pathlib import Path
import os
import subprocess
import sys


def main():
    dll, solver, fixture, directory = (Path(arg).resolve() for arg in sys.argv[1:])
    directory.mkdir(parents=True, exist_ok=True)
    (directory / 'tmp').mkdir(exist_ok=True)
    os.environ['TMPDIR'] = str(directory / 'tmp')
    os.environ['MSBUILDDISABLENODEREUSE'] = '1'
    os.environ['UseSharedCompilation'] = 'false'

    def write(name, text):
        path = directory / name
        path.write_text(text)
        return path

    def run(label, source, target='cpp', verify=False, expected=0, extra=()):
        args = ['dotnet', dll, 'verify' if verify else 'run', source,
                '--recursive-modules', '--type-system-refresh', '--member-invariants',
                '--general-traits=legacy', '--standard-libraries:false', '--unicode-char:false',
                '--show-snippets:false', '--cores', '2', '--solver-path', solver,
                '--resource-limit', '16000000', '--verification-time-limit', '30']
        if not verify:
            args += ['--target', target, '--output', directory / label]
        result = subprocess.run(list(map(str, args + list(extra))), cwd=directory,
                                capture_output=True, text=True, timeout=110)
        text = result.stdout + result.stderr
        (directory / (label + '.log')).write_text(text)
        assert result.returncode == expected, f'{label}: exit {result.returncode}; see {label}.log'
        assert not any(word in text.lower() for word in ['out of resource', 'timed out', 'time out'])
        return text

    text = fixture.read_text()
    source = write('receivers.dfy', text)
    # The unused opaque signature qualifies C++'s existing "struct" forward
    # declaration hint. It is not a C# extern spelling; runtime subjects stay intact.
    oracle = write('oracle.dfy', text.replace('  type {:extern "struct"} Token<X(0)>\n', '').replace(
        '  method Opaque<T(0)>(h: Token<T>) {}\n', ''))
    output = 'true true 23 17 31\n'
    cpp = run('cpp', source)
    cs = run('cs', oracle, target='cs')
    # Source names occur only in diagnostics; successful output must be identical.
    assert cpp.endswith(output) and cs.endswith(output), 'receiving actuals/defaults changed'
    assert run('axioms', source, extra=['--additional-axioms']).endswith(output)

    for mode, flags in [('plain', []), ('axioms', ['--additional-axioms'])]:
        controls = '''  method Wrong() {
    var a := new int[0]; var h := new Mixed<array<int>, Positive>(a);
    var same, positive := MixedPass<array<int>>(h); assert positive <= 0;
  }
  method Live() {
    var a := new int[0]; var h := new Mixed<array<int>, Positive>(a);
    var same, positive := MixedPass<array<int>>(h); assert positive > 0; assert false;
  }
'''
        negative = write('negative-' + mode + '.dfy', text.replace('  method Main()', controls + '  method Main()'))
        result = run('negative-' + mode, negative, verify=True, expected=4, extra=flags)
        assert result.count('Error: assertion might not hold') == 2 and '2 errors' in result
    for target, selected in [('cpp', text), ('cs', oracle.read_text())]:
        halted = write('halted-' + target + '.dfy', selected.replace(
            'expect same == a && positive == 17;',
            'expect positive != 17, "receiving runtime control";'))
        result = run('halted-' + target, halted, target=target, expected=3)
        assert 'receiving runtime control' in result
    print('recursive C++ receiving formals: independent runtimes and controls passed')


if __name__ == '__main__':
    main()
