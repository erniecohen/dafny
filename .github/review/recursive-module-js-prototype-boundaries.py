#!/usr/bin/env python3
"""Check the retained native-constructor and codatatype boundaries."""
from pathlib import Path
import subprocess
import sys


def main():
    dll, solver, fixture, directory = (Path(a).resolve() for a in sys.argv[1:])
    directory.mkdir(parents=True, exist_ok=True)

    def run(label, command, source, flags=(), expected=0):
        file = directory / (label + '.dfy')
        file.write_text(source)
        args = ['dotnet', str(dll), *command.split(), '--type-system-refresh', '--member-invariants',
                '--recursive-modules', '--allow-external-contracts', '--standard-libraries:false',
                '--cores', '2', '--verification-time-limit', '30', '--resource-limit', '50e6',
                '--use-basename-for-filename', '--show-snippets:false', '--solver-path', str(solver)]
        result = subprocess.run(args + [str(file)] + list(map(str, flags)), cwd=directory,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
        (directory / (label + '.log')).write_text(result.stdout)
        assert result.returncode == expected, f'{label}: exit {result.returncode}; see {label}.log'
        assert not any(s in result.stdout.lower() for s in ['stack overflow', 'out of resource', 'timed out']), label
        return result.stdout

    source = fixture.read_text()
    native = directory / 'native.js'
    native.write_text('let Native = {Cell: class {constructor(value = 5) {this.Value = value;}}};\n')
    output = run('positive', 'run', source, ['--target', 'js', '--input', native])
    assert output.endswith('\n5 9 7\n'), output
    required = source.replace('    constructor {:extern} Empty() ensures Value == 5\n', '')
    # Main's removed constructor call must not mask the compiler boundary.
    required = required.split('method {:main} Main()')[0]
    errors = run('arguments-required', 'translate js', required, ['--no-verify'], 3)
    assert 'native constructors cannot be mixed with Dafny constructor bodies' in errors, errors
    stream = '''module {:extern "Native"} A {
  import B
  codatatype Stream = Cons(h: int, t: Stream)
  class {:extern} Cell {
    var Value: Stream
    constructor {:extern} ()
    function Read(): int reads this { 0 }
  }
}
module B { import A }
'''
    errors = run('stream-storage', 'translate js', stream, ['--no-verify'], 2)
    assert 'a program that has a recursive module group may not declare a codatatype' in errors, errors
    negative = source.split('method {:main} Main()')[0] + '''
method Wrong() { var c := new A.Cell.Empty(); assert c.Value != 5; }
method Live() { var c := new A.Cell.Empty(); assert c.Value == 5; assert false; }
'''
    for label, flags in [('plain', []), ('axioms', ['--additional-axioms'])]:
        errors = run('negative-' + label, 'verify', negative, flags, 4)
        assert errors.count('Error: assertion might not hold') == 2 and '2 errors' in errors, errors
    print('Nullary native and Dafny constructor bodies run with expected values.')
    print('Arguments-required native bases and frozen codatatype storage are rejected.')
    print('4 negative/vacuity assertion failures checked with additional axioms off/on.')


if __name__ == '__main__':
    main()
