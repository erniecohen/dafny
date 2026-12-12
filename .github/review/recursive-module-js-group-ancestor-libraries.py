#!/usr/bin/env python3
"""Qualify native trait ancestors provided by separately compiled recursive groups."""
from pathlib import Path
import subprocess
import sys


def main():
    dll, solver, fixture, directory = (Path(a).resolve() for a in sys.argv[1:])
    directory.mkdir(parents=True, exist_ok=True)
    commands = 0

    def write(name, text):
        path = directory / name
        path.write_text(text)
        return path

    def run(label, command, files, flags=(), expected=0):
        nonlocal commands
        args = ['dotnet', str(dll), *command.split(), '--type-system-refresh', '--member-invariants',
                '--recursive-modules', '--allow-external-contracts', '--standard-libraries:false',
                '--show-snippets:false', '--use-basename-for-filename', '--solver-path', str(solver)]
        if command != 'resolve':
            args += ['--cores', '2', '--verification-time-limit', '30', '--resource-limit', '16000000']
        p = subprocess.run(args + list(map(str, files)) + list(map(str, flags)), cwd=directory,
                           text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=110)
        write(label + '.log', p.stdout)
        assert p.returncode == expected, f'{label}: exit {p.returncode}; see {label}.log'
        assert not any(s in p.stdout.lower() for s in ['out of resource', 'timed out', 'time out'])
        commands += 1
        return p.stdout

    text = fixture.read_text()
    source = write('source.dfy', text)
    inputs = fixture.parent / 'Inputs'
    stem = 'git-issue-466-js-group-ancestor-libraries'
    js = (inputs / (stem + '.js')).read_text()
    cs = (inputs / (stem + '.cs')).read_text()
    native_js, native_cs = write('native.js', js), write('native.cs', cs)
    owners = ['ForeignParent', 'ForeignParentRefined', 'ForeignChild', 'ForeignRefined']
    for owner in owners:
        write(owner + '.js', f'module.exports = globalThis.issue466AncestorOwners.{owner};\n')
    plain = ['--optimize-erasable-datatype-wrapper:false']
    flags = ['--verify-included-files', '--main-method', 'Checks.Main']
    expected_output = '41 41 41 41\n3 7 9\n17 19\ntrue true false\ntrue true\ntrue\n'
    oracle = run('source-cs', 'run', [source], flags + plain +
                 ['--target', 'cs', '--input', native_cs, '--output', directory / 'cs'])
    assert oracle.endswith(expected_output), 'independent reference missed a positive control'
    for label, extra in [('plain', plain), ('erased', []),
                         ('scheduled', plain + ['--additional-axioms', '--resolution-threads', '3'])]:
        actual = run('source-js-' + label, 'run', [source], flags + extra +
                     ['--target', 'js', '--input', native_js, '--output', directory / ('js-' + label)])
        assert actual == oracle, f'{label}: independent source runtimes differ'

    producer_text, remainder = text.split('// CONSUMER\n', 1)
    dependent_text, client_text = remainder.split('// CLIENT\n', 1)
    producer = write('producer.dfy', producer_text)
    consumer = write('consumer.dfy', remainder)
    archive = directory / 'parent.doo'
    run('archive', 'build', [producer], plain + ['-t:lib', '--output', archive])
    archived = []
    for target, foreign in [('cs', native_cs), ('js', native_js)]:
        actual = run('library-' + target, 'run', [consumer], flags + plain +
            ['--target', target, '--input', archive, '--input', foreign,
             '--output', directory / ('library-' + target)])
        assert actual.endswith(expected_output), f'{target}: archive-input runtime differs'
        archived.append(actual)
    assert archived[0] == archived[1], 'independent archive-input runtimes differ'

    emitted_producer = directory / 'parent.js'
    run('translate-producer', 'translate js', [producer], plain +
        ['--no-verify', '--include-runtime', '--output', emitted_producer])
    link = write('link.js', '''const fs = require('fs');
const files = process.argv.slice(2).map(file => fs.readFileSync(file, 'utf8'));
const program = files.slice(0, 2).join('\\n') + '\\n{\\n' + files.slice(2).join('\\n') + '\\n}';
new Function('require', '"use strict";\\n' + program)(require);
''')

    def execute(label, native, producer_js, consumer_js, expected=0):
        p = subprocess.run(['node', str(link), str(native), str(producer_js), str(consumer_js)],
                           cwd=directory, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=110)
        write(label + '.log', p.stdout)
        assert p.returncode == expected, label
        return p.stdout

    def separate(label, program, native):
        emitted_consumer = directory / (label + '.js')
        run('translate-' + label, 'translate js', [program], plain +
            ['--no-verify', '--include-runtime:false', '--library', archive, '--output', emitted_consumer])
        output = execute(label, native, emitted_producer, emitted_consumer)
        assert output == expected_output, f'{label}: separate linkage differs'
        return emitted_consumer

    separate('separate', consumer, native_js)
    # A concrete refinement is still lowered by its own group-aware producer.
    refined_tail = remainder.replace('import ParentA', 'import ParentA = ParentRefined')
    refined_consumer = write('refined-consumer.dfy', refined_tail)
    refined_source = write('refined-source.dfy', producer_text + refined_tail)
    refined_js = write('refined-native.js', js.replace('const selected = parent;', 'const selected = parentRefined;'))
    refined_cs = write('refined-native.cs', cs.replace('ForeignParent.', 'ForeignParentRefined.'))
    actual = run('refined-cs', 'run', [refined_source], flags + plain +
                 ['--target', 'cs', '--input', refined_cs, '--output', directory / 'refined-cs'])
    assert actual == oracle, 'refined ancestor independent runtime differs'
    actual = run('refined-js', 'run', [refined_source], flags + plain +
                 ['--target', 'js', '--input', refined_js, '--output', directory / 'refined-js'])
    assert actual == oracle, 'refined ancestor source runtime differs'
    separate('refined-separate', refined_consumer, refined_js)

    negative = write('negative.dfy', 'include "source.dfy"\n' + '''module Negative {
  import ChildA import Refined
  method WrongParent() { var value := ChildA.Viewer.Make(); assert value.Twice() == 27; }
  method LiveParent() { var value := Refined.Viewer.Make(); assert value.Token == 13; assert false; }
  method WrongGeneric() { var value := new ChildA.Mirror(); assert value.Echo(7) == 8; }
  method LiveGeneric() { var value := new Refined.Mirror(); assert value.Echo(7) == 7; assert false; }
}
''')
    for label, extra in [('plain', []), ('axioms', ['--additional-axioms'])]:
        errors = run('negative-' + label, 'verify', [negative], extra, 4)
        assert errors.count('Error: assertion might not hold') == 4 and '4 errors' in errors, errors

    # An ordinary acyclic producer has no group-native identity guarantee.
    acyclic_text = '''module {:extern "ForeignAcyclic"} Acyclic {
  trait {:extern "NativeRoot"} Root extends object { function AcyclicValue(): int { 3 } }
}
'''
    acyclic = write('acyclic.dfy', acyclic_text)
    acyclic_archive = directory / 'acyclic.doo'
    run('acyclic-archive', 'build', [acyclic], plain + ['-t:lib', '--output', acyclic_archive])
    invalid = write('acyclic-consumer.dfy', dependent_text.replace('  import ParentA\n', '  import ParentA\n  import Acyclic\n').replace(
        'View extends ParentA.Root', 'View extends ParentA.Root, Acyclic.Root'))
    errors = run('acyclic-library', 'translate js', [invalid], plain +
        ['--no-verify', '--library', archive, '--library', acyclic_archive, '--output', directory / 'invalid.js'], 3)
    assert 'ancestor supplied only as a library' in errors, errors
    errors = run('option-off', 'resolve', [source], ['--recursive-modules:false'], 2)
    assert 'cycle' in errors.lower(), errors
    print('Separate recursive-group ancestor producers matched independent C# execution.')
    print('Native identity, companions, generics, refinements, archives and library-only linkage checked.')
    print('8 negative/vacuity assertions and acyclic-producer/option-off rejection controls passed.')
    print(f'Dafny commands checked: {commands}.')


if __name__ == '__main__':
    main()
