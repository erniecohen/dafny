#!/usr/bin/env python3
"""Qualify native-constructor prototype defaults without trusting extern contracts."""
from pathlib import Path
import subprocess
import sys


def main():
    dll, solver, fixture, inputs, directory = (Path(a).resolve() for a in sys.argv[1:])
    directory.mkdir(parents=True, exist_ok=True)
    commands = 0

    def write(name, text):
        path = directory / name
        path.write_text(text)
        return path

    def run(label, command, files, flags=(), expected=0):
        nonlocal commands
        args = ['dotnet', str(dll), *command.split(), '--type-system-refresh', '--member-invariants',
                '--recursive-modules', '--allow-external-contracts', '--standard-libraries:false', '--general-newtypes',
                '--use-basename-for-filename', '--show-snippets:false', '--solver-path', str(solver)]
        if command != 'resolve':
            args += ['--cores', '2', '--verification-time-limit', '30', '--resource-limit', '50e6']
        result = subprocess.run(args + list(map(str, files)) + list(map(str, flags)), cwd=directory,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
        write(label + '.log', result.stdout)
        assert result.returncode == expected, f'{label}: exit {result.returncode}; see {label}.log'
        assert not any(s in result.stdout.lower() for s in ['out of resource', 'timed out', 'time out']), label
        commands += 1
        return result.stdout

    source = write('source.dfy', fixture.read_text())
    native_js = inputs / 'issue466_prototype_defaults.js'
    native_cs = inputs / 'issue466_prototype_defaults.cs'
    plain = ['--optimize-erasable-datatype-wrapper:false']
    expected = '0 true true false true\nfalse false\ntrue true true\nfalse false\n'
    for label, flags in [('plain', plain), ('erased', []),
                         ('scheduled', plain + ['--additional-axioms', '--resolution-threads', '3'])]:
        # Compare the independently emitted C# initialization order, including a
        # second instance and a concrete refinement, rather than just contracts.
        cs = run('cs-' + label, 'run', [source], flags +
                 ['--target', 'cs', '--input', native_cs, '--output', directory / ('cs-' + label)])
        assert cs.endswith('\n' + expected), label
        js = run('js-' + label, 'run', [source], flags +
                 ['--target', 'js', '--input', native_js, '--output', directory / ('js-' + label)])
        assert js == cs, f'{label}: independent runtime outputs differ'

    qualified = write('qualified.dfy', fixture.read_text().replace(
        'class {:extern} Cell extends Storage',
        'class {:extern "NativePool", "Cell"} Cell extends Storage'))
    qualified_js = write('qualified.js', native_js.read_text() + '\nlet NativePool = {Cell: nativeDefaults().Cell};\n')
    cs = run('qualified-cs', 'run', [qualified], plain +
             ['--target', 'cs', '--input', native_cs, '--output', directory / 'qualified-cs'])
    js = run('qualified-js', 'run', [qualified], plain +
             ['--target', 'js', '--input', qualified_js, '--output', directory / 'qualified-js'])
    assert js == cs and js.endswith('\n' + expected), 'qualified native base differs'
    required = write('required.dfy', fixture.read_text().replace(
        '"NativeDefaults"}', '"NativeDefaults", "./NativeDefaults.js"}').replace(
        '"RefinedDefaults"}', '"RefinedDefaults", "./RefinedDefaults.js"}'))
    prelude = write('required.js', '{\n' + native_js.read_text() +
        '\nglobalThis.prototypeOwners = {NativeDefaults, RefinedDefaults};\n}\n')
    for owner in ['NativeDefaults', 'RefinedDefaults']:
        write(owner + '.js', 'module.exports = globalThis.prototypeOwners.' + owner + ';\n')
    js = run('required-js', 'run', [required], plain +
             ['--target', 'js', '--input', prelude, '--output', directory / 'required-js'])
    assert js == cs, 'required native owner differs'

    producer_text, client_text = fixture.read_text().split('// CLIENT\n')
    producer = write('producer.dfy', producer_text)
    consumer = write('client.dfy', client_text)
    archive = directory / 'group.doo'
    run('archive', 'build', [producer], plain + ['-t:lib', '--output', archive])
    cs = run('archive-cs', 'run', [consumer], plain +
             ['--target', 'cs', '--input', archive, '--input', native_cs, '--output', directory / 'archive-cs'])
    js = run('archive-js', 'run', [consumer], plain +
             ['--target', 'js', '--input', archive, '--input', native_js, '--output', directory / 'archive-js'])
    assert js == cs and js.endswith('\n' + expected), 'archive runtimes differ'
    emitted_producer = directory / 'producer.js'
    emitted_consumer = directory / 'consumer.js'
    run('producer', 'translate js', [producer], plain +
        ['--no-verify', '--include-runtime', '--output', emitted_producer])
    run('consumer', 'translate js', [consumer], plain +
        ['--no-verify', '--include-runtime:false', '--library', archive, '--output', emitted_consumer])
    link = subprocess.run(['node', str(inputs / 'git-issue-466-js-extern-link.js'), str(native_js),
                           str(emitted_producer), str(emitted_consumer)], cwd=directory, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
    write('link.log', link.stdout)
    assert link.returncode == 0 and link.stdout == expected, 'separate linkage differs'

    negative = write('negative.dfy', '''include "producer.dfy"
module Negative {
  import A
  method WrongWrite() { var c := new A.Cell(true); assert !c.Read(); }
  method LiveWrite() { var c := new A.Cell(true); assert c.Read(); assert false; }
  method WrongInherited() { var c := new A.Cell(true); assert !c.InheritedRead(); }
  method LiveInherited() { var c := new A.Cell(true); assert c.InheritedRead(); assert false; }
  method WrongExplicit() { var c := new A.Cell.Explicit(false); assert c.Read(); }
  method LiveExplicit() { var c := new A.Cell.Explicit(false); assert !c.Read(); assert false; }
  method WrongGeneric() { var c := new A.Generic<int>(); assert c.Read(); }
  method LiveGeneric() { var c := new A.Generic<int>(); assert !c.Read(); assert false; }
}
''')
    for label, flags in [('plain', []), ('axioms', ['--additional-axioms'])]:
        errors = run('negative-' + label, 'verify', [negative], flags, 4)
        assert errors.count('Error: assertion might not hold') == 8 and '8 errors' in errors, errors

    for label, field, declarations, diagnostic in [
            ('phantom-descriptor', 'B.Phantom<T>', '', 'per-instance type descriptor'),
            ('function-descriptor', '() -> T', '', 'per-instance type descriptor'),
            ('generic-newtype', 'B.GenericDefault<T>',
             'newtype GenericDefault<T(0)> = x: int | 0 <= x witness 0', 'per-instance type descriptor'),
            ('function-witness', 'B.Callable',
             'function {:extern "NativeDefaults", "CallableWitness"} CallableWitness(): () -> array<int>\n'
             '  type Callable = x: (() -> array<int>) | true witness CallableWitness()', 'mutable reference storage'),
            ('class-default', 'B.NoDefault', 'class NoDefault { constructor() { } }', 'no compilable default'),
            ('nested-array', 'B.Mutable', 'datatype Mutable = Mutable(data: array<int>)', 'mutable reference storage'),
            ('descriptor', 'T', '', 'per-instance type descriptor'),
            ('nested-descriptor', 'B.Holder<T>', 'datatype Holder<T(0)> = Holder(value: T)', 'per-instance type descriptor'),
            ('recursive-witness', 'B.UnsafeWitness',
             'datatype Growing<T> = Nil | Cons(value: T, tail: Growing<array<int>>)\n'
             '  function {:extern "NativeDefaults", "GrowingWitness"} GrowingWitness(): Growing<int>\n'
             '  type UnsafeWitness = x: Growing<int> | true witness GrowingWitness()', 'mutable reference storage'),
            ('witness', 'B.Shared', 'function {:extern "NativeDefaults", "ArrayWitness"} ArrayWitness(): array?<int>\n  type Shared = x: array?<int> | true witness ArrayWitness()', 'mutable reference storage'),
    ]:
        # Compiled witnesses are conservatively checked for mutable references:
        # they can choose a non-null value even when the carrier defaults to null.
        invalid = write('invalid-' + label + '.dfy', producer_text.replace(
            '    var Empty: seq<T>', '    var Empty: seq<T>\n    var Unsafe: ' + field).replace(
            '  datatype Token = Token(flag: bool)', '  datatype Token = Token(flag: bool)\n  ' + declarations))
        flags = ['--no-verify'] + (['--extended-newtype-bases'] if label == 'generic-newtype' else [])
        errors = run('invalid-' + label, 'translate js', [invalid], flags, 3)
        assert 'require shareable prototype defaults' in errors and diagnostic in errors, errors
    for field in ['array<int>', 'array2<int>']:
        admitted = write('admitted-' + field.split('<')[0] + '.dfy', producer_text.replace(
            '    var Empty: seq<T>', '    var Empty: seq<T>\n    var Fresh: ' + field))
        run('admitted-' + field.split('<')[0], 'translate js', [admitted], ['--no-verify'])
    inherited = write('admitted-inherited-array.dfy', producer_text.replace(
        'trait Storage extends object { var Inherited: bool }',
        'trait Storage extends object { var Inherited: bool var Unsafe: array<int> }'))
    run('admitted-inherited-array', 'translate js', [inherited], ['--no-verify'])
    off = run('option-off', 'resolve', [source], ['--recursive-modules:false'], 2)
    assert 'cycle' in off.lower(), off
    print('Native super reads, preserved writes, explicit initialization and independent C# runtimes agree.')
    print('Both wrapper modes, refinements, archive and separate-link initialization passed.')
    print('16 negative/vacuity assertions, 3 fresh-array admissions and 11 rejection controls passed.')
    print(f'Dafny commands checked: {commands}.')


if __name__ == '__main__':
    main()
