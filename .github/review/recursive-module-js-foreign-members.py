#!/usr/bin/env python3
"""Compare recursive JavaScript foreign trait and receiver linkage with C#."""
from pathlib import Path
import subprocess
import sys


def main():
    dll, solver, fixture, directory = (Path(a).resolve() for a in sys.argv[1:])
    directory.mkdir(parents=True, exist_ok=True)
    inputs = fixture.parent / 'Inputs'
    commands = 0

    def write(name, content):
        path = directory / name
        path.write_text(content)
        return path

    def run(label, command, files, flags=(), expected=0, recursive=True):
        nonlocal commands
        args = ['dotnet', str(dll), command]
        if command == 'translate':
            args.append('js')
        args += ['--type-system-refresh', '--member-invariants', '--standard-libraries:false',
                 '--allow-external-contracts', '--general-traits=legacy', '--general-newtypes',
                 '--use-basename-for-filename', '--show-snippets:false', '--solver-path', str(solver)]
        if recursive:
            args.append('--recursive-modules')
        if command != 'resolve':
            args += ['--cores', '2', '--verification-time-limit', '30', '--resource-limit', '50e6']
        result = subprocess.run(args + list(map(str, files)) + list(map(str, flags)), cwd=directory,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
        (directory / (label + '.log')).write_text(result.stdout)
        assert result.returncode == expected, f'{label}: exit {result.returncode}; see {label}.log'
        assert not any(s in result.stdout.lower() for s in ['out of resource', 'timed out', 'time out'])
        commands += 1
        return result.stdout

    text = fixture.read_text()
    source = write('source.dfy', text)
    native = (inputs / 'git-issue-466-js-foreign-members.js').read_text()
    foreign_js = write('foreign.js', native.replace('let ForeignOutside', '{\nlet ForeignOutside') + '}\n')
    preloaded_js = write('native-preloaded.js', native)
    foreign_cs = write('foreign.cs', (inputs / 'git-issue-466-js-foreign-members.cs').read_text())
    for owner in ['ForeignOutside', 'ForeignB', 'ForeignRefined', 'ForeignFinal']:
        write(owner + '.js', f'''const captured = globalThis.issue466Owners.{owner};
module.exports = captured;
// Foreign initialization may retain native identities. Calls into generated
// siblings must wait until generated module initialization has completed.
''')
    flags = ['--verify-included-files', '--main-method', 'Checks.Main']
    plain = ['--optimize-erasable-datatype-wrapper:false']
    oracle = run('source-cs', 'run', [source], flags + plain +
                 ['--target', 'cs', '--input', foreign_cs, '--output', directory / 'cs'])
    expected_output = ('74 80\n38 42 44\n54 60\n71\n31 37 41\n1 1 1 1\n13 19 17 5\n'
                       'true true true false\n67\n53 59\ntrue\n61 59\n')
    assert oracle.endswith(expected_output), 'reference runtime did not reach every positive control'
    for label, extra in [('plain', plain), ('scheduled', plain + ['--additional-axioms', '--resolution-threads', '3']),
                         ('erased', [])]:
        actual = run('source-js-' + label, 'run', [source], flags + extra +
                     ['--target', 'js', '--input', foreign_js, '--output', directory / ('js-' + label)])
        assert actual == oracle, f'{label}: independent runtimes differ\n{actual}\n{oracle}'
    # Preloaded extern owners exercise the same linkage without require.
    preloaded = write('preloaded.dfy', text.replace(', "./ForeignOutside.js"', '')
                      .replace(', "./ForeignB.js"', '').replace(', "./ForeignRefined.js"', '')
                      .replace(', "./ForeignFinal.js"', ''))
    actual = run('preloaded-js', 'run', [preloaded], flags + plain +
                 ['--target', 'js', '--input', preloaded_js, '--output', directory / 'preloaded'])
    assert actual == oracle, 'preloaded runtimes differ'
    # Certify the complete acyclic owner. The group producer must also emit its
    # imported ancestors; a library-only group consumer remains rejected.
    ancestor, rest = text.split('module A {', 1)
    group, client = ('module A {' + rest).split('module Checks {', 1)
    producer = write('producer.dfy', group)
    consumer = write('client.dfy', 'module Checks {' + client)
    relocated = directory / 'relocated'
    relocated.mkdir(exist_ok=True)
    moved = relocated / 'renamed.dfy'
    moved.write_text(ancestor)
    archive = directory / 'ancestor.doo'
    run('archive', 'build', [moved], plain + ['-t:lib', '--output', archive])
    archived = []
    for target, foreign in [('cs', foreign_cs), ('js', foreign_js)]:
        archived.append(run('archive-' + target, 'run', [consumer], flags + plain +
            ['--target', target, '--input', producer, '--input', archive, '--input', foreign,
             '--output', directory / ('archive-' + target)]))
    assert archived[0] == archived[1], 'archive runtimes differ'
    emitted_producer, emitted_consumer = directory / 'producer.js', directory / 'consumer.js'
    run('translate-producer', 'translate', [producer, archive], plain +
        ['--no-verify', '--include-runtime', '--output', emitted_producer])
    separate = write('separate-client.dfy', '''module Separate {
  import Outside
  method {:main} Main() {
    var value := Outside.NativeObject(7);
    print value is Outside.Root, "\\n";
    if value is Outside.Root { print (value as Outside.Root).Twice(), "\\n"; }
  }
}
''')
    run('translate-consumer', 'translate', [separate], plain +
        ['--no-verify', '--include-runtime:false', '--library', archive, '--output', emitted_consumer])
    link = write('link.js', '''const fs = require('fs');
const sources = process.argv.slice(2).map(file => fs.readFileSync(file, 'utf8'));
const program = sources.slice(0, 2).join('\\n') + '\\n{\\n' + sources.slice(2).join('\\n') + '\\n}';
new Function('require', '"use strict";\\n' + program)(require);
''')
    result = subprocess.run(['node', str(link), str(foreign_js), str(emitted_producer), str(emitted_consumer)],
        cwd=directory, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
    (directory / 'link.log').write_text(result.stdout)
    assert result.returncode == 0, 'separate JavaScript execution failed'
    reference = run('link-cs', 'run', [separate], plain + ['--no-verify', '--main-method', 'Separate.Main',
        '--target', 'cs', '--input', producer, '--input', archive, '--input', foreign_cs,
        '--output', directory / 'link-cs'])
    assert result.stdout == 'true\n26\n', 'separate execution did not reach the generated ancestor'
    assert reference == '\nDafny program verifier did not attempt verification\n' + result.stdout
    emitted = emitted_producer.read_text()
    for owner in ['ForeignOutside', 'ForeignB', 'ForeignRefined', 'ForeignFinal']:
        assert emitted.count(f'require("./{owner}.js")') == 1, owner
    invalid = run('library-only-owner', 'translate', [producer], plain +
                  ['--no-verify', '--library', archive], 3)
    assert 'ancestor supplied only as a library' in invalid, invalid

    negative = write('negative.dfy', 'include "source.dfy"\n' + '''module Negative {
  import B
  import Final
  method WrongMethod() { var v := new B.Mirror(7); var r := v.Next(13); assert r == 15; }
  method LiveMethod() { var v := new Final.Mirror(7); var r := v.Next(13); assert r == 14; assert false; }
  method WrongTrait() { var v := new B.Mirror(7); assert v.Value() == 39; }
  method LiveTrait() { var v := new Final.Mirror(7); assert v.Value() == 38; assert false; }
  method WrongAncestor() { var v := new B.Mirror(7); assert v.Twice() == 27; }
  method LiveAncestor() { var v := new Final.Mirror(7); assert v.Twice() == 26; assert false; }
  method WrongOwner() { var v := new B.Mirror(7); assert v.One() == 2; }
  method LiveOwner() { var v := new Final.Mirror(7); assert v.One() == 1; assert false; }
  method WrongReceiver() { var b := new B.Box(7); b.Set(11); assert b.Number == 12; }
  method LiveReceiver() { var b := new Final.Box(7); b.Number := 13; assert b.Number == 13; assert false; }
}
''')
    for label, extra in [('plain', []), ('axioms', ['--additional-axioms'])]:
        errors = run('negative-' + label, 'verify', [negative], extra, 4)
        assert errors.count('Error: assertion might not hold') == 10, errors
        assert '10 errors' in errors, errors
    # A tuple containing an array still needs the mutable-payload exclusion.
    for label, bad, message in [
        ('qualified-storage', text.replace('class {:extern "Qualified.Owner", "Box"} Box {',
             'class {:extern "Qualified.Owner", "Box"} Box { var GeneratedStorage: (array<int>, int)'),
         'native constructors require shareable prototype defaults'),
        ('qualified-constructor', text.replace('constructor {:extern} (value: int)',
             'constructor {:extern "Ignored.Owner", "Init"} (value: int)'),
         'constructor qualifiers on their type owner'),
        ('unbound-receiver', text.replace('class {:extern "Qualified.Owner", "Box"} Box', 'class Box').replace(
             'constructor {:extern} (value: int) ensures Number == value',
             'constructor (value: int) ensures Number == value { Number := value; }').replace(
             'function {:extern} Read(): int reads this',
             'function {:extern "Qualified.Owner", "Read"} Read(): int reads this').replace(
             'static method {:extern} Make', 'static method {:extern "Qualified.Owner.Box", "Make"} Make'),
         'receiver-based or unqualified extern members in an extern type or module'),
        ('qualified-static-trait-field', text.replace('module A {',
             'module A { trait StaticTrait { static const {:extern "Ignored.Owner", "number"} StaticNumber: int }'),
         'qualified extern static fields on traits'),
        ('missing-owner', text.replace('module {:extern "ForeignB", "./ForeignB.js"} B', 'module B'),
         'an extern module or a two-argument type owner'),
    ]:
        errors = run('invalid-' + label, 'translate', [write('invalid-' + label + '.dfy', bad)],
                     ['--no-verify'], 3)
        assert message in errors, errors
    off = run('option-off', 'resolve', [source], expected=2, recursive=False)
    assert 'cycle' in off.lower(), off
    print('Foreign trait companions, qualified owners and receiver runtime comparisons passed.')
    print('Source, preloaded owners, both wrapper modes, scheduled resolution, archive and separate link checked.')
    print('20 negative/vacuity assertions and 6 rejection controls passed.')
    print(f'Dafny commands checked: {commands}.')


if __name__ == '__main__':
    main()
