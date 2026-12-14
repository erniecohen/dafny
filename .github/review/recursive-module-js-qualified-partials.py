#!/usr/bin/env python3
"""Compare qualified partial-class ownership with independent C# execution."""
from pathlib import Path
import subprocess
import sys


def main():
    dll, solver, fixture, directory = (Path(a).resolve() for a in sys.argv[1:])
    directory.mkdir(parents=True, exist_ok=True)
    commands = 0

    def write(name, content):
        path = directory / name
        path.write_text(content)
        return path

    def run(label, command, files, flags=(), expected=0):
        nonlocal commands
        args = ['dotnet', str(dll), *command.split(), '--type-system-refresh', '--member-invariants',
                '--recursive-modules', '--allow-external-contracts', '--standard-libraries:false',
                '--use-basename-for-filename', '--show-snippets:false', '--solver-path', str(solver)]
        if command != 'resolve':
            args += ['--cores', '2', '--verification-time-limit', '30', '--resource-limit', '50e6']
        result = subprocess.run(args + list(map(str, files)) + list(map(str, flags)), cwd=directory,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
        write(label + '.log', result.stdout)
        assert result.returncode == expected, f'{label}: exit {result.returncode}; see {label}.log'
        assert not any(s in result.stdout.lower() for s in ['out of resource', 'timed out', 'time out'])
        commands += 1
        return result.stdout

    text = fixture.read_text()
    source = write('source.dfy', text)
    native = '''let Qualified = {Owner: {RawBox: class { constructor(value) { this.value = value; } }, Box: class {
  constructor(value) { this.number = value; }
  Put(value) { this.number = value; }
  static Make(value) { return new this(value); }
}, Cell: class {
  constructor(descriptor) {
    if (!descriptor || !('Default' in descriptor)) throw new Error('missing native descriptor');
  }
}}};
const originalBox = Qualified.Owner.Box, originalCell = Qualified.Owner.Cell;
const originalRawBox = Qualified.Owner.RawBox;
let ForeignB, ForeignRefined, ForeignFinal;
const check = () => {
  const owners = [ForeignB, ForeignRefined, ForeignFinal];
  if (Qualified.Owner.Box !== originalBox || Qualified.Owner.Cell !== originalCell ||
      Qualified.Owner.RawBox !== originalRawBox ||
      Object.prototype.hasOwnProperty.call(originalBox, 'Tag') || Object.prototype.hasOwnProperty.call(originalCell.prototype, 'Read')) {
    throw new Error('qualified native base replaced or extended');
  }
  for (const owner of owners) {
    if (owner.Box === originalBox || owner.Cell === originalCell ||
        Object.getPrototypeOf(owner.Box) !== originalBox ||
        Object.getPrototypeOf(owner.Cell) !== originalCell) throw new Error('wrong native base');
  }
  if (new Set(owners.map(owner => owner.Box)).size !== 3 ||
      new Set(owners.map(owner => owner.Cell)).size !== 3) throw new Error('shared refinement wrapper');
  return true;
};
ForeignB = {__default: class {}, Check: check};
ForeignRefined = {__default: class {}, Check: check}; ForeignFinal = {__default: class {}, Check: check};
globalThis.issue466QualifiedOwners = {ForeignB, ForeignRefined, ForeignFinal};
'''
    preloaded = write('native-preloaded.js', native)
    foreign = write('foreign.js', native.replace('const originalBox', '{\nconst originalBox') + '}\n')
    for owner in ['ForeignB', 'ForeignRefined', 'ForeignFinal']:
        write(owner + '.js', f'module.exports = globalThis.issue466QualifiedOwners.{owner};\n')
    cs = write('foreign.cs', 'using System.Numerics;\n' + '\n'.join('''namespace %s {
  public partial class Box {
    public BigInteger number;
    public Box(BigInteger value) { number = value; }
    public void Put(BigInteger value) { number = value; }
    public static Box Make(BigInteger value) { return new Box(value); }
  }
  public partial class Cell<T> { }
  public partial class __default { public static bool Check() { return true; } }
}''' % owner for owner in ['ForeignB', 'ForeignRefined', 'ForeignFinal']) + '''
namespace A { public class RawBox { public RawBox(BigInteger value) { } } }
''')
    flags = ['--verify-included-files', '--main-method', 'Checks.Main']
    plain = ['--optimize-erasable-datatype-wrapper:false']
    oracle = run('source-cs', 'run', [source], flags + plain +
                 ['--target', 'cs', '--input', cs, '--output', directory / 'cs'])
    expected_output = '14 22 26\n38 17 17\n23 29\ntrue false false\ntrue false\ntrue\n'
    assert oracle.endswith(expected_output), 'reference runtime missed a positive control'
    for label, extra in [('plain', plain), ('erased', []),
                         ('scheduled', plain + ['--additional-axioms', '--resolution-threads', '3'])]:
        actual = run('source-js-' + label, 'run', [source], flags + extra +
                     ['--target', 'js', '--input', foreign, '--output', directory / ('js-' + label)])
        assert actual == oracle, f'{label}: independent runtimes differ'
    supplied = write('preloaded.dfy', text.replace(', "./ForeignB.js"', '')
                     .replace(', "./ForeignRefined.js"', '').replace(', "./ForeignFinal.js"', ''))
    actual = run('preloaded', 'run', [supplied], flags + plain +
                 ['--target', 'js', '--input', preloaded, '--output', directory / 'preloaded'])
    assert actual == oracle, 'preloaded owners differ'

    # A two-string type owner also works without an extern module object.
    # The compiler creates these module objects instead of extending native ones.
    local = write('local.dfy', text.replace('module {:extern "ForeignB", "./ForeignB.js"} B', 'module B')
                  .replace('module {:extern "ForeignRefined", "./ForeignRefined.js"} Refined', 'module Refined')
                  .replace('module {:extern "ForeignFinal", "./ForeignFinal.js"} Final', 'module Final')
                  .replace('method {:extern} Check() returns (result: bool) ensures result',
                           'method Check() returns (result: bool) ensures result { result := true; }'))
    actual = run('local-owners', 'run', [local], flags + plain +
                 ['--target', 'js', '--input', foreign, '--output', directory / 'local'])
    assert actual.endswith(expected_output), 'module-local qualified wrappers differ'

    producer_text, client_text = text.split('// CLIENT\n')
    producer, client = write('producer.dfy', producer_text), write('client.dfy', client_text)
    archive = directory / 'producer.doo'
    run('archive', 'build', [producer], plain + ['-t:lib', '--output', archive])
    archived = []
    for target, adapter in [('cs', cs), ('js', foreign)]:
        archived.append(run('archive-' + target, 'run', [client], flags + plain +
            ['--target', target, '--input', archive, '--input', adapter,
             '--output', directory / ('archive-' + target)]))
    assert archived[0] == archived[1] and archived[0].endswith(expected_output), 'archive runtimes differ'

    emitted_producer, emitted_client = directory / 'producer.js', directory / 'client.js'
    run('translate-producer', 'translate js', [producer], plain +
        ['--no-verify', '--include-runtime', '--output', emitted_producer])
    run('translate-client', 'translate js', [client], plain +
        ['--no-verify', '--include-runtime:false', '--library', archive, '--output', emitted_client])
    link = write('link.js', '''const fs = require('fs');
const sources = process.argv.slice(2).map(file => fs.readFileSync(file, 'utf8'));
const program = sources.slice(0, 2).join('\\n') + '\\n{\\n' + sources.slice(2).join('\\n') + '\\n}';
new Function('require', '"use strict";\\n' + program)(require);
''')
    result = subprocess.run(['node', str(link), str(foreign), str(emitted_producer), str(emitted_client)],
        cwd=directory, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
    write('separate-link.log', result.stdout)
    assert result.returncode == 0 and result.stdout == expected_output, 'separate linkage differs'

    negative = write('negative.dfy', 'include "source.dfy"\n' + '''module Negative {
  import A
  import B
  import Final
  method WrongNative() { var b := new B.Box(0, 7); assert b.Twice() == 15; }
  method LiveNative() { var b := new Final.Box(0, 7); assert b.Twice() == 14; assert false; }
  method WrongGenerated() { var c := new B.Cell<A.Wrapped>(A.Wrap(23)); assert c.Read().value == 24; }
  method LiveGenerated() { var c := new Final.Cell<int>(29); assert c.Read() == 29; assert false; }
}
''')
    for label, extra in [('plain', []), ('axioms', ['--additional-axioms'])]:
        errors = run('negative-' + label, 'verify', [negative], extra, 4)
        assert errors.count('Error: assertion might not hold') == 4 and '4 errors' in errors, errors
    # A tuple containing an array still needs the mutable-payload exclusion.
    for label, bad, message in [
        ('storage', text.replace('    function Twice():', '    var GeneratedStorage: (array<int>, int)\n    function Twice():'),
         'native constructors require shareable prototype defaults'),
        ('inherited-storage', text.replace('module A {',
             'module A { trait {:extern "Qualified.Owner", "Storage"} Storage extends object { var {:extern} Number: int var Unsafe: (array<int>, int) }').replace(
             '"Box"} Box {\n    var {:extern "number"} Number: int', '"Box"} Box extends A.Storage {'),
         'native constructors require shareable prototype defaults'),
        ('qualified-constructor', text.replace('constructor {:extern}', 'constructor {:extern "Bad", "Init"}'),
         'constructor qualifiers on their type owner'),
        ('generated-base-owner', text.replace('"Qualified.Owner", "Box"', '"ForeignB", "Box"'),
         'qualified partial-class bases outside generated declaration slots'),
        ('refined-base-owner', text.replace('"Qualified.Owner", "Box"', '"ForeignFinal", "Box"'),
         'qualified partial-class bases outside generated declaration slots'),
        ('nested-base-owner', text.replace('"Qualified.Owner", "Box"', '"ForeignB.Cell.Nested", "Box"'),
         'qualified partial-class bases outside generated declaration slots'),
    ]:
        errors = run('invalid-' + label, 'translate js', [write('invalid-' + label + '.dfy', bad)],
                     ['--no-verify'], 3)
        assert message in errors, errors
    errors = run('option-off', 'resolve', [source], ['--recursive-modules:false'], 2)
    assert 'cycle' in errors.lower(), errors
    print('Qualified partial-class native and generated constructors matched independent C# execution.')
    print('Required, preloaded and local owners, refinements, descriptors, archive and separate link checked.')
    print('8 negative/vacuity assertions and 7 rejection controls passed.')
    print(f'Dafny commands checked: {commands}.')


if __name__ == '__main__':
    main()
