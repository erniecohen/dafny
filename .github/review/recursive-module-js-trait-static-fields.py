#!/usr/bin/env python3
"""Qualify native trait constant owners against independent C# execution."""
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
        result = subprocess.run(args + list(map(str, files)) + list(map(str, flags)), cwd=directory,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=110)
        write(label + '.log', result.stdout)
        assert result.returncode == expected, f'{label}: exit {result.returncode}; see {label}.log'
        assert not any(s in result.stdout.lower() for s in ['out of resource', 'timed out', 'time out'])
        commands += 1
        return result.stdout

    text = fixture.read_text()
    source = write('source.dfy', text)
    # C# requires static extern fields on classes rather than trait companions.
    # This fixture uses no trait instances or subtyping: replacing only these
    # declaration kinds preserves every observed static signature and body.
    reference = write('reference.dfy', text.replace('  trait ', '  class '))
    native_js = write('native.js', '''let Native, Other;
const nativeTrait = class { static get second() { return new BigNumber(-1); } };
const nativeLocal = class { static get first() { return new BigNumber(-2); } };
const nativeGeneric = class { static zero() { throw new Error('wrong generic owner'); } };
let descriptors = 0;
Native = {
  Types: {Foreign: nativeTrait, Local: nativeLocal, Generic: nativeGeneric},
  Values: {get first() { return new BigNumber(37); }, get second() { return new BigNumber(73); }},
  Generic: {zero(rtd) {
    if (!rtd || !('Default' in rtd)) throw new Error('missing type descriptor');
    descriptors++;
    return rtd.Default;
  }},
  Tools: {Check() {
    if (Native.Types.Foreign !== nativeTrait || Native.Types.Local !== nativeLocal ||
        Native.Types.Generic !== nativeGeneric || !nativeLocal.first.isEqualTo(-2) ||
        !nativeLocal.Read().isEqualTo(37) || !nativeTrait.second.isEqualTo(-1) ||
        !nativeTrait.Read().isEqualTo(73) || descriptors < 3) throw new Error('native owner changed');
    return true;
  }}
};
Other = {Values: {get first() { return new BigNumber(61); }}};
''')
    native_cs = write('native.cs', '''using System.Numerics;
namespace Native {
  public static class Values {
    public static BigInteger first => new BigInteger(37);
    public static BigInteger second => new BigInteger(73);
  }
  public static class Generic<T> {
    public static T zero(Dafny.TypeDescriptor<T> descriptor) => descriptor.Default();
  }
  public static class Tools { public static bool Check() { return true; } }
}
namespace Other { public static class Values { public static BigInteger first => new BigInteger(61); } }
namespace Native.Types { public class Foreign { } public class Local { } public class Generic<T> { } }
''')
    flags = ['--verify-included-files', '--main-method', 'Checks.Main']
    plain = ['--optimize-erasable-datatype-wrapper:false']
    oracle = run('source-cs', 'run', [reference], flags + plain +
                 ['--target', 'cs', '--input', native_cs, '--output', directory / 'cs'])
    output = '37 61 73\n73 73\n0 false\n0 9\ntrue\n'
    assert oracle.endswith(output), 'reference runtime missed a positive control'
    for label, extra in [('plain', plain), ('erased', []),
                         ('scheduled', plain + ['--additional-axioms', '--resolution-threads', '3'])]:
        actual = run('source-js-' + label, 'run', [source], flags + extra +
                     ['--target', 'js', '--input', native_js, '--output', directory / ('js-' + label)])
        assert actual == oracle, f'{label}: independent runtimes differ'

    producer_text, client_text = text.split('// CLIENT\n', 1)
    producer, client = write('producer.dfy', producer_text), write('client.dfy', client_text)
    reference_producer = write('reference-producer.dfy', producer_text.replace('  trait ', '  class '))
    archive = directory / 'producer.doo'
    run('archive', 'build', [producer], plain + ['-t:lib', '--output', archive])
    reference_archive = directory / 'reference.doo'
    run('reference-archive', 'build', [reference_producer], plain + ['-t:lib', '--output', reference_archive])
    archived = []
    for target, foreign in [('cs', native_cs), ('js', native_js)]:
        actual = run('archive-' + target, 'run', [client], flags + plain +
            ['--target', target, '--input', reference_archive if target == 'cs' else archive, '--input', foreign,
             '--output', directory / ('archive-' + target)])
        archived.append(actual)
    assert archived[0] == archived[1] and archived[0].endswith(output), 'archive runtimes differ'
    emitted_producer, emitted_client = directory / 'producer.js', directory / 'client.js'
    run('translate-producer', 'translate js', [producer], plain +
        ['--no-verify', '--include-runtime', '--output', emitted_producer])
    run('translate-client', 'translate js', [client], plain +
        ['--no-verify', '--include-runtime:false', '--library', archive, '--output', emitted_client])
    link = write('link.js', '''const fs = require('fs');
const files = process.argv.slice(2).map(file => fs.readFileSync(file, 'utf8'));
const program = files.slice(0, 2).join('\\n') + '\\n{\\n' + files.slice(2).join('\\n') + '\\n}';
new Function('require', '"use strict";\\n' + program)(require);
''')
    result = subprocess.run(['node', str(link), str(native_js), str(emitted_producer), str(emitted_client)],
        cwd=directory, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=110)
    write('link.log', result.stdout)
    assert result.returncode == 0 and result.stdout == output, 'separate linkage differs'

    negative = write('negative.dfy', 'include "source.dfy"\n' + '''module Negative {
  import TraitA import TraitB import TraitFinal
  method WrongOwner() { assert TraitA.Local.First != TraitA.Local.First; }
  method LiveOwner() { assert TraitFinal.Foreign.Read() == TraitFinal.Foreign.Second; assert false; }
  method WrongGeneric() { assert TraitB.Generic<int>.Read() != TraitB.Generic<int>.Zero; }
  method LiveGeneric() { assert TraitFinal.Generic<TraitA.Wrapped>.Read() == TraitFinal.Generic<TraitA.Wrapped>.Zero; assert false; }
}
''')
    for label, extra in [('plain', []), ('axioms', ['--additional-axioms'])]:
        errors = run('negative-' + label, 'verify', [negative], extra, 4)
        assert errors.count('Error: assertion might not hold') == 4 and '4 errors' in errors, errors
    for label, bad, message in [
        ('generated-trait', text.replace('module TraitB {', 'module TraitB { trait Generated { static const {:extern "Native.Values", "first"} Value: int }'),
         ('qualified extern fields to be instance fields', 'qualified extern static fields on traits')),
        ('constructor', text.replace('  trait {:extern "Native.Types", "Generic"} Generic<T(0)> {',
            '  class {:extern "Native.Types", "Bad"} Bad { constructor {:extern "Native", "Init"} () }\n  trait {:extern "Native.Types", "Generic"} Generic<T(0)> {'),
         'constructor qualifiers on their type owner'),
        ('acyclic-ancestor', text.replace('module TraitB {', 'module TraitB { import Parents').replace(
             '"Foreign"} Foreign {', '"Foreign"} Foreign extends Parents.Parent {') +
             '\nmodule {:extern "Parents"} Parents { trait {:extern} Parent { static const {:extern "Native.Values", "second"} Value: int } }\n',
         ('qualified extern fields to be instance fields', 'qualified extern static fields on traits')),
    ]:
        errors = run('invalid-' + label, 'translate js', [write('invalid-' + label + '.dfy', bad)],
                     ['--no-verify'], 3)
        assert any(part in errors for part in (message if isinstance(message, tuple) else (message,))), errors
    errors = run('option-off', 'resolve', [source], ['--recursive-modules:false'], 2)
    assert 'cycle' in errors.lower(), errors
    print('Trait static constants matched independent C# execution.')
    print('Explicit owners, native identity, descriptors, refinements, archive and separate linkage checked.')
    print('8 negative/vacuity assertions and 4 rejection controls passed.')
    print(f'Dafny commands checked: {commands}.')


if __name__ == '__main__':
    main()
