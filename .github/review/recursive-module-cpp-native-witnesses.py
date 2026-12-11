#!/usr/bin/env python3
"""Qualify descriptor-free native newtype witnesses against independent C# output."""
from pathlib import Path
import json
import platform
import shutil
import subprocess
import sys


def main():
    dll, solver, fixture, directory = (Path(a).resolve() for a in sys.argv[1:])
    directory.mkdir(parents=True, exist_ok=True)
    inputs = fixture.parent / 'Inputs'

    def write(name, text):
        path = directory / name
        path.write_text(text)
        return path

    def invoke(label, args):
        result = subprocess.run(list(map(str, args)), cwd=directory, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=110)
        (directory / (label + '.log')).write_text(result.stdout)
        return result

    def run(label, command, files, flags=(), expected=0, target=None, recursive=True):
        args = ['dotnet', dll, command]
        if command == 'translate':
            args.append('cpp')
        args += ['--type-system-refresh', '--member-invariants', '--standard-libraries:false',
                 '--show-snippets:false', '--use-basename-for-filename', '--unicode-char:false']
        if command != 'resolve':
            args += ['--solver-path', solver, '--cores', '2', '--verification-time-limit', '30',
                     '--resource-limit', '16000000']
        if recursive:
            args.append('--recursive-modules')
        if target:
            args += ['--target', target]
        result = invoke(label, args + list(files) + list(flags))
        assert result.returncode == expected, f'{label}: exit {result.returncode}; see {label}.log'
        assert not any(s in result.stdout.lower() for s in ['out of resource', 'timed out', 'time out'])
        return result.stdout

    text = fixture.read_text().replace('"Inputs/git-issue-466-stage7-library.dfy"',
                                       json.dumps(str(inputs / 'git-issue-466-stage7-library.dfy')))
    source = write('source.dfy', text)
    flags = ['--verify-included-files', '--main-method', 'Checks.Main']
    plain = ['--optimize-erasable-datatype-wrapper:false']
    oracle = run('source-cs', 'run', [source], flags + plain + ['--output', directory / 'cs'], target='cs')
    output = ('6 7 8\n10 9 8 7\n42\n2\n4 3\ntrue true true true true\ntrue true true\n'
              '18446744073709551615 -9223372036854775808 65535\ntrue true true true\n9\n'
              'true true true true\n-17 true\n')
    assert oracle.endswith(output), 'reference runtime did not reach every positive control'
    for label, extra in [('plain', plain), ('scheduled', plain + ['--additional-axioms', '--resolution-threads', '3']),
                         ('erased', [])]:
        actual = run('source-cpp-' + label, 'run', [source], flags + extra +
                     ['--output', directory / ('cpp-' + label)], target='cpp')
        assert actual == oracle, f'{label}: independent runtimes differ'

    producer_text, client_text = text.split('// CLIENT\n', 1)
    producer, client = write('producer.dfy', producer_text), write('client.dfy', client_text)
    archive = directory / 'producer.doo'
    run('archive', 'build', [producer], plain + ['--verify-included-files', '--output', archive], target='lib')
    archived = []
    for target in ['cs', 'cpp']:
        actual = run('archive-' + target, 'run', [client], flags + plain +
            ['--input', archive, '--output', directory / ('archive-' + target)], target=target)
        assert actual.endswith(output), f'{target}: archive output changed'
        archived.append(actual)
    assert archived[0] == archived[1], 'archive runtimes differ'

    emitted_producer, emitted_client = directory / 'producer.cpp', directory / 'client.cpp'
    run('translate-producer', 'translate', [producer], plain + ['--no-verify', '--output', emitted_producer])
    run('translate-client', 'translate', [client, emitted_producer.with_suffix('.h')], plain +
        ['--no-verify', '--library', archive, '--output', emitted_client])
    # Separately translated sources share one translation unit. This retains the
    # runtime header's ordinary linkage convention rather than inventing a binary ABI.
    link = write('link.cpp', '\n'.join([
        '#include "producer.cpp"',
        'static const bool checked_defaults = []() {',
        '  if (NativeA::class_Generic<mpz_class>::get_Default() != 23 ||',
        '      NativeFinal::class_Generic<bool>::get_Default() != 23 ||',
        '      NativeA::class_GenericSigned<bool, mpz_class>::get_Default() != -17) std::abort();',
        '  return true;',
        '}();',
        '#include "client.cpp"', '']))
    cpp_flags = ['-std=c++17', '-I', directory, '-I', dll.parent]
    if platform.system() == 'Darwin':
        prefix = invoke('gmp-prefix', ['brew', '--prefix', 'gmp'])
        assert prefix.returncode == 0
        cpp_flags += ['-isystem', Path(prefix.stdout.strip()) / 'include', '-L' + prefix.stdout.strip() + '/lib']
    compiler = shutil.which('g++')
    assert compiler, 'C++ qualification requires g++'
    executable = directory / 'linked'
    built = invoke('link-build', [compiler] + cpp_flags + [link, '-lgmpxx', '-lgmp', '-o', executable])
    assert built.returncode == 0, 'separate linkage failed; see link-build.log'
    actual = invoke('link', [executable])
    assert actual.returncode == 0 and actual.stdout == output, 'separate producer/client output changed'
    emitted = emitted_producer.read_text() + emitted_producer.with_suffix('.h').read_text()
    assert 'class_Nonzero::Witness()' in emitted and 'dafny_native_witness<uint8>' in emitted

    executable = directory / 'native-controls'
    built = invoke('native-controls-build', [compiler] + cpp_flags +
        ['-fsanitize=undefined', '-fno-sanitize-recover=undefined',
         inputs / 'git-issue-466-cpp-native-witnesses.cpp', '-lgmpxx', '-lgmp', '-o', executable])
    assert built.returncode == 0, 'native conversion controls failed to compile'
    actual = invoke('native-controls', [executable])
    assert actual.returncode == 0 and actual.stdout == '72 native conversion controls passed\n'

    negative = write('negative.dfy', 'include "producer.dfy"\n' + '''module Negative {
  import NativeA import NativeFinal
  method WrongResult() { var a := new NativeA.Nonzero[1]; assert a[0] < 1; }
  method LiveDefault() { var a := new NativeA.Nonzero[1]; assert a[0] >= 1; assert false; }
  method LiveRefinement() { var a := new NativeFinal.Nonzero[1]; assert a[0] >= 1; assert false; }
  method WrongGeneric() { var a := new NativeA.Generic<int>[1]; assert (a[0] as int) <= 0; }
  method LiveGeneric() { var a := new NativeA.Generic<bool>[1]; assert (a[0] as int) > 0; assert false; }
  method LiveGenericRefinement() { var a := new NativeFinal.Generic<int>[1]; assert (a[0] as int) > 0; assert false; }
  method LiveGenericStore() { var a := new NativeA.GenericStore<int>(); assert (a.value as int) > 0; assert false; }
}
''')
    for label, extra in [('plain', []), ('axioms', ['--additional-axioms'])]:
        errors = run('negative-' + label, 'verify', [negative], extra, 4)
        assert errors.count('Error: assertion might not hold') == 7 and '7 errors' in errors, errors
    constrained = write('constrained.dfy', 'include "producer.dfy"\nmodule Constrained { import NativeA\n'
        'method Main() { var a := new NativeA.Box<NativeA.Nonzero>[1]; print a[0].value == 17; } }\n')
    actual = run('constrained', 'run', [constrained], ['--output', directory / 'constrained'], target='cpp')
    assert actual.endswith('true'), 'constrained grounding default lost its witness'
    generic = write('generic-constrained.dfy', 'include "producer.dfy"\nmodule Generic { import NativeA\n'
        'method Main() { var a := new NativeA.Box<NativeA.Generic<int>>[1]; print a[0].value == 23; } }\n')
    actual = run('generic-constrained', 'run', [generic], ['--output', directory / 'generic-constrained'], target='cpp')
    assert actual.endswith('true'), 'generic native grounding default lost its witness'

    descriptor = write('descriptor-witness.dfy', 'include "producer.dfy"\nmodule Descriptor {\n'
        'newtype {:nativeType "byte"} N<T(0)> = x: int | 0 <= x < 256 witness 7\n'
        'method Main() { var a := new N<bool>[1]; print a[0] == 7; } }\n')
    actual = run('descriptor-witness', 'run', [descriptor], ['--output', directory / 'descriptor-witness'], target='cpp')
    assert actual.endswith('true'), 'auto-initializable native witness changed'

    for label, carrier, constraint, witness in [
        ('unsigned-overflow', 'byte', '0 <= x < 256', '256'),
        ('signed-underflow', 'long', '-9223372036854775808 <= x < 9223372036854775808', '-9223372036854775809'),
        ('generic-overflow', 'byte', '0 <= x < 256', '256'),
    ]:
        parameters, arguments = ('<T>', '<int>') if label == 'generic-overflow' else ('', '')
        invalid = write(label + '.dfy', 'include "producer.dfy"\nmodule Bad {\n'
            f'newtype {{:nativeType "{carrier}"}} Invalid{parameters} = x: int | {constraint} witness {witness}\n'
            'method Main() { var a := new Invalid' + arguments + '[1]; print "unreachable"; } }\n')
        errors = run(label + '-verify', 'verify', [invalid], expected=4)
        assert 'witness' in errors and '1 error' in errors
        errors = run(label + '-runtime', 'run', [invalid], ['--no-verify', '--output', directory / label],
                     expected=3, target='cpp')
        assert 'native newtype witness exceeds its integer carrier' in errors
        assert '\nunreachable' not in errors
    errors = run('option-off', 'resolve', [source], recursive=False, expected=2)
    assert 'cycle' in errors
    print('Native C++ witnesses: runtime, archive, linkage and rejection controls passed.')


if __name__ == '__main__':
    main()
