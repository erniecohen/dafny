#!/usr/bin/env python3
"""Qualify recursive C++ default factories against independent execution."""
from pathlib import Path
import json
import platform
import shutil
import subprocess
import sys


def main():
    dll, solver, fixture, directory = (Path(a).resolve() for a in sys.argv[1:])
    directory.mkdir(parents=True, exist_ok=True)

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

    text = fixture.read_text()
    source = write('source.dfy', text)
    # C# currently emits descriptor-dependent native witnesses as static fields
    # with unavailable descriptor variables. Inline only these pure constant
    # bodies in the independent oracle. Its non-null array default is also null,
    # so explicitly initialize that one empty array; other descriptors stay intact.
    oracle_text = text.replace('witness Forward.Seed<T>()', 'witness 7').replace(
        'witness Forward.SignedSeed<T,U>()', 'witness -9').replace(
        'c := new Cell<array<Positive>>();',
        'c := new Cell<array<Positive>>(); c.value := new Positive[0];')
    oracle_source = write('oracle.dfy', oracle_text)
    plain = ['--optimize-erasable-datatype-wrapper:false']
    output = '17 -11 true\n17 17 false 17\ntrue true true 17 5\n'
    flags = ['--main-method', 'FactoryChecks.Main']
    # Run C++ first so lowering mutants fail before the independent comparison.
    cpp = run('source-cpp', 'run', [source], flags + plain + ['--output', directory / 'cpp'], target='cpp')
    assert cpp.endswith(output), 'C++ did not preserve every concrete source default'
    oracle = run('source-cs', 'run', [oracle_source], flags + plain + ['--output', directory / 'cs'], target='cs')
    assert cpp == oracle, 'independent runtimes differ'
    for label, extra in [('erased', []), ('scheduled', plain + ['--additional-axioms', '--resolution-threads', '3'])]:
        actual = run(label, 'run', [source], flags + extra + ['--output', directory / label], target='cpp')
        assert actual == oracle, label + ': runtime changed'

    producer_text, client_text = text.split('// CLIENT\n', 1)
    producer, client = write('producer.dfy', producer_text), write('client.dfy', client_text)
    archive = directory / 'producer.doo'
    run('archive', 'build', [producer], plain + ['--output', archive], target='lib')
    oracle_producer = write('oracle-producer.dfy', oracle_text.split('// CLIENT\n', 1)[0])
    oracle_archive = directory / 'oracle-producer.doo'
    run('oracle-archive', 'build', [oracle_producer], plain + ['--output', oracle_archive], target='lib')
    for target in ['cs', 'cpp']:
        selected_archive = oracle_archive if target == 'cs' else archive
        actual = run('archive-' + target, 'run', [client], flags + plain +
            ['--input', selected_archive, '--output', directory / ('archive-' + target)], target=target)
        assert actual.endswith(output), target + ': archive default changed'

    emitted_producer, emitted_client = directory / 'producer.cpp', directory / 'client.cpp'
    run('translate-producer', 'translate', [producer], plain + ['--no-verify', '--output', emitted_producer])
    run('translate-client', 'translate', [client, emitted_producer.with_suffix('.h')], plain +
        ['--no-verify', '--library', archive, '--output', emitted_client])
    # Keep the existing one-translation-unit runtime linkage contract. Factories
    # and descriptor storage are generated here; neither runtime header changes.
    link = write('link.cpp', '\n'.join([
        '#include "producer.cpp"',
        'static const bool checked_factories = []() {',
        '  int calls = 0;',
        '  auto state = std::make_shared<int>(43);',
        '  std::weak_ptr<int> lifetime = state;',
        '  auto owner = std::make_shared<Factories::Maker<mpz_class>>([state, &calls]() { ++calls; return mpz_class(*state); });',
        '  state.reset();',
        '  if (calls != 0) std::abort();',
        '  auto escaped = owner->Make();',
        '  owner.reset();',
        '  if (lifetime.expired() || calls != 1 || escaped->value.dtor_value() != 43) std::abort();',
        '  escaped->Reset();',
        '  if (calls != 3 || escaped->value.dtor_value() != 43) std::abort();',
        '  escaped.reset();',
        '  if (!lifetime.expired()) std::abort();',
        '  auto arrays = Factories::__default::EmptyArrayCell();',
        '  if (!arrays->value.sptr || arrays->value.size() != 0) std::abort();',
        '  auto default_int = []() { return mpz_class(17); };',
        '  auto default_bool = []() { return false; };',
        '  if (Factories::class_Native<mpz_class>::get_Default(default_int) != 7 ||',
        '      RefinedFactories::class_Signed<mpz_class, bool>::get_Default(default_int, default_bool) != -9) std::abort();',
        '  return true;',
        '}();',
        '#include "client.cpp"', '']))
    cpp_flags = ['-std=c++17', '-fsanitize=address,undefined', '-fno-omit-frame-pointer', '-g', '-I', directory, '-I', dll.parent]
    if platform.system() == 'Darwin':
        prefix = invoke('gmp-prefix', ['brew', '--prefix', 'gmp'])
        assert prefix.returncode == 0
        cpp_flags += ['-isystem', Path(prefix.stdout.strip()) / 'include', '-L' + prefix.stdout.strip() + '/lib']
    compiler = shutil.which('g++')
    assert compiler, 'C++ qualification requires g++'
    executable = directory / 'linked'
    compiled = invoke('native-compile', [compiler] + cpp_flags + [link, '-lgmpxx', '-lgmp', '-o', executable])
    assert compiled.returncode == 0, 'native descriptor linkage failed'
    executed = invoke('native-run', [executable])
    assert executed.returncode == 0 and executed.stdout == output, 'sanitized factory lifetime/default control failed'

    negative = write('negative.dfy', 'include "producer.dfy"\n' + '''module NegativeControls {
  import Factories import Forward
  method WrongDefault() { var c := new Factories.Cell<Factories.Positive>(); assert c.value <= 0; }
  method LiveStorage() { var c := new Factories.Cell<Factories.Positive>(); assert c.value > 0; assert false; }
  method LiveForward() { var c := Forward.Fresh<Factories.Positive>(); assert c.value.value > 0; assert false; }
  method LiveTuple() { var c := new Factories.Cell<(Factories.Positive,bool)>(); assert c.value.0 > 0; assert false; }
  method LiveArray() { var c := Factories.EmptyArrayCell(); var a: array?<Factories.Positive> := c.value; assert a != null; assert false; }
  method LiveWitness() { var a := new Factories.Native<Factories.Positive>[1]; assert a[0] >= 1; assert false; }
}
''')
    for label, extra in [('plain', []), ('axioms', ['--additional-axioms'])]:
        errors = run('negative-' + label, 'verify', [negative], extra, 4)
        assert errors.count('Error: assertion might not hold') == 6 and '6 errors' in errors, errors
    for label, declaration, diagnostic in [
        ('trait', 'trait Storage<T(0)> { var value: T }', 'trait default factories require an inherited descriptor placement contract'),
        ('inherited', 'type Positive = x: int | x > 0 witness 17 trait Base<T> { var value: T } class Child<T(0)> extends Base<T> { constructor() {} } method Bad() { var c := new Child<Positive>(); }', 'trait default factories require an inherited descriptor placement contract'),
        ('subset', 'type Limited<T(0)> = x: int | x > 0 witness 7', 'generic subset witnesses require a default-factory companion interface'),
    ]:
        unsupported = write(label + '.dfy', 'include "producer.dfy"\nmodule Unsupported { ' + declaration + ' }\n')
        errors = run(label, 'translate', [unsupported], ['--no-verify'], 3)
        assert diagnostic in errors, label + ': checked boundary lost'
    errors = run('option-off', 'resolve', [source], [], 2, recursive=False)
    assert 'module' in errors and ('cycle' in errors or 'recursive' in errors)
    failed = write('runtime-false.dfy', 'include "producer.dfy"\nmodule RuntimeFalse { import Factories method Main() { var c := new Factories.Cell<Factories.Positive>(); expect c.value == 0, "factory runtime control"; } }\n')
    for target in ['cs', 'cpp']:
        selected_failed = failed
        if target == 'cs':
            selected_failed = write('oracle-runtime-false.dfy', failed.read_text().replace('"producer.dfy"', '"oracle-producer.dfy"'))
        errors = run('runtime-false-' + target, 'run', [selected_failed], ['--output', directory / ('false-' + target)], 3, target=target)
        assert 'factory runtime control' in errors

    print('recursive C++ default factories: independent runtimes, linkage and controls passed')


if __name__ == '__main__':
    main()
