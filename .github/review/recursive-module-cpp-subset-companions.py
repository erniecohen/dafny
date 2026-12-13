#!/usr/bin/env python3
"""Qualify generic subset companions against independent C# execution."""
from pathlib import Path
import json
import os
import platform
import re
import shutil
import signal
import subprocess
import sys


def main():
    dll, solver, fixture, directory = (Path(a).resolve() for a in sys.argv[1:])
    directory.mkdir(parents=True, exist_ok=True)
    (directory / 'tmp').mkdir(exist_ok=True)
    os.environ['TMPDIR'] = str(directory / 'tmp')
    os.environ['MSBUILDDISABLENODEREUSE'] = '1'
    os.environ['UseSharedCompilation'] = 'false'

    def write(name, text):
        path = directory / name
        path.write_text(text)
        return path

    def invoke(label, args):
        child = subprocess.Popen(list(map(str, args)), cwd=directory, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            output, _ = child.communicate(timeout=180)
        finally:
            # A timeout must not leave compiler/solver descendants behind.
            try:
                os.killpg(child.pid, signal.SIGTERM)
            except (ProcessLookupError, PermissionError):
                pass
            try:
                child.wait(timeout=3)
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(child.pid, signal.SIGKILL)
                except (ProcessLookupError, PermissionError):
                    pass
                child.wait()
        (directory / (label + '.log')).write_text(output)
        return child.returncode, output

    def run(label, command, files, extra=(), expected=0, target=None, cache=None, audit=False):
        args = ['dotnet', dll, command]
        if command == 'translate':
            args.append('cpp')
        args += list(files) + ['--type-system-refresh', '--member-invariants', '--recursive-modules',
            '--relax-definite-assignment', '--standard-libraries:false', '--unicode-char:false',
            '--allow-deprecation',
            '--show-snippets:false', '--use-basename-for-filename', '--cores', '2', '--solver-path', solver,
            '--resource-limit', '16000000', '--verification-time-limit', '30', '--boogie', '/restartProver']
        if target:
            args += ['--target', target]
            if '--output' not in extra:
                args += ['--output', directory / label]
        if command == 'verify':
            args += ['--log-format', 'json;LogFileName=' + str(directory / (label + '.json')),
                     '--pipeline-profile', directory / (label + '.jsonl')]
            args += ['--resolution-cache:false'] if cache is None else [
                '--cache-dir', cache, '--persistent-translation', '--translation-global-inputs']
            if audit:
                args += ['--resolution-cache-check', '--persistent-translation-audit']
        rc, output = invoke(label, args + list(extra))
        assert rc == expected, f'{label}: exit {rc}; see {label}.log'
        assert not re.search(r'out of resource|timed out|inconclusive|Unhandled exception', output, re.I), label
        return output

    text = fixture.read_text()
    source = write('source.dfy', text)
    output = '7 0 0 0 7 7 7\n'
    cpp = run('cpp', 'run', [source], target='cpp')
    assert cpp.endswith(output), 'C++ did not reach every subset default control'
    # The existing C# static-witness lowering cannot capture type descriptors.
    # Inline only the definitionally equal Seed/Empty bodies in the oracle;
    # retain all parameters, constraints, carriers, clients and runtime checks.
    oracle_text = text.replace('witness Later.Seed<T>()', 'witness 7').replace(
        'witness Later.Empty<T>()', 'witness []').replace('witness Later.Empty<B>()', 'witness []')
    oracle = write('oracle.dfy', oracle_text)
    cs = run('cs', 'run', [oracle], target='cs')
    assert cpp == cs, 'independent source runtimes differ'
    assert run('unerased', 'run', [source], ['--optimize-erasable-datatype-wrapper:false'], target='cpp') == cs
    assert run('axioms', 'run', [source], ['--additional-axioms'], target='cpp') == cs

    producer, client = text.split('// CLIENT\n', 1)
    original = write('producer.dfy', producer)
    reference = write('oracle-producer.dfy', oracle_text.split('// CLIENT\n', 1)[0])
    consumer = write('client.dfy', client)
    for target, selected in [('cpp', original), ('cs', reference)]:
        archive = directory / (target + '.doo')
        run('archive-' + target, 'build', [selected], ['--output', archive], target='lib')
        result = run('library-' + target, 'run', [consumer], ['--input', archive], target=target)
        assert result.endswith(output), target + ': archive runtime differs'

    for case, files in [('source', [source]), ('library', [consumer, directory / 'cpp.doo'])]:
        cache = directory / (case + '-cache')
        if cache.exists():
            shutil.rmtree(cache)
        baseline = None
        for phase in ['fresh', 'cold', 'warm', 'audit']:
            label = case + '-' + phase
            run(label, 'verify', files, cache=None if phase == 'fresh' else cache,
                audit=phase == 'audit')
            reports = json.loads((directory / (label + '.json')).read_text())['verificationResults']
            costs = sorted((r['name'], v['vcNum'], v['outcome'], v['resourceCount'])
                           for r in reports for v in r['vcResults'])
            assert costs and all(c[2] == 'Valid' for c in costs), label
            if baseline is None:
                baseline = costs
            assert costs == baseline, label + ': per-VC verdict or resources changed'
            events = [json.loads(line) for line in (directory / (label + '.jsonl')).read_text().splitlines()]
            if phase == 'warm':
                counters = [e for e in events if e.get('ev') == 'result-cache']
                modules = [e for e in events if e.get('ev') == 'persistent-module']
                assert len(counters) == 1 and counters[0]['solverStarts'] == 0, label
                assert modules and all(e['hit'] == 'translation-key' for e in modules), label

    # Direct native companion calls exercise get_Default as well as Witness.
    run('translate', 'translate', [original], ['--no-verify', '--output', directory / 'producer.cpp'])
    native = write('native.cpp', '''#include "producer.cpp"
// Specialize only the native probe's callees to observe the actual factories.
// The independently compared Dafny executions above use the original bodies.
template<> mpz_class Later::__default::Seed<mpz_class>(std::function<mpz_class()> factory) {
  return factory();
}
template<> DafnySequence<bool> Later::__default::Empty<bool>(std::function<bool()> factory) {
  if (!factory()) std::abort();
  return DafnySequence<bool>();
}
int main() {
  auto integer = []() { return mpz_class(17); };
  auto boolean = []() { return true; };
  if (Subsets::class_Limited<bool>::get_Default(boolean) != 7 ||
      Subsets::class_Limited<mpz_class>::get_Default(integer) != 17 ||
      Subsets::class_Nested<mpz_class>::get_Default(integer) != 17 ||
      Refined::class_Limited<mpz_class>::get_Default(integer) != 17 ||
      Subsets::class_Empty<mpz_class>::get_Default(integer).size() != 0 ||
      Subsets::class_Reordered<mpz_class, bool>::get_Default(integer, boolean).size() != 0 ||
      Subsets::class_Plain<bool>::get_Default().size() != 0) return 1;
  return 0;
}
''')
    flags = ['-std=c++17', '-I', directory, '-I', dll.parent, '-fsanitize=undefined', '-fno-sanitize-recover=undefined']
    if platform.system() == 'Darwin':
        rc, prefix = invoke('gmp-prefix', ['brew', '--prefix', 'gmp'])
        assert rc == 0
        flags += ['-isystem', Path(prefix.strip()) / 'include', '-L' + prefix.strip() + '/lib']
    compiler = shutil.which('g++')
    assert compiler, 'C++ qualification requires g++'
    executable = directory / 'native'
    assert invoke('native-build', [compiler] + flags + [native, '-lgmpxx', '-lgmp', '-o', executable])[0] == 0
    assert invoke('native', [executable])[0] == 0

    negative = write('negative.dfy', 'include "producer.dfy"\n' + '''module Negative {
  import Subsets import Refined
  method Wrong() { var c := new Subsets.Cell<Subsets.Limited<bool>>(); assert c.value <= 0; }
  method Live() { var c := new Subsets.Cell<Subsets.Empty<bool>>(); assert |c.value| == 0; assert false; }
  method RefinedLive() { var c := new Subsets.Cell<Refined.Limited<bool>>(); assert c.value > 0; assert false; }
}
''')
    for label, flags in [('plain', []), ('axioms', ['--additional-axioms'])]:
        errors = run('negative-' + label, 'verify', [negative], flags, expected=4)
        assert errors.count('Error: assertion might not hold') == 3 and '3 errors' in errors
    for label, declaration in [
        ('trait', 'trait Storage<T(0)> { var value: T }'),
        ('inherited', 'trait Base {} class Child<T(0)> extends Base { var value: T constructor() {} } '
         'type Positive = x: int | x > 0 witness 17 method Bad() { var c := new Child<Positive>(); }'),
        # Erasing an excluded subset declaration must not bypass its carrier's
        # storage check at a compiled use site.
        ('subset-carrier', 'trait Base {} class Child<T(0)> extends Base { var value: T constructor() {} } '
         'type {:compile false} Wrapped<T(0)> = c: Child?<T> | true witness null '
         'type Positive = x: int | x > 0 witness 17 method Bad(c: Wrapped<Positive>) {}'),
    ]:
        rejected = write(label + '.dfy', 'module Rejected { ' + declaration + ' }')
        errors = run(label, 'translate', [rejected], ['--no-verify', '--general-traits=legacy'], expected=3)
        assert 'trait default factories require an inherited descriptor placement contract' in errors
    for target, selected in [('cpp', text), ('cs', oracle_text)]:
        halted = write('halted-' + target + '.dfy', selected.replace('expect first.value == 7 &&',
                       'expect first.value != 7 &&'))
        errors = run('halted-' + target, 'run', [halted], expected=3, target=target)
        assert 'expectation violation' in errors
    print('recursive C++ subset companions: runtimes, cache identity and controls passed')


if __name__ == '__main__':
    main()
