#!/usr/bin/env python3
"""Qualify generated Rust trait storage across recursive groups and libraries."""
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys


def main():
    dll, solver, fixture, directory = (Path(a).resolve() for a in sys.argv[1:])
    directory.mkdir(parents=True, exist_ok=True)
    (directory / 'tmp').mkdir(exist_ok=True)
    os.environ.setdefault('TMPDIR', str(directory / 'tmp'))
    os.environ['MSBUILDDISABLENODEREUSE'] = '1'
    os.environ['UseSharedCompilation'] = 'false'
    flags = ['--type-system-refresh', '--member-invariants', '--recursive-modules',
             '--standard-libraries:false', '--general-traits=legacy', '--enforce-determinism',
             '--allow-external-contracts', '--cores', '2', '--solver-path', str(solver), '--resource-limit', '1000000',
             '--verification-time-limit', '30', '--show-snippets:false', '--use-basename-for-filename']
    os.environ['CARGO_BUILD_JOBS'] = '3'
    for variable in ['DAFNY_CACHE_DIR', 'DAFNY_CACHE_PARTITION']:
        os.environ.pop(variable, None)

    def write(name, text):
        path = directory / name
        path.write_text(text)
        return path

    def invoke(args):
        child = subprocess.Popen(args, cwd=directory, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 start_new_session=True)
        try:
            text, _ = child.communicate(timeout=180)
            return child.returncode, text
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

    def run(label, command, sources, extra=(), expected=0):
        result_dir = directory / (label + '-logs')
        result_dir.mkdir(exist_ok=True)
        invocation_flags = list(flags)
        if 'lib' not in extra and '--input' not in extra and '--library' not in extra and not any(str(p).endswith('.doo') for p in sources):
            invocation_flags += ['--boogie', '/normalizeDeclarationOrder:0', '--boogie', '/restartProver']
        rc, text = invoke(['dotnet', str(dll), *command.split(), *map(str, sources),
            *invocation_flags, '--log-format', 'json;LogFileName=' + str(result_dir / 'proof.json'),
            '--pipeline-profile', str(result_dir / 'profile.jsonl'), *map(str, extra)])
        write(label + '.log', text)
        assert rc == expected, f'{label}: exit {rc}; see {label}.log'
        assert not re.search(r'out of resource|timed out|inconclusive|unhandled exception', text, re.I), label
        if expected or '--no-verify' in extra:
            return text, [], []
        records = json.loads((result_dir / 'proof.json').read_text())['verificationResults']
        costs = sorted((r['name'], v['vcNum'], v['outcome'], v['resourceCount'])
                       for r in records for v in r['vcResults'])
        assert costs and all(row[2] == 'Valid' for row in costs), (label, costs)
        events = [json.loads(line) for line in (result_dir / 'profile.jsonl').read_text().splitlines()]
        return text, costs, events

    source = write('source.dfy', fixture.read_text())
    native = fixture.parent / 'Inputs/issue466_rust_foreign_storage.rs'
    expected_output = '[42, 43] [41] 17 6 true\ntrue false\n6 5\nfalse\n'
    # The independent C# program supplies the native constructor contract in Dafny.
    # No extern assumption or generated Rust accessor is shared with this oracle.
    oracle_text = re.sub(r'\{:extern(?: "[^"]*")*\}', '', fixture.read_text())
    oracle_text = oracle_text.replace('{:rust_trait_storage}', '')
    oracle_text = re.sub(r'(constructor\s+\(v: (?:T|bool)\) ensures value == v && saved == v && !enabled)',
                         r'\1 { value, saved, enabled := v, v, false; }', oracle_text)
    oracle = write('oracle.dfy', oracle_text)
    output, _, _ = run('oracle-cs', 'run', [oracle],
                       ['--target', 'cs', '--output', directory / 'oracle-cs'])
    assert output.endswith(expected_output), 'independent constructor/field oracle was not reached'
    output, _, _ = run('source-rs', 'run', [source],
                       ['--target', 'rs', '--input', native, '--output', directory / 'source-rs'])
    assert output.endswith(expected_output), 'native field hooks changed values or object aliasing'
    emitted = (directory / 'source-rs-rust/src/source_rs.rs').read_text()
    assert '_dafny_trait_get_value' in emitted and '_dafny_trait_set_value' in emitted
    assert '_dafny_trait_get_saved' in emitted
    assert 'pub struct NativeStore' not in emitted, 'foreign layout must stay native'
    qualified = write('qualified.dfy', fixture.read_text().replace(
        '{:extern "NativeStore"}', '{:extern "NativeOwners", "NativeStore"}'))
    output, _, _ = run('qualified-rs', 'run', [qualified], ['--target', 'rs', '--input', native,
        '--output', directory / 'qualified-rs'])
    assert output.endswith(expected_output), 'qualified native owner changed storage access'
    refined = write('refined.dfy', fixture.read_text().replace('module Client {',
        'module Refined refines B { }\nmodule Client {\n  import Refined').replace(
        'new B.Flags(false)', 'new Refined.Flags(false)'))
    refined_native = write('refined_native.rs', native.read_text() + native.read_text().replace(
        '#![allow(non_snake_case)]', '').replace('pub mod NativeOwners', 'pub mod Refined'))
    output, _, _ = run('refined-rs', 'run', [refined], ['--target', 'rs', '--input', refined_native,
        '--output', directory / 'refined-rs'])
    assert output.endswith(expected_output), 'refinement did not use its own native storage owner'
    # Archive only the acyclic generated ancestor. The foreign constructor's
    # unchecked contract does not acquire a modular-termination certificate.
    text = fixture.read_text()
    ancestor_text, group_text = text.split('module A {', 1)
    ancestor = write('ancestor.dfy', ancestor_text)
    consumer = write('consumer.dfy', 'module A {' + group_text)
    archive = directory / 'ancestor.doo'
    run('ancestor-lib', 'build', [ancestor], ['--target', 'lib', '--output', archive])
    output, _, _ = run('archive-rs', 'run', [consumer],
                       ['--target', 'rs', '--input', archive, '--input', native,
                        '--output', directory / 'archive-rs'])
    assert output.endswith(expected_output), 'archive ancestor changed storage dispatch'
    for label, files in [('source', [source]), ('archive', [consumer, archive])]:
        for axioms in [False, True]:
            baseline = None
            case = label + ('-axioms' if axioms else '-plain')
            cache = directory / (case + '-cache')
            if cache.exists(): shutil.rmtree(cache)
            for phase in ['fresh', 'cold', 'warm', 'audit']:
                cache_flags = ['--resolution-cache:false'] if phase == 'fresh' else [
                    '--cache-dir', cache, '--persistent-translation', '--translation-global-inputs']
                if phase == 'audit':
                    cache_flags += ['--resolution-cache-check', '--persistent-translation-audit']
                _, costs, events = run(case + '-' + phase, 'verify', files,
                    ['--additional-axioms=' + str(axioms).lower()] + cache_flags)
                if baseline is None: baseline = costs
                assert costs == baseline, (label, phase, costs, baseline)
                if phase == 'cold':
                    assert any(e.get('ev') == 'result-cache' and e['solverStarts'] > 0 for e in events)
                if phase == 'warm':
                    assert any(e.get('ev') == 'result-cache' and e['solverStarts'] == 0 for e in events)
                    modules = [e for e in events if e.get('ev') == 'persistent-module']
                    assert modules and all(e['hit'] == 'translation-key' for e in modules)
                if phase == 'audit':
                    assert any(e.get('ev') == 'persistent-translation' and e['auditChecks'] > 0 and
                               e['auditMismatches'] == 0 for e in events)
    for label, changed in [
        ('missing-getter', native.read_text().replace('_dafny_trait_get_value', '_missing_get_value')),
        ('missing-setter', native.read_text().replace('_dafny_trait_set_value', '_missing_set_value')),
        ('missing-constant', native.read_text().replace('_dafny_trait_get_saved', '_missing_get_saved')),
    ]:
        broken = write('native_' + label.replace('-', '_') + '.rs', changed)
        errors, _, _ = run(label, 'run', [source], ['--target', 'rs', '--no-verify', '--input', broken,
                          '--output', directory / label], 3)
        # Rust's compile status writer is not published by every legacy run
        # path; inspect the native compiler's structured error code directly.
        rc, errors = invoke(['cargo', 'build', '--quiet', '--manifest-path',
                             str(directory / (label + '-rust/Cargo.toml'))])
        write(label + '-compiler.log', errors)
        assert rc != 0 and 'E0599' in errors and '__dafny_trait_' in errors, label
    duplicate = write('native_duplicate_impl.rs', native.read_text().replace('    pub struct NativeFlags {', """    impl<T: dafny_runtime::DafnyType> crate::Ancestor::Root<T> for NativeStore<T> {
        fn __get_value(&self) -> T { self.__dafny_trait_get_value() }
        fn __set_value(&self, v: &T) { self.__dafny_trait_set_value(v); }
        fn __get_enabled(&self) -> bool { self.__dafny_trait_get_enabled() }
        fn __set_enabled(&self, v: bool) { self.__dafny_trait_set_enabled(v); }
        fn saved(&self) -> T { self.__dafny_trait_get_saved() }
    }
    pub struct NativeFlags {"""))
    run('duplicate-impl', 'run', [source], ['--target', 'rs', '--no-verify', '--input', duplicate,
        '--output', directory / 'duplicate-impl'], 3)
    rc, errors = invoke(['cargo', 'build', '--quiet', '--manifest-path',
                         str(directory / 'duplicate-impl-rust/Cargo.toml')])
    write('duplicate-impl-compiler.log', errors)
    assert rc != 0 and 'E0119' in errors, 'duplicate native/generated trait implementations must fail coherence'
    # An omitted native write is a runtime failure, not a successful compile gate.
    broken = write('wrong_setter.rs', native.read_text().replace(
        'dafny_runtime::modify_field!(self.value, value.clone());', 'let _ = value;'))
    output, _, _ = run('wrong-native', 'run', [source], ['--target', 'rs', '--no-verify',
        '--input', broken, '--output', directory / 'wrong-native'])
    assert not output.endswith(expected_output), 'incorrect native implementation escaped the runtime oracle'
    for label, changed in [
        ('missing-contract', text.replace('{:rust_trait_storage}', '')),
        ('foreign-trait', text.replace('trait Root<T>', 'trait {:extern} Root<T>')),
        ('foreign-field', text.replace('var value: T', 'var {:extern} value: T')),
    ]:
        unsupported = write(label + '.dfy', changed)
        errors, _, _ = run(label, 'translate rs', [unsupported],
                           ['--no-verify', '--output', directory / label], 3)
        assert 'foreign-owned storage or non-class implementations are not supported' in errors, label
    # The new attribute is inert without recursive modules, even on native types.
    plain = write('plain.dfy', 'module Plain { class {:extern "NativePlain"} {:rust_trait_storage} C { constructor {:extern} () } }\n')
    run('plain-annotated', 'translate rs', [plain], ['--recursive-modules:false', '--no-verify',
        '--output', directory / 'plain-annotated'])
    annotated = (directory / 'plain-annotated-rust/src/plain_annotated.rs').read_text()
    plain.write_text(plain.read_text().replace('{:rust_trait_storage}', ''))
    run('plain-unannotated', 'translate rs', [plain], ['--recursive-modules:false', '--no-verify',
        '--output', directory / 'plain-unannotated'])
    unannotated = (directory / 'plain-unannotated-rust/src/plain_unannotated.rs').read_text()
    assert annotated == unannotated, 'annotation changed option-off Rust output'
    for label, changed in [
        ('generated-owner', text.replace('{:extern "NativeFlags"}', '')),
        ('generated-constructor', text.replace('constructor {:extern} (v: T) ensures value == v && saved == v && !enabled',
            'constructor (v: T) ensures value == v && saved == v && !enabled { value, saved, enabled := v, v, false; }')),
    ]:
        invalid = write(label + '.dfy', changed)
        errors, _, _ = run(label, 'translate rs', [invalid], ['--no-verify', '--output', directory / label], 3)
        assert 'native trait-storage contract requires an extern class with only bodiless extern constructors' in errors
    errors, _, _ = run('option-off', 'verify', [source], ['--recursive-modules:false'], 2)
    assert 'cycle' in errors
    negative = write('negative.dfy', text.split('module Client {', 1)[0] + """module Negative {
  import B import Ancestor
  method Wrong() {
    var native := new B.Store<int>(1);
    var root: Ancestor.Root<int> := native;
    root.Write(2);
    assert native.value == 3;
  }
  method Live() {
    var native := new B.Flags(false);
    var root: Ancestor.Root<bool> := native;
    root.value := true;
    assert root.value;
    assert false;
  }
}
""")
    for axioms in [False, True]:
        errors, _, _ = run('negative-' + str(axioms), 'verify', [negative],
                           ['--additional-axioms=' + str(axioms).lower()], 4)
        assert errors.count('assertion might not hold') == 2, errors
    print('Rust foreign storage matches independent C# and archive execution')
    print('Fresh/cold/warm/audit verdicts and resources agree; warm hits are checked')
    print('Native contract, missing hooks, wrong results and reachable-false controls pass')


if __name__ == '__main__':
    main()
