#!/usr/bin/env python3
"""Qualify native Rust crates and complete recursive-group archive linkage."""
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tomllib
from zipfile import ZipFile


def main():
    dll, solver, fixture, directory = (Path(p).resolve() for p in sys.argv[1:])
    if directory.exists():
        shutil.rmtree(directory)
    directory.mkdir(parents=True, exist_ok=True)
    (directory / 'tmp').mkdir(exist_ok=True)
    os.environ.setdefault('TMPDIR', str(directory / 'tmp'))
    os.environ.update(MSBUILDDISABLENODEREUSE='1', UseSharedCompilation='false',
                      CARGO_BUILD_JOBS='2', CARGO_TARGET_DIR=str(directory / 'cargo-target'))
    for variable in ['DAFNY_CACHE_DIR', 'DAFNY_CACHE_PARTITION']:
        os.environ.pop(variable, None)
    flags = ['--type-system-refresh', '--member-invariants', '--recursive-modules',
             '--standard-libraries:false', '--general-traits=legacy', '--enforce-determinism',
             '--allow-external-contracts', '--cores', '2', '--solver-path', str(solver),
             '--resource-limit', '1000000', '--verification-time-limit', '30',
             '--show-snippets:false', '--use-basename-for-filename']
    commands = 0

    def write(name, text):
        path = directory / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    def invoke(args):
        nonlocal commands
        commands += 1
        child = subprocess.Popen(list(map(str, args)), cwd=directory, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 start_new_session=True)
        try:
            output, _ = child.communicate(timeout=180)
            return child.returncode, output
        finally:
            if child.poll() is None:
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

    def dafny(label, command, files, extra=(), expected=0):
        logs = directory / (label + '-logs')
        logs.mkdir(exist_ok=True)
        rc, text = invoke(['dotnet', dll, *command.split(), *files, *flags,
                           '--log-format', 'json;LogFileName=' + str(logs / 'proof.json'),
                           '--pipeline-profile', logs / 'profile.jsonl', *extra])
        write(label + '.log', text)
        assert rc == expected, (label, rc, expected, text)
        assert not re.search(r'out of resource|timed out|inconclusive|unhandled exception', text, re.I), label
        if expected or '--no-verify' in extra:
            return text, [], []
        records = json.loads((logs / 'proof.json').read_text())['verificationResults']
        costs = sorted((r['name'], v['vcNum'], v['outcome'], v['resourceCount'])
                       for r in records for v in r['vcResults'])
        assert costs and all(row[2] == 'Valid' for row in costs), (label, costs)
        events = [json.loads(line) for line in (logs / 'profile.jsonl').read_text().splitlines()]
        return text, costs, events

    inputs = fixture.parent / 'Inputs'
    text = fixture.read_text()
    producer_text, client_text = text.split('module Client {', 1)
    source = write('source.dfy', text)
    producer = write('producer.dfy', producer_text)
    client = write('client.dfy', 'module Client {' + client_text)
    reexport = write('reexport.rs', 'pub mod NativeOwners { pub use native_provider::NativeOwners::*; }\n')
    provider = write('provider/src/lib.rs', (inputs / 'issue466_rust_foreign_storage.rs').read_text() +
                     (inputs / 'issue466_rust_crate_upcasts.rs').read_text())
    runtime = directory / 'source-rust/runtime'
    write('provider/Cargo.toml', '[package]\nname="native_provider"\nversion="0.1.0"\nedition="2021"\n'
          '[dependencies]\ndafny_runtime={path="' + os.path.relpath(runtime, provider.parent.parent) + '"}\n')
    expected_output = '[42, 43] [41] 17 6 true\ntrue false\n6 5\nfalse\n'
    # Supply the native constructor in verified Dafny for the independent oracle.
    def oracle_source(source_text):
        source_text = re.sub(r'\{:extern(?: "[^"]*")*\}', '', source_text)
        source_text = source_text.replace('{:rust_trait_storage "external"}', '')
        return re.sub(r'(constructor\s+\(v: (?:T|bool)\) ensures value == v && saved == v && !enabled)',
                      r'\1 { value, saved, enabled := v, v, false; }', source_text)

    oracle_text = oracle_source(text)
    oracle = write('oracle.dfy', oracle_text)
    actual, _, _ = dafny('oracle-cs', 'run', [oracle], ['--target', 'cs', '--output', directory / 'oracle'])
    assert actual.endswith(expected_output), 'independent C# constructor/alias oracle was not reached'

    def cargo_manifest(name, entry):
        base = directory / name
        return write(name + '/Cargo.toml', '[package]\nname="' + name.replace('-', '_') +
                     '"\nversion="0.1.0"\nedition="2021"\n[dependencies]\n' +
                     'dafny_runtime={path="' + os.path.relpath(runtime, base) + '"}\n' +
                     'native_provider={path="' + os.path.relpath(provider.parent.parent, base) + '"}\n' +
                     '[[bin]]\nname="' + name.replace('-', '_') + '"\npath="' + entry + '"\n')

    def cargo(label, manifest, expected_code=None, output=expected_output, crates=()):
        rc, messages = invoke(['cargo', 'build', '--quiet', '--message-format=json', '--manifest-path', manifest])
        write(label + '-cargo.log', messages)
        diagnostics = []
        artifacts = set()
        for line in messages.splitlines():
            if line.startswith('{'):
                event = json.loads(line)
                if event.get('reason') == 'compiler-message':
                    diagnostics.append(event['message'])
                if event.get('reason') == 'compiler-artifact':
                    artifacts.add(event['target']['name'])
        codes = {d['code']['code'] for d in diagnostics if d.get('code')}
        if expected_code:
            assert rc != 0 and expected_code in codes, (label, rc, codes)
            return
        assert rc == 0, (label, codes)
        assert set(crates) <= artifacts, (label, crates, artifacts)
        binary = tomllib.loads(manifest.read_text())['bin'][0]['name']
        rc, actual = invoke([directory / 'cargo-target/debug' / binary])
        write(label + '-runtime.log', actual)
        assert rc == 0 and actual == output, (label, rc, actual, output)

    # Translation exposes external Cargo dependencies to the ordinary native toolchain.
    dafny('source-rs', 'translate rs', [source, reexport],
          ['--include-runtime', '--output', directory / 'source'])
    source_manifest = cargo_manifest('source-rust', 'src/source.rs')
    cargo('source-rs', source_manifest)
    emitted = (directory / 'source-rust/src/source.rs').read_text()
    assert 'pub struct NativeStore' not in emitted, 'native type was wrapped or relocated'
    assert 'UpcastObject<dafny_runtime::DynAny> for NativeStore' not in emitted
    assert '__dafny_trait_get_value' in emitted and '__dafny_trait_set_value' in emitted

    cross_text = (inputs.parent / 'git-issue-466-rust-foreign-storage.dfy').read_text().replace(
        '{:rust_trait_storage}', '{:rust_trait_storage "external"}')
    cross_source = write('cross-source.dfy', cross_text)
    cross_oracle = write('cross-oracle.dfy', oracle_source(cross_text))
    actual, _, _ = dafny('cross-oracle-cs', 'run', [cross_oracle],
                        ['--target', 'cs', '--output', directory / 'cross-oracle'])
    assert actual.endswith(expected_output), 'independent diamond/ancestor reference disagrees'
    dafny('cross-source-rs', 'translate rs', [cross_source, reexport], ['--output', directory / 'cross-source'])
    cargo('cross-source-rs', cargo_manifest('cross-source-rust', 'src/cross_source.rs'))

    archive = directory / 'producer.doo'
    dafny('complete-archive', 'build', [producer], ['--target', 'lib', '--output', archive])
    with ZipFile(archive) as z:
        manifest = tomllib.loads(z.read('manifest.toml').decode())
        groups = manifest['recursive_modules']['groups']
        assert groups == [{'abstract': False, 'members': ['A', 'B']}], groups
        assert 'rust_trait_storage "external"' in z.read('program').decode()
        assert 'modular_termination' not in manifest, 'unchecked native contracts must not acquire a certificate'
    dafny('archive-rs', 'translate rs', [client, archive, reexport],
          ['--output', directory / 'archive'])
    cargo('archive-rs', cargo_manifest('archive-rust', 'src/archive.rs'))

    # Independently archive the C# reference, with actual checked constructor bodies.
    oracle_producer = write('oracle-producer.dfy', oracle_text.split('module Client {')[0])
    oracle_client = write('oracle-client.dfy', 'module Client {' + oracle_text.split('module Client {')[1])
    oracle_archive = directory / 'oracle.doo'
    dafny('oracle-archive', 'build', [oracle_producer], ['--target', 'lib', '--output', oracle_archive])
    actual, _, _ = dafny('oracle-archive-cs', 'run', [oracle_client],
                        ['--target', 'cs', '--input', oracle_archive, '--output', directory / 'oracle-archive'])
    assert actual.endswith(expected_output), 'independent C# archive disagrees'

    link = directory / 'link'
    dafny('link-producer', 'translate rs', [archive, reexport],
          ['--no-verify', '--rust-module-name', 'producer', '--output', link / 'producer'])
    record = link / 'producer-rust/src/producer-rs.dtr'
    dafny('link-client', 'translate rs', [client],
          ['--rust-module-name', 'consumer', '--library', archive, '--translation-record', record,
           '--output', link / 'consumer'])
    consumer = (link / 'consumer-rust/src/consumer.rs').read_text()
    assert '_dafny_recursive_group_' not in consumer, 'client re-emitted the native group'
    write('link/producer-lib.rs', '''#[path = "producer-rust/src/producer.rs"]
pub mod producer;
#[path = "producer-rust/src/reexport.rs"]
pub mod reexport;
pub use producer::*;
''')
    write('link/producer-package/Cargo.toml', '''[package]
name="native_group"
version="0.1.0"
edition="2021"
[lib]
path="../producer-lib.rs"
[dependencies]
dafny_runtime={path="../../source-rust/runtime"}
native_provider={path="../../provider"}
''')
    write('link/link.rs', '''pub use native_group::producer;
#[path = "consumer-rust/src/consumer.rs"]
mod consumer_generated;
pub mod consumer {
    pub use crate::producer::*;
    pub use crate::consumer_generated::Client;
}
fn main() { consumer::Client::_default::Main(&dafny_runtime::Sequence::from_array_owned(vec![])); }
''')
    link_manifest = cargo_manifest('link', 'link.rs')
    link_manifest.write_text(link_manifest.read_text().replace('[dependencies]',
        '[dependencies]\nnative_group={path="producer-package"}'))
    cargo('separate-link', link_manifest, crates=['native_group', 'native_provider'])

    for label, files in [('source', [source]), ('archive', [client, archive])]:
        for axioms in [False, True]:
            baseline = None
            case = label + '-' + str(axioms)
            cache = directory / (case + '-cache')
            if cache.exists():
                shutil.rmtree(cache)
            for phase in ['fresh', 'cold', 'warm', 'audit']:
                extra = ['--additional-axioms=' + str(axioms).lower()]
                extra += ['--resolution-cache:false'] if phase == 'fresh' else [
                    '--cache-dir', cache, '--persistent-translation', '--translation-global-inputs']
                if phase == 'audit':
                    extra += ['--resolution-cache-check', '--persistent-translation-audit']
                _, costs, events = dafny(case + '-' + phase, 'verify', files, extra)
                if baseline is None:
                    baseline = costs
                assert costs == baseline, (case, phase, costs, baseline)
                if phase == 'warm':
                    assert any(e.get('ev') == 'result-cache' and e['solverStarts'] == 0 for e in events), case
                    modules = [e for e in events if e.get('ev') == 'persistent-module']
                    assert modules and all(e['hit'] == 'translation-key' for e in modules), case
                if phase == 'audit':
                    assert any(e.get('ev') == 'persistent-translation' and e['auditChecks'] > 0 and
                               e['auditMismatches'] == 0 for e in events), case

    # A reexport alone does not transfer the foreign runtime trait impl's ownership.
    implicit = write('implicit.dfy', text.replace('{:rust_trait_storage "external"}', '{:rust_trait_storage}'))
    dafny('implicit-rs', 'translate rs', [implicit, reexport], ['--no-verify', '--output', directory / 'implicit'])
    cargo('implicit-owner', cargo_manifest('implicit-rust', 'src/implicit.rs'), 'E0117')
    original_provider = provider.read_text()
    provider.write_text((inputs / 'issue466_rust_foreign_storage.rs').read_text())
    cargo('missing-runtime-upcast', source_manifest, 'E0277')
    provider.write_text(original_provider)
    provider.write_text(original_provider.replace('dafny_runtime::modify_field!(self.value, value.clone());', 'let _ = value;'))
    # Compare the actual runtime, rather than treating successful native compilation as sufficient.
    cargo('wrong-native-write', source_manifest,
          output=expected_output.replace('[42, 43]', '[41]', 1).replace('6 5', '5 5'))
    provider.write_text(original_provider)
    cargo('restored-native-write', source_manifest)

    for label, changed, diagnostic in [
        ('duplicate-external-bare', text.replace('{:rust_trait_storage "external"}', '{:rust_trait_storage "external"} {:rust_trait_storage}'), 'may appear only once per declaration'),
        ('duplicate-bare-external', text.replace('{:rust_trait_storage "external"}', '{:rust_trait_storage} {:rust_trait_storage "external"}'), 'may appear only once per declaration'),
        ('duplicate-bogus-bare', text.replace('{:rust_trait_storage "external"}', '{:rust_trait_storage "bogus"} {:rust_trait_storage}'), 'may appear only once per declaration'),
        ('duplicate-bare-bogus', text.replace('{:rust_trait_storage "external"}', '{:rust_trait_storage} {:rust_trait_storage "bogus"}'), 'may appear only once per declaration'),
        ('invalid-argument', text.replace('"external"}', '"unknown"}'), 'accepts no arguments or the string "external"'),
        ('invalid-argument-type', text.replace('"external"}', 'true}'), 'accepts no arguments or the string "external"'),
        ('invalid-argument-count', text.replace('"external"}', '"external", "external"}'), 'accepts no arguments or the string "external"'),
        ('generated-body', text.replace('constructor {:extern} (v: T)', 'function Extra(): int { 42 }\n    constructor {:extern} (v: T)'), 'cannot have generated inherent members'),
        ('generated-method', text.replace('constructor {:extern} (v: T)', 'static method Extra() { }\n    constructor {:extern} (v: T)'), 'cannot have generated inherent members'),
        ('generated-constant', text.replace('constructor {:extern} (v: T)', 'const Extra: int := 42\n    constructor {:extern} (v: T)'), 'cannot have generated inherent members'),
        ('non-class-contract', 'module A { import B datatype {:rust_trait_storage "external"} D = D }\nmodule B { import A }\n', 'requires an extern class with only bodiless extern constructors'),
        ('unannotated', text.replace('{:rust_trait_storage "external"}', ''), 'foreign-owned storage or non-class implementations are not supported'),
        ('foreign-trait', text.replace('trait Root<T>', 'trait {:extern} Root<T>'), 'foreign-owned storage or non-class implementations are not supported'),
        ('foreign-field', text.replace('var value: T', 'var {:extern} value: T'), 'foreign-owned storage or non-class implementations are not supported'),
    ]:
        invalid = write(label + '.dfy', changed)
        errors, _, _ = dafny(label, 'translate rs', [invalid], ['--no-verify', '--output', directory / label], 3)
        assert diagnostic in errors, (label, errors)

    # Cross-module inheritance would require a certificate for the unchecked constructor.
    cross = write('cross-module.dfy', (inputs.parent / 'git-issue-466-rust-foreign-storage.dfy').read_text().split('module Client {')[0])
    cross_archive = directory / 'cross-module.doo'
    errors, _, _ = dafny('uncertified-native-archive', 'build', [cross], ['--target', 'lib', '--output', cross_archive], 3)
    assert 'cannot build a library under --modular-termination' in errors and not cross_archive.exists()

    plain = write('plain.dfy', 'module Plain { class {:rust_trait_storage "external"} C { var value: int constructor() { value := 42; } function Read(): int reads this { value } } }\n')
    dafny('plain-annotated', 'translate rs', [plain], ['--recursive-modules:false', '--no-verify', '--output', directory / 'plain'])
    annotated = (directory / 'plain-rust/src/plain.rs').read_bytes()
    assert b'pub struct C' in annotated, 'ordinary exclusion control emitted no class'
    # Preserve source columns in generated location comments for an exact byte comparison.
    annotation = '{:rust_trait_storage "external"}'
    plain.write_text(plain.read_text().replace(annotation, ' ' * len(annotation)))
    dafny('plain-unannotated', 'translate rs', [plain], ['--recursive-modules:false', '--no-verify', '--output', directory / 'plain'])
    assert annotated == (directory / 'plain-rust/src/plain.rs').read_bytes(), 'option-off Rust output changed'
    errors, _, _ = dafny('option-off', 'verify', [source], ['--recursive-modules:false'], 2)
    assert 'cycle' in errors
    negative_client = '''module Negative {
  import B
  method Wrong() { var x := new B.Flags(false); var r: B.Root<bool> := x; r.Write(true); assert !x.value; }
  method Live() { var x := new B.Store<int>(1); var r: B.Root<int> := x; r.Write(2); assert x.value == 2; assert false; }
}
'''
    for label, files in [('source', [write('negative.dfy', producer_text + negative_client)]),
                         ('archive', [write('negative-client.dfy', negative_client), archive])]:
        for axioms in [False, True]:
            errors, _, _ = dafny('negative-' + label + '-' + str(axioms), 'verify', files,
                                ['--additional-axioms=' + str(axioms).lower()], 4)
            assert errors.count('assertion might not hold') == 2, errors
    write('controls.json', json.dumps({'commands': commands}) + '\n')
    print('Rust external-crate storage and complete-group archive/linking match independent C#')
    print('Source/archive cache audits, native ownership and runtime failure controls pass')
    print('Unsupported owners, option-off output and reachable-false controls pass')


if __name__ == '__main__':
    main()
