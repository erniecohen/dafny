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
             '--cores', '2', '--solver-path', str(solver), '--resource-limit', '1000000',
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
    producer_text, client_text = fixture.read_text().split('module Client {', 1)
    producer = write('producer.dfy', producer_text)
    client = write('client.dfy', 'module Client {' + client_text)
    archive = directory / 'producer.doo'
    run('archive', 'build', [producer], ['--target', 'lib', '--output', archive])
    expected_output = '[42, 43] [44] [41] 7 17 9\ntrue false 6\n6 5\nfalse\n'
    for label, files, extras in [('source', [source], ['--verify-included-files']),
                                   ('archive', [client], ['--input', archive])]:
        runtime_costs = None
        for target in ['cs', 'rs']:
            output, costs, _ = run(label + '-' + target, 'run', files,
                extras + ['--target', target, '--output', directory / (label + '-' + target)])
            assert output.endswith(expected_output), f'{label}-{target}: runtime control was not reached'
            if runtime_costs is None:
                runtime_costs = costs
            else:
                assert costs == runtime_costs, 'runtime backends changed verification resources'
        baseline = None
        cache = directory / (label + '-cache')
        if cache.exists():
            shutil.rmtree(cache)
        # verify accepts library inputs positionally, unlike the legacy run command.
        verify_files = files + ([archive] if label == 'archive' else [])
        verify_flags = [] if label == 'archive' else extras
        for phase in ['fresh', 'cold', 'warm', 'audit']:
            cache_flags = ['--resolution-cache:false'] if phase == 'fresh' else [
                '--cache-dir', cache, '--persistent-translation', '--translation-global-inputs']
            if phase == 'audit':
                cache_flags += ['--resolution-cache-check', '--persistent-translation-audit']
            _, costs, events = run(label + '-' + phase, 'verify', verify_files, verify_flags + cache_flags)
            if baseline is None:
                baseline = costs
            assert costs == baseline, (label, phase, costs, baseline)
            if phase == 'cold':
                results = [e for e in events if e.get('ev') == 'result-cache']
                assert len(results) == 1 and results[0]['solverStarts'] > 0, results
            if phase == 'warm':
                results = [e for e in events if e.get('ev') == 'result-cache']
                modules = [e for e in events if e.get('ev') == 'persistent-module']
                assert len(results) == 1 and results[0]['solverStarts'] == 0, results
                assert modules and all(e['hit'] == 'translation-key' for e in modules), modules
            if phase == 'audit':
                audits = [e for e in events if e.get('ev') == 'persistent-translation']
                assert len(audits) == 1 and audits[0]['auditChecks'] > 0 and audits[0]['auditMismatches'] == 0, audits

    # C# currently treats direct trait-field writes anywhere in a constructor
    # as backing-field accesses, even through a trait-typed receiver. The shared
    # oracle uses the equivalent verified Write method; retain the direct Rust
    # lvalue as an additional runtime control rather than dropping that coverage.
    assert fixture.read_text().count('view.Write(v);') == 1
    direct = write('constructor-trait-write.dfy', fixture.read_text().replace(
        'view.Write(v);', 'view.value := v;'))
    output, _, _ = run('constructor-trait-write', 'run', [direct],
                      ['--target', 'rs', '--output', directory / 'constructor-trait-write'])
    assert output.endswith(expected_output), 'constructor trait-field update was not reached'

    # Compile the producer and consumer independently, using only the public
    # namespaces and translation record across their Rust roots.
    link = directory / 'link'
    link.mkdir(exist_ok=True)
    run('link-producer', 'translate rs', [producer], ['--no-verify', '--include-runtime',
        '--rust-module-name', 'producer', '--output', link / 'producer'])
    run('link-consumer', 'translate rs', [client], ['--no-verify', '--library', archive,
        '--rust-module-name', 'consumer', '--translation-record', link / 'producer-rust/src/producer-rs.dtr',
        '--output', link / 'consumer'])
    (link / 'link.rs').write_text('''#[path = "producer-rust/src/producer.rs"]
pub mod producer;
#[path = "consumer-rust/src/consumer.rs"]
mod consumer_generated;
pub mod consumer {
    pub use crate::producer::*;
    pub use crate::consumer_generated::Client;
}
pub use producer::*;
fn main() {
    consumer::Client::_default::Main(&dafny_runtime::Sequence::from_array_owned(vec![]));
}
''')
    (link / 'Cargo.toml').write_text('''[package]
name = "trait_storage_client"
version = "0.1.0"
edition = "2021"
[dependencies]
dafny_runtime = { path = "producer-rust/runtime" }
[[bin]]
name = "trait_storage_client"
path = "link.rs"
''')
    rc, output = invoke(['cargo', 'run', '--quiet', '--manifest-path', str(link / 'Cargo.toml')])
    write('link.log', output)
    assert rc == 0 and output == expected_output, 'separately linked trait storage differs; see link.log'

    # Keep foreign-owner checks independent of the older refinement diagnostic.
    boundary_producer = producer_text.replace('module Refined refines B { }\n', '')
    for label, text in [
        ('foreign-owner', boundary_producer.replace('class Flags extends',
                                               'class {:extern "NativeFlags"} Flags extends')),
        ('foreign-trait', boundary_producer.replace('trait Root<T>', 'trait {:extern} Root<T>')),
        # Put the foreign field after a generated field: checking only the first
        # inherited storage declaration must not silently accept the foreign one.
        ('foreign-field', boundary_producer.replace('var value: T', 'var value: T\n    var {:extern} native: T')),
    ]:
        foreign = write(label + '.dfy', text)
        errors, _, _ = run(label, 'translate rs', [foreign],
                           ['--no-verify', '--output', directory / label], 3)
        assert 'foreign-owned storage or non-class implementations are not supported' in errors
    off, _, _ = run('option-off', 'verify', [source], ['--recursive-modules:false'], 2)
    assert 'cycle' in off
    negative = write('negative.dfy', producer_text + """module Negative {
  import B
  method Wrong() { var x := new B.Flags(false); assert x.value; }
  method Live() { var x := new B.Flags(true); assert x.value; assert false; }
}
""")
    for label, extra in [('plain', []), ('axioms', ['--additional-axioms'])]:
        errors, _, _ = run('negative-' + label, 'verify', [negative], extra, 4)
        assert errors.count('Error: assertion might not hold') == 2 and '2 errors' in errors
    print('Rust trait storage matches independent C# source and archive execution.')
    print('Fresh/cold/warm/audit verdicts and per-VC resources agree; warm caches hit.')
    print('Foreign storage, option-off, wrong-value and reachable-false controls passed.')


if __name__ == '__main__':
    main()
