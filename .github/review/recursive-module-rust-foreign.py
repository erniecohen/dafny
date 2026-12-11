#!/usr/bin/env python3
"""Compare recursive Rust compilation with independently emitted C# programs."""
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys

exe, solver, inputs, directory = (Path(p).resolve() for p in sys.argv[1:])
if directory.exists():
    shutil.rmtree(directory)
directory.mkdir(parents=True)
# The lit shell filters its environment. Keep child scratch beside explicit outputs.
(directory / 'tmp').mkdir()
os.environ.setdefault('TMPDIR', str(directory / 'tmp'))
os.environ['MSBUILDDISABLENODEREUSE'] = '1'
os.environ['UseSharedCompilation'] = 'false'
os.environ['CARGO_BUILD_JOBS'] = '3'
for variable in ['DAFNY_CACHE_DIR', 'DAFNY_CACHE_PARTITION']:
    os.environ.pop(variable, None)
commands = 0
cache_vc_records = 0


def invoke(args):
    child = subprocess.Popen(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             text=True, start_new_session=True)
    try:
        text, _ = child.communicate(timeout=180)
        return child.returncode, text
    finally:
        if child.poll() is None:
            try:
                os.killpg(child.pid, signal.SIGTERM)
            except (ProcessLookupError, PermissionError):
                pass
            try:
                child.wait(timeout=3)
            except subprocess.TimeoutExpired:
                pass
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass


def run(label, files, *, target='rs', flags=(), cache=None, audit=False,
        command='run', expected=0, runtime_error=None, no_verify=False, output_file=None, recursive=True, native_files=None):
    global commands
    output = directory / label
    output.mkdir()
    args = [shutil.which('dotnet'), str(exe), command, *([target] if command == 'translate' else []), *map(str, files),
            '--type-system-refresh', '--member-invariants', '--recursive-modules',
            '--standard-libraries:false', '--allow-deprecation', '--allow-external-contracts', '--general-traits=legacy', '--enforce-determinism',
            '--show-snippets:false', '--use-basename-for-filename', '--cores', '2',
            '--resource-limit', '5000000', '--verification-time-limit', '30',
            '--solver-path', str(solver)]
    if not recursive:
        args.remove('--recursive-modules')
    if command != 'verify':
        args += ['--optimize-erasable-datatype-wrapper:false']
        args += ([] if command == 'translate' else ['--target', target]) + ['--output', str(output_file or output / 'program')]
    if no_verify:
        args += ['--no-verify']
    else:
        args += ['--log-format', 'json;LogFileName=' + str(output / 'proof.json')]
    if target != 'lib' and '--input' not in flags and '--library' not in flags:
        args += ['--boogie', '/normalizeDeclarationOrder:0', '--boogie', '/restartProver']
    args += ['--pipeline-profile', str(output / 'profile.jsonl')]
    if cache:
        args += ['--cache-dir', str(cache), '--persistent-translation', '--translation-global-inputs']
    else:
        args += ['--resolution-cache:false']
    if audit:
        args += ['--resolution-cache-check', '--persistent-translation-audit']
    if command not in ('verify', 'translate') and target != 'lib':
        native = native_files if native_files is not None else (['git-issue-466-rust-foreign.cs'] if target == 'cs' else ['issue466_rust_foreign.rs'])
        for f in native:
            args += ['--input', str(inputs / f)]
    # verify takes archives as files and has no compiler-only wrapper-erasure option.
    command_flags = [f for f in flags if not (command == 'verify' and
        (f == '--input' or str(f).startswith('--optimize-erasable-datatype-wrapper:')))]
    rc, text = invoke(args + list(map(str, command_flags)))
    (output / 'run.log').write_text(text)
    if runtime_error:
        assert rc != 0 and runtime_error in text, (label, rc, text)
    else:
        assert rc == expected, (label, rc, expected, text)
    assert not re.search(r'out of resource|timed out|inconclusive|Unhandled exception', text, re.I), (label, text)
    if expected == 4:
        assert not (output / 'program-rust').exists(), label
    commands += 1
    if no_verify or expected != 0 or runtime_error:
        return text, None, []
    results = json.loads((output / 'proof.json').read_text())['verificationResults']
    # Legacy run/build log VC numbers from zero; the verify pipeline starts at one.
    costs = sorted((r['name'], v['vcNum'] + (command != 'verify'), v['outcome'], v['resourceCount'])
                   for r in results for v in r['vcResults'])
    assert costs and all(c[2] == 'Valid' for c in costs), (label, costs)
    footer = re.search(r'Dafny program verifier finished with \d+ verified, 0 errors\n', text)
    assert footer, (label, text)
    runtime = text[footer.end():].strip()
    events = [json.loads(line) for line in (output / 'profile.jsonl').read_text().splitlines()]
    return runtime, costs, events


producer = directory / 'producer.dfy'
producer.write_text((inputs / 'git-issue-466-rust-foreign-library.dfy').read_text())
client = directory / 'client.dfy'
client.write_text((inputs / 'git-issue-466-rust-foreign-client.dfy').read_text())
source = directory / 'source.dfy'
source.write_text('include "producer.dfy"\ninclude "client.dfy"\n')
for label, variant in [('ordinary', []), ('scheduled', ['--resolution-threads', '3', '--additional-axioms'])]:
    for archive in (False, True):
        case = label + ('-library' if archive else '-source')
        library = directory / (case + '.doo')
        if archive:
            run(case + '-producer', [producer], target='lib', command='build', flags=variant, output_file=library)
        files = [client] if archive else [source]
        flags = variant + (['--input', library] if archive else ['--verify-included-files'])
        oracle, costs, _ = run(case + '-oracle', files, target='cs', flags=flags)
        assert oracle == '16 24 31 37\n9 42 23\n5 0\n41 29\n3 5 7 19 19', oracle
        runtime_costs = costs
        _, costs, _ = run(case + '-baseline-verify', files, command='verify', flags=flags)
        for phase in ['fresh', 'cold', 'warm', 'audit']:
            _, resources, events = run(case + '-' + phase + '-verify', files, command='verify', flags=flags,
                cache=None if phase == 'fresh' else directory / (case + '-cache'), audit=phase == 'audit')
            assert resources == costs, (case, phase, resources, costs)
            cache_vc_records += len(resources)
            actual, native_resources, _ = run(case + '-' + phase + '-runtime', files, flags=flags, no_verify=phase != 'fresh')
            if phase == 'fresh':
                assert native_resources == runtime_costs and actual == oracle, (case, actual, oracle, native_resources, costs)
            else:
                assert actual.strip() == 'Dafny program verifier did not attempt verification\n' + oracle, (case, phase, actual, oracle)
            generated = (directory / (case + '-' + phase + '-runtime') / 'program-rust' / 'src' / 'program.rs').read_text()
            assert 'Self::NativeEcho(self, x)' in generated, 'mixed trait bridge absent'
            assert '::_dafny_externs::Foreign::Space::Actual' in generated, 'qualified native owner absent'
            assert 'modify_field!' in generated or 'md!' in generated, 'field writes absent'
            if phase == 'warm':
                counters = [e for e in events if e.get('ev') == 'result-cache']
                modules = [e for e in events if e.get('ev') == 'persistent-module']
                assert len(counters) == 1 and counters[0]['solverStarts'] == 0, counters
                assert modules and all(e['hit'] == 'translation-key' for e in modules), modules
            if phase == 'audit':
                counters = [e for e in events if e.get('ev') == 'persistent-translation']
                assert len(counters) == 1 and counters[0]['auditChecks'] > 0 and counters[0]['auditMismatches'] == 0, counters

# Separately translated clients use public paths and their own translation root.
link = directory / 'link'
link.mkdir()
run('link-producer', [producer, inputs / 'issue466_rust_foreign.rs'], command='translate', no_verify=True,
    flags=variant + ['--include-runtime', '--rust-module-name', 'producer'], output_file=link / 'producer')
run('link-consumer', [client], command='translate', no_verify=True,
    flags=variant + ['--rust-module-name', 'consumer', '--translation-record', link / 'producer-rust/src/producer-rs.dtr',
           '--library', library], output_file=link / 'consumer')
shutil.copy2(inputs / 'issue466_rust_foreign_link.rs', link / 'link.rs')
shutil.copy2(inputs / 'git-issue-466-rust-link.toml', link / 'Cargo.toml')
rc, text = invoke(['cargo', 'run', '--quiet', '--manifest-path', str(link / 'Cargo.toml')])
(link / 'run.log').write_text(text)
assert rc == 0 and text.strip() == oracle, ('separate-link', rc, text)
commands += 1

# Native ownership supplies no verifier premise.
wrong = directory / 'wrong.dfy'
wrong.write_text('include "producer.dfy"\nmodule Wrong { import Base import Refined method Main() { assert Base.Start == 11; } method Vacuity() { var x := new Refined.Storage<int>.Init(1); var p:Refined.Protocol<int> := x; var y := p.Foreign(3); var a,b := p.Pair(5); assert false; } }\n')
text, _, _ = run('wrong-result', [wrong], flags=['--verify-included-files'], expected=4)
assert text.count('assertion might not hold') == 2, text
negative = inputs / 'git-issue-466-stage7-negative.dfy'
text, _, _ = run('negative', [negative], expected=4)
assert 'invariant might not hold' in text and 'assertion might not hold' in text, text
# Getter/setter trait storage and foreign enclosing paths for generated bodies
# remain explicit boundaries; none may reach a native compiler with partial output.
for label, name, diagnostic in [
    ('trait-fields', 'git-issue-466-rust-imported-traits.dfy', 'no inherited trait fields'),
    ('foreign-body', 'git-issue-466-rust-imported-body.dfy', 'without a foreign enclosing path'),
    ('constructor-path', 'git-issue-466-rust-constructor-foreign-body.dfy', 'without a foreign enclosing path')]:
    text, _, _ = run(label, [inputs / name], command='translate', no_verify=True, expected=3)
    assert diagnostic in text, (label, text)
# Without the opt-in group path, the pre-existing Rust extern rejection remains.
ordinary = directory / 'ordinary.dfy'
ordinary.write_text('module {:extern "Alias", "Foreign.Space"} Foreign { class {:extern "Foreign.Space", "Actual"} Native { function Local():int { 1 } } }\nmethod Main() {}\n')
text, _, _ = run('option-off', [ordinary], command='translate', no_verify=True, recursive=False, expected=3)
assert 'Multi-argument externs not supported' in text or 'Externs on modules can only have' in text, text
(directory / 'controls.json').write_text(json.dumps({'commands': commands, 'cacheVcRecords': cache_vc_records}) + '\n')
print('recursive Rust foreign groups: runtime and cache controls passed')
