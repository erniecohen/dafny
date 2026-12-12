#!/usr/bin/env python3
"""Compare recursive Go compilation with independently emitted C# programs."""
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys

exe, solver, inputs, directory = (Path(p).resolve() for p in sys.argv[1:5])
module_runtime = Path(sys.argv[5]).resolve() if len(sys.argv) == 6 else None
module_name = 'example.test/groups'
runtime_module = 'github.com/dafny-lang/DafnyRuntimeGo/v4'
if directory.exists():
    shutil.rmtree(directory)
directory.mkdir(parents=True)
# The lit shell filters its environment. Keep child scratch beside explicit outputs.
(directory / 'tmp').mkdir()
os.environ.setdefault('TMPDIR', str(directory / 'tmp'))
os.environ['MSBUILDDISABLENODEREUSE'] = '1'
os.environ['UseSharedCompilation'] = 'false'
for variable in ['DAFNY_CACHE_DIR', 'DAFNY_CACHE_PARTITION']:
    os.environ.pop(variable, None)
if module_runtime:
    os.environ.update(GO111MODULE='on', GOWORK='off', GOPROXY='off', GOSUMDB='off')
os.environ['GOMAXPROCS'] = '3'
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


def module_file(root, name, dependencies=()):
    text = f'module {name}\n\ngo 1.21\nrequire {runtime_module} v4.0.0\n'
    text += f'replace {runtime_module} => {json.dumps(str(module_runtime))}\n'
    for dependency, path in dependencies:
        text += f'require {dependency} v0.0.0\nreplace {dependency} => {json.dumps(str(path))}\n'
    (root / 'go.mod').write_text(text)


def native_source(name):
    if not module_runtime or not str(name).endswith('.go'):
        return inputs / name
    destination = directory / 'native' / name
    destination.parent.mkdir(exist_ok=True)
    destination.write_text((inputs / name).read_text().replace('"dafny"', f'"{runtime_module}/dafny"'))
    return destination


def run(label, files, *, target='go', flags=(), cache=None, audit=False,
        command='run', expected=0, runtime_error=None, no_verify=False, output_file=None, recursive=True, native_files=None, go_module=module_name):
    global commands
    # Backend-specific module options belong to translate; execute Go explicitly below.
    actual_command = 'translate' if module_runtime and target == 'go' and command != 'verify' else command
    output = directory / label
    output.mkdir()
    args = [shutil.which('dotnet'), str(exe), actual_command, *([target] if actual_command == 'translate' else []), *map(str, files),
            '--type-system-refresh', '--member-invariants', '--recursive-modules',
            '--standard-libraries:false', '--allow-deprecation', '--allow-external-contracts', '--general-traits=legacy', '--unicode-char:false',
            '--show-snippets:false', '--use-basename-for-filename', '--cores', '2',
            '--resource-limit', '5000000', '--verification-time-limit', '30',
            '--solver-path', str(solver)]
    if not recursive:
        args.remove('--recursive-modules')
    if command != 'verify':
        args += ([] if actual_command == 'translate' else ['--target', target]) + ['--output', str(output_file or output / 'program')]
    if module_runtime and target == 'go' and command != 'verify':
        args += ['--go-module-name', go_module, '--include-runtime:false']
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
        native = native_files if native_files is not None else (['git-issue-466-go-package.cs'] if target == 'cs' else ['git-issue-466-go-package.go', 'git-issue-466-go-foreign-matrix-refined.go'])
        if not module_runtime or target != 'go':
            for f in native:
                args += ['--input', str(native_source(f))]
    # verify takes archives as files and has no compiler-only wrapper-erasure option.
    command_flags = [f for f in flags if not (command == 'verify' and
        (f == '--input' or str(f).startswith('--optimize-erasable-datatype-wrapper:')))]
    if actual_command == 'translate':
        # A positional archive is compiled here; --library denotes separately translated code.
        command_flags = [f for f in command_flags if f != '--input']
    rc, text = invoke(args + list(map(str, command_flags)))
    (output / 'run.log').write_text(text)
    if runtime_error:
        assert rc != 0 and runtime_error in text, (label, rc, text)
    else:
        assert rc == expected, (label, rc, expected, text)
    if module_runtime and target == 'go' and command in ('run', 'build') and expected == 0 and not runtime_error:
        root = Path(str(output_file or output / 'program') + '-go')
        for name in native:
            file = native_source(name)
            package = re.search(r'^package\s+(\w+)', file.read_text(), re.M).group(1)
            shutil.copy2(file, root / package / file.name)
    if module_runtime and target == 'go' and command == 'run' and expected == 0 and not runtime_error:
        root = Path(str(output_file or output / 'program') + '-go')
        module_file(root, go_module)
        native_rc, native_text = invoke(['go', 'run', '-C', str(root), '.'])
        (output / 'native.log').write_text(native_text)
        assert native_rc == 0, (label, native_rc, native_text)
        text += native_text
        (output / 'run.log').write_text(text)
    assert not re.search(r'out of resource|timed out|inconclusive|Unhandled exception', text, re.I), (label, text)
    if expected == 4:
        assert not (output / 'program-go').exists(), label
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
original = (inputs / 'git-issue-466-go-package-library.dfy').read_text()
client = directory / 'client.dfy'
client_text = (inputs / 'git-issue-466-go-package-client.dfy').read_text()
source = directory / 'source.dfy'
source.write_text('include "producer.dfy"\ninclude "client.dfy"\n')
for label, variant in [('erased', []), ('unerased', ['--optimize-erasable-datatype-wrapper:false',
                                                '--resolution-threads', '3', '--additional-axioms'])]:
    for archive in (False, True):
        # Arbitrary extern contracts cannot certify a cross-module trait implementation.
        producer.write_text(original.replace('class Implementation extends A.Counter', 'class Implementation') if archive else original)
        client.write_text(client_text.replace('var counter: A.Counter', 'var counter') if archive else client_text)
        case = label + ('-library' if archive else '-source')
        library = directory / (case + '.doo')
        if archive:
            run(case + '-producer', [producer], target='lib', command='build', flags=variant, output_file=library)
        files = [client] if archive else [source]
        flags = variant + (['--input', library] if archive else ['--verify-included-files'])
        oracle, costs, _ = run(case + '-oracle', files, target='cs', flags=flags)
        assert '42\n42\n23\n5 19\n' in oracle and oracle.endswith('4 3'), oracle
        for phase in ['fresh', 'cold', 'warm', 'audit']:
            _, resources, events = run(case + '-' + phase + '-verify', files, command='verify', flags=flags,
                cache=None if phase == 'fresh' else directory / (case + '-cache'), audit=phase == 'audit')
            assert resources == costs, (case, phase, resources, costs)
            cache_vc_records += len(resources)
            actual, native_resources, _ = run(case + '-' + phase + '-runtime', files, flags=flags, no_verify=phase != 'fresh')
            if phase == 'fresh':
                assert native_resources == costs and actual == oracle, (case, actual, oracle, native_resources, costs)
            else:
                assert actual.strip() == 'Dafny program verifier did not attempt verification\n' + oracle, (case, phase, actual, oracle)
            generated = directory / (case + '-' + phase + '-runtime') / 'program-go'
            if not module_runtime:
                generated /= 'src'
            assert (generated / 'Foreign' / 'Foreign.go').exists(), 'foreign owner not selected'
            assert not (generated / 'DafnyGroup_A').exists(), 'separate group package survives'
            text = (generated / 'Foreign' / 'Foreign.go').read_text()
            assert not re.search(r'"Foreign"|"DafnyGroup_A"', text), 'self import'
            if module_runtime:
                assert f'"{module_name}/Foreign"' not in text, 'module-qualified self import'
            if phase == 'warm':
                counters = [e for e in events if e.get('ev') == 'result-cache']
                modules = [e for e in events if e.get('ev') == 'persistent-module']
                assert len(counters) == 1 and counters[0]['solverStarts'] == 0, counters
                assert modules and all(e['hit'] == 'translation-key' for e in modules), modules
            if phase == 'audit':
                counters = [e for e in events if e.get('ev') == 'persistent-translation']
                assert len(counters) == 1 and counters[0]['auditChecks'] > 0 and counters[0]['auditMismatches'] == 0, counters

# Explicit foreign type and package-function qualifiers resolve to the local owner.
actual, _, _ = run('qualified-owner', [inputs / 'git-issue-466-go-package-qualified.dfy'],
    native_files=['git-issue-466-go-package-qualified.go'])
assert actual == '3 23', actual

actual, _, _ = run('aliased-owner', [inputs / 'git-issue-466-go-package-alias.dfy'],
    native_files=['git-issue-466-go-package-qualified.go'])
assert actual == '3 23', actual

if module_runtime:
    # An explicit foreign import path has the same owner as its bare package name.
    qualified = directory / 'module-qualified.dfy'
    qualified.write_text((inputs / 'git-issue-466-go-package-alias.dfy').read_text().replace(
        '"OwnerAlias", "Foreign"', f'"OwnerAlias", "{module_name}/Foreign"'))
    actual, _, _ = run('module-qualified-owner', [qualified],
        native_files=['git-issue-466-go-package-qualified.go'])
    assert actual == '3 23', actual

    # Separate clients import the producer's owner, not their own module's package.
    link = directory / 'link'
    link.mkdir()
    producer_name, consumer_name = 'example.test/producer', 'example.test/consumer'
    run('link-producer', [producer], command='build', flags=variant, no_verify=True,
        output_file=link / 'producer', go_module=producer_name)
    producer_root = link / 'producer-go'
    module_file(producer_root, producer_name)
    records = list(link.rglob('*.dtr'))
    assert len(records) == 1, records
    run('link-consumer', [client], command='translate', no_verify=True, go_module=consumer_name,
        output_file=link / 'consumer', flags=variant + ['--library', library, '--translation-record', records[0]])
    consumer_root = link / 'consumer-go'
    module_file(consumer_root, consumer_name, [(producer_name, producer_root)])
    consumer_text = '\n'.join(p.read_text() for p in consumer_root.rglob('*.go'))
    assert f'"{producer_name}/Foreign"' in consumer_text, 'producer identity absent'
    assert f'"{consumer_name}/Foreign"' not in consumer_text, 'client rebound native owner'
    rc, text = invoke(['go', 'run', '-C', str(consumer_root), '.'])
    (link / 'run.log').write_text(text)
    assert rc == 0 and text.strip() == oracle, ('separate-link', rc, text, oracle)
    commands += 1

# The ownership annotation supplies no proof premise.
producer.write_text(original)
wrong = directory / 'wrong.dfy'
wrong.write_text('include "producer.dfy"\nmodule Wrong { import A method Main() { assert A.Start == 11; } method Vacuity() { var x := A.Identity(3); assert false; } }\n')
text, _, _ = run('wrong-result', [wrong], flags=['--verify-included-files'], expected=4)
assert text.count('assertion might not hold') == 2, text
negative = inputs / 'git-issue-466-stage7-negative.dfy'
text, _, _ = run('negative', [negative], expected=4)
assert 'invariant might not hold' in text and 'assertion might not hold' in text, text

# Reject ambiguous or invalid ownership before any native compiler invocation.
for label, declaration, message in [
    ('empty', 'module {:goGroupPackage ""} A { import B } module B { import A }', 'one non-reserved Go package identifier'),
    ('punctuation', 'module {:goGroupPackage "a/b"} A { import B } module B { import A }', 'one non-reserved Go package identifier'),
    ('arity', 'module {:goGroupPackage "Foreign", "Other"} A { import B } module B { import A }', 'one non-reserved Go package identifier'),
    ('keyword', 'module {:goGroupPackage "func"} A { import B } module B { import A }', 'one non-reserved Go package identifier'),
    ('reserved', 'module {:goGroupPackage "main"} A { import B } module B { import A }', 'one non-reserved Go package identifier'),
    ('acyclic', 'module {:goGroupPackage "Foreign"} A { }', 'requires a recursive module group'),
    ('conflict', 'module {:goGroupPackage "Foreign"} A { import B } module {:goGroupPackage "Other"} B { import A }', 'must agree on goGroupPackage'),
    ('duplicate', 'module {:goGroupPackage "Foreign"} A { import B } module B { import A } module {:goGroupPackage "Foreign"} C { import D } module D { import C }', 'must not share its owner'),
    ('default-group-collision', 'module {:goGroupPackage "DafnyGroup_E"} A { import B } module B { import A } module E { import F } module {:extern "Other"} F { import E }', 'must not share its owner'),
    ('disguised-owner', 'module {:goGroupPackage "Foreign"} A { import B class {:extern "Foreign", "Actual"} Native { function Local(): int { B.Value() } } } module {:extern "Foreign", "Elsewhere"} B { import A function Value(): int { 1 } }', 'owned by a foreign package'),
    ('module-owner-identity', 'module {:goGroupPackage "Foreign"} A { import B class {:extern "OwnerAlias", "Actual"} Native { function Local(): int { B.Value() } } } module {:extern "OwnerAlias", "other.test/module/Foreign"} B { import A function Value(): int { 1 } }', 'owned by a foreign package'),
    ('outside-owner', 'module {:goGroupPackage "Foreign"} A { import B class {:extern "Other", "Actual"} Native { function Local(): int { B.Value() } } } module B { import A function Value(): int { 1 } }', 'owned by a foreign package'),
    ('collision', 'module {:goGroupPackage "Foreign"} A { import B } module B { import A } module Foreign { }', 'must not share its owner')]:
    file = directory / (label + '.dfy')
    file.write_text(declaration + '\nmethod Main() {}\n')
    text, _, _ = run(label, [file], command='translate', flags=[], no_verify=True, expected=3)
    assert message in text, (label, text)
distinct = directory / 'distinct-default.dfy'
if module_runtime:
    # Avoid an unrelated missing-module warning for an empty foreign interface.
    distinct.write_text('module {:goGroupPackage "DafnyGroup_E"} A { import B } module B { import A } module E { import F } module F { import E } method Main() {}\n')
else:
    distinct.write_text('module {:goGroupPackage "E"} A { import B } module B { import A } module E { import F } module {:extern "Other"} F { import E } method Main() {}\n')
run('distinct-default', [distinct], command='translate', no_verify=True)
if not module_runtime:
    run('module-mode', [source], command='translate',
        flags=['--go-module-name', module_name], no_verify=True)

(directory / 'controls.json').write_text(json.dumps({'commands': commands, 'cacheVcRecords': cache_vc_records}) + '\n')
print('recursive Go foreign package: runtime and cache controls passed')
