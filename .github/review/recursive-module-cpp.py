#!/usr/bin/env python3
"""Compare recursive C++ compilation with independently emitted C# programs."""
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


def run(label, files, *, target='cpp', flags=(), cache=None, audit=False,
        command='run', expected=0, runtime_error=None, no_verify=False, output_file=None, recursive=True):
    global commands
    output = directory / label
    output.mkdir()
    args = [shutil.which('dotnet'), str(exe), command, *map(str, files),
            '--type-system-refresh', '--member-invariants', '--recursive-modules',
            '--standard-libraries:false', '--allow-deprecation', '--unicode-char:false',
            '--show-snippets:false', '--use-basename-for-filename', '--cores', '2',
            '--resource-limit', '5000000', '--verification-time-limit', '30',
            '--solver-path', str(solver)]
    if not recursive:
        args.remove('--recursive-modules')
    if command != 'verify':
        args += ['--target', target, '--output', str(output_file or output / 'program')]
    if no_verify:
        args += ['--no-verify']
    else:
        args += ['--log-format', 'json;LogFileName=' + str(output / 'proof.json')]
    if target != 'lib' and '--input' not in flags:
        args += ['--boogie', '/normalizeDeclarationOrder:0', '--boogie', '/restartProver']
    args += ['--pipeline-profile', str(output / 'profile.jsonl')]
    if cache:
        args += ['--cache-dir', str(cache), '--persistent-translation', '--translation-global-inputs']
    else:
        args += ['--resolution-cache:false']
    if audit:
        args += ['--resolution-cache-check', '--persistent-translation-audit']
    # verify takes archives as files and has no compiler-only wrapper-erasure option.
    command_flags = [f for f in flags if not (command == 'verify' and
        (f == '--input' or str(f).startswith('--optimize-erasable-datatype-wrapper:')))]
    rc, text = invoke(args + list(map(str, command_flags)))
    (output / 'run.log').write_text(text)
    if runtime_error:
        assert rc != 0 and runtime_error in text, (label, rc, text)
        if target == 'cpp':
            assert (output / 'program.exe').exists(), (label, 'no executable')
    else:
        assert rc == expected, (label, rc, expected, text)
    assert not re.search(r'out of resource|timed out|inconclusive|Unhandled exception', text, re.I), (label, text)
    if expected == 4:
        assert not (output / 'program.cpp').exists(), label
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
producer.write_text((inputs / 'git-issue-466-stage7-library.dfy').read_text() + '\n' +
                    (inputs / 'git-issue-466-cpp-extra.dfy').read_text())
client = directory / 'client.dfy'
text = (inputs / 'git-issue-466-java-client.dfy').read_text()
assert text.count('module Client {') == text.count('method Main() {') == 1
client.write_text(text.replace('module Client {', 'module Client { import CppExtra')
                  .replace('method Main() {', 'method Main() { CppExtra.Checks();'))
source = directory / 'source.dfy'
source.write_text('include "producer.dfy"\ninclude "client.dfy"\n')
for label, variant in [('erased', []), ('unerased', ['--optimize-erasable-datatype-wrapper:false',
                                                '--resolution-threads', '3', '--additional-axioms'])]:
    library = directory / ('producer-' + label + '.doo')
    run('producer-' + label, [producer], target='lib', command='build', flags=variant, output_file=library)
    for archive in (False, True):
        case = label + ('-library' if archive else '-source')
        files = [client] if archive else [source]
        flags = variant + (['--input', library] if archive else ['--verify-included-files'])
        oracle, costs, _ = run(case + '-oracle', files, target='cs', flags=flags)
        assert 'true true 2\n8 9\n17\n17\n23\ntrue false\n' in oracle, (case, oracle)
        assert oracle.endswith('true true true\n2\n4 3'), (case, oracle)
        for phase in ['fresh', 'cold', 'warm', 'audit']:
            _, resources, events = run(case + '-' + phase + '-verify', files, command='verify', flags=flags,
                cache=None if phase == 'fresh' else directory / (case + '-cache'), audit=phase == 'audit')
            assert resources == costs, (case, phase, resources, costs)
            cache_vc_records += len(resources)
            actual, native_resources, _ = run(case + '-' + phase + '-runtime', files,
                flags=flags, no_verify=phase != 'fresh')
            if phase == 'fresh':
                assert native_resources == costs and actual == oracle, (case, native_resources, costs, actual, oracle)
            else:
                # Cache verification and native execution are separate command paths.
                assert actual.strip() == 'Dafny program verifier did not attempt verification\n' + oracle, (case, phase, actual, oracle)
            if phase == 'fresh':
                summaries = [e for e in events if e.get('ev') == 'summary' and e.get('reason') == 'verify']
                assert len(summaries) == 1 and summaries[0]['tasksCompleted'] == len(resources), summaries
                assert summaries[0]['tasksCached'] == 0 and summaries[0]['tasksUnfinished'] == 0, summaries
            if phase == 'warm':
                counters = [e for e in events if e.get('ev') == 'result-cache']
                modules = [e for e in events if e.get('ev') == 'persistent-module']
                assert len(counters) == 1 and counters[0]['solverStarts'] == 0, counters
                assert modules and all(e['hit'] == 'translation-key' for e in modules), modules
            if phase == 'audit':
                counters = [e for e in events if e.get('ev') == 'persistent-translation']
                assert len(counters) == 1 and counters[0]['auditChecks'] > 0 and counters[0]['auditMismatches'] == 0, counters

# Checked invariant and reachable-false controls fail before native emission.
negative = inputs / 'git-issue-466-stage7-negative.dfy'
text, _, _ = run('negative', [negative], expected=4)
assert 'invariant might not hold' in text and 'assertion might not hold' in text, text
wrong = directory / 'wrong.dfy'
wrong.write_text('include "producer.dfy"\nmodule Wrong { import A method Main() { assert A.Start == 11; } }\n')
text, _, _ = run('wrong-result', [wrong], flags=['--verify-included-files'], expected=4)
assert 'assertion might not hold' in text, text

# A runtime expect must execute and propagate failure to the caller.
failed = directory / 'runtime-false.dfy'
failed.write_text('include "producer.dfy"\nmodule RuntimeFalse { import A method Main() { expect false, "recursive runtime control"; } }\n')
for target in ['cs', 'cpp']:
    run('runtime-false-' + target, [failed], target=target, runtime_error='recursive runtime control')

# These intentionally unverified programs exercise the native checked conversions.
for label, body, message in [
        ('index-overflow', 'var a := new int[18446744073709551616]; print "allocated";', 'array index exceeds'),
        ('index-negative', 'var a := new int[-1]; print "allocated";', 'array index exceeds'),
        ('zero-divisor', 'var zero := 0; print A.Start / zero;', 'integer division by zero')]:
    path = directory / (label + '.dfy')
    path.write_text('include "producer.dfy"\nmodule NativeError { import A method Main() { ' + body + ' } }\n')
    run(label, [path], no_verify=True, runtime_error=message)

# Erasing a constrained generic actual must not silently lose its witness.
constrained = directory / 'constrained.dfy'
constrained.write_text('include "producer.dfy"\nmodule Constrained { import A '
    'type Positive = n: int | n > 0 witness 5 '
    'method Main() { var a := new A.Tree<Positive>[1]; print a[0]; } }\n')
text, _, _ = run('constrained', [constrained], expected=3)
assert 'constrained generic arguments require a default-value descriptor' in text, text
native = directory / 'native-witness.dfy'
native.write_text('include "producer.dfy"\nmodule NativeWitness { import A '
    'newtype {:nativeType "byte"} Bounded = n: int | 0 <= n < 256 witness 7 '
    'method Main() { var a := new Bounded[1]; print a[0] == 7; } }\n')
text, _, _ = run('native-witness', [native])
assert text == 'true', text
# The shared runtime lookup repair also compiles under the ordinary backend.
ordinary = directory / 'ordinary.dfy'
ordinary.write_text('method Main() { var x: bv32 := 40; assert x + 2 == 42; print x + 2, "\\n"; }\n')
text, _, _ = run('ordinary', [ordinary], recursive=False)
assert text == '42', text
# macOS queries Homebrew before invoking the native compiler. Exercise each
# dependency failure without changing the user's installation or compiler.
if sys.platform == 'darwin':
    original_path = os.environ['PATH']
    probe_bin = directory / 'dependency-bin'
    probe_bin.mkdir()
    brew = probe_bin / 'brew'
    try:
        for label, body in [('missing-gmp', 'exit 1'), ('empty-gmp-prefix', 'exit 0')]:
            brew.write_text('#!/bin/sh\n' + body + '\n')
            brew.chmod(0o755)
            os.environ['PATH'] = str(probe_bin) + os.pathsep + original_path
            text, _, _ = run(label, [ordinary], no_verify=True, expected=3)
            assert 'requires GMP development files' in text, text
        brew.unlink()
        (probe_bin / 'dotnet').symlink_to(shutil.which('dotnet'))
        os.environ['PATH'] = str(probe_bin) + ':/usr/bin:/bin:/usr/sbin:/sbin'
        text, _, _ = run('missing-brew', [ordinary], no_verify=True, expected=3)
        assert 'requires GMP development files' in text, text
    finally:
        os.environ['PATH'] = original_path
(directory / 'controls.json').write_text(json.dumps({'commands': commands, 'cacheVcRecords': cache_vc_records}) + '\n')
print('recursive C++ groups: runtime and cache controls passed')
