#!/usr/bin/env python3
"""Check Go package-cycle rejection without approximating native import syntax."""
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys


exe, solver, source, inputs, directory = (Path(p).resolve() for p in sys.argv[1:])
if directory.exists():
    shutil.rmtree(directory)
directory.mkdir(parents=True)
(directory / 'tmp').mkdir()
os.environ.setdefault('TMPDIR', str(directory / 'tmp'))
os.environ['MSBUILDDISABLENODEREUSE'] = '1'
os.environ['UseSharedCompilation'] = 'false'
for variable in ['DAFNY_CACHE_DIR', 'DAFNY_CACHE_PARTITION']:
    os.environ.pop(variable, None)
commands = 0
real_go = shutil.which('go')
assert real_go, 'Go is required for the package-identity controls'
wrapper = directory / 'bin'
wrapper.mkdir()
go = wrapper / 'go'
go.write_text('#!' + sys.executable + '\n' + '''import json, os, sys
with open(os.environ['GO_CYCLE_INVOCATIONS'], 'a') as log:
    log.write(sys.argv[1] + '\\n')
if sys.argv[1] == 'list' and os.environ.get('GO_CYCLE_BAD_METADATA'):
    print('unrecognized loader output')
    sys.exit(0)
os.execv(''' + repr(real_go) + ''', ['go', *sys.argv[1:]])
''')
go.chmod(0o755)


def run(label, files, *, command='run', target='go', flags=(), expected=0,
        verify=False, bad_metadata=False, recursive=True):
    global commands
    output = directory / label
    output.mkdir()
    args = [shutil.which('dotnet'), str(exe), command,
            *(str(f) for f in files if f.suffix != '.go'),
            '--type-system-refresh', '--member-invariants', '--recursive-modules',
            '--standard-libraries:false', '--allow-external-contracts',
            '--general-traits=legacy', '--cores', '2', '--resource-limit', '5000000',
            '--verification-time-limit', '30', '--solver-path', str(solver),
            '--show-snippets:false', '--use-basename-for-filename']
    for native in (f for f in files if f.suffix == '.go'):
        args += (['--input'] if command == 'run' else []) + [str(native)]
    if command != 'verify':
        args += ['--target', target, '--output', str(output / 'program')]
    if not recursive:
        args.remove('--recursive-modules')
    if verify:
        args += ['--log-format', 'json;LogFileName=' + str(output / 'proof.json'),
                 '--boogie', '/normalizeDeclarationOrder:0', '--boogie', '/restartProver']
    else:
        args += ['--no-verify']
    environment = dict(os.environ, PATH=str(wrapper) + os.pathsep + os.environ['PATH'],
                       GO_CYCLE_INVOCATIONS=str(output / 'go-invocations'))
    if bad_metadata:
        environment['GO_CYCLE_BAD_METADATA'] = '1'
    child = subprocess.Popen(args + list(map(str, flags)), stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True,
                             start_new_session=True, env=environment)
    try:
        text, _ = child.communicate(timeout=180)
    finally:
        if child.poll() is None:
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass
            child.wait()
    (output / 'run.log').write_text(text)
    assert child.returncode == expected, (label, child.returncode, expected, text)
    assert not any(word in text.lower() for word in
                   ['out of resource', 'timed out', 'inconclusive', 'unhandled exception']), (label, text)
    commands += 1
    return text, output


def invocations(output):
    # goimports can query `go env` while formatting; it does not build packages.
    return [command for command in (output / 'go-invocations').read_text().splitlines()
            if command in ['list', 'build', 'run']]


def costs(output):
    records = json.loads((output / 'proof.json').read_text())['verificationResults']
    result = sorted((r['name'], v['vcNum'], v['outcome'], v['resourceCount'])
                    for r in records for v in r['vcResults'])
    assert result and all(row[2] == 'Valid' for row in result), result
    return result


# An acyclic native package stays separate from the generated recursive group.
native = directory / 'foreign.go'
bridge = directory / 'bridge.go'
native.write_text('''package Foreign
import "dafny"
// import "DafnyGroup_Foreign" is deliberately only a comment.
const example = `import "DafnyGroup_Foreign"`
func Ping() dafny.Int { return dafny.One }
''')
cycle_source = inputs / 'git-issue-466-go-foreign-cycle.dfy'
text, output = run('acyclic-native', [cycle_source, native])
assert text.rstrip().endswith('\n1'), text
generated = output / 'program-go' / 'src'
assert (generated / 'Foreign' / 'dafny_extern_0.go').exists()
assert (generated / 'DafnyGroup_Foreign').is_dir(), 'foreign identity was co-located'
assert invocations(output) == ['list', 'run'], output

# A failing native compilation still takes the ordinary Go diagnostic path.
native.write_text('package Foreign\nimport "dafny"\nfunc Ping() dafny.Int { return missing }\n')
text, _ = run('ordinary-native-error', [cycle_source, native], expected=3)
assert 'undefined: missing' in text and 'cannot preserve separate packages' not in text, text

diagnostic = 'Go recursive-module compilation cannot preserve separate packages with an import cycle:'
for command in ['build', 'run']:
    # Blank imports are real dependency edges, even without a symbol reference.
    native.write_text('''package Foreign
import (
    _ "DafnyGroup_Foreign"
    "dafny"
)
func Ping() dafny.Int { return dafny.One }
''')
    text, output = run('direct-' + command, [cycle_source, native], command=command, expected=3)
    assert diagnostic + ' DafnyGroup_Foreign -> Foreign -> DafnyGroup_Foreign.' in text, text
    assert invocations(output) == ['list'], 'cycle reached native build/run'
    if command == 'build':
        # Missing metadata must fall back to a real build, never accept a cycle.
        text, output = run('unavailable-metadata', [cycle_source, native], command='build',
                           expected=3, bad_metadata=True)
        assert 'import cycle not allowed' in text and diagnostic not in text, text
        assert invocations(output) == ['list', 'build'], output

    # Follow a separately supplied dependency, with alias and raw-string imports.
    native.write_text('''package Foreign
import (
    unused `Bridge`
    "dafny"
)
func Ping() dafny.Int { unused.Touch(); return dafny.One }
''')
    bridge.write_text('''package Bridge
import _ `DafnyGroup_Foreign`
func Touch() {}
''')
    text, _ = run('transitive-' + command, [cycle_source, native, bridge],
                  command=command, expected=3)
    assert diagnostic + ' DafnyGroup_Foreign -> Foreign -> Bridge -> DafnyGroup_Foreign.' in text, text

# Removing the actual back-edge permits a genuine separate-package execution.
bridge.write_text('package Bridge\nfunc Touch() {}\n')
text, _ = run('acyclic-transitive', [cycle_source, native, bridge])
assert text.rstrip().endswith('\n1'), text

# No extra loader process is added to ordinary programs, with the option on or off.
ordinary = directory / 'ordinary.dfy'
ordinary.write_text('method Main() { print 42, "\\n"; }\n')
for recursive in [False, True]:
    text, output = run('ordinary-' + str(recursive), [ordinary], recursive=recursive)
    assert text.rstrip().endswith('\n42') and invocations(output) == ['run'], text

# Independently emitted runtimes agree; checking imports adds no verifier fact.
runtime = []
for target in ['cs', 'go']:
    text, _ = run('runtime-' + target, [source], target=target)
    assert text.rstrip().endswith('\n42'), text
    runtime.append(text)
assert runtime[0] == runtime[1], runtime

reference = None
for phase in ['fresh', 'cold', 'warm', 'audit']:
    flags = ['--resolution-cache:false'] if phase == 'fresh' else [
        '--cache-dir', directory / 'cache', '--persistent-translation', '--translation-global-inputs']
    if phase == 'audit':
        flags += ['--resolution-cache-check', '--persistent-translation-audit']
    profile = directory / (phase + '.jsonl')
    text, output = run(phase, [source], command='verify', verify=True,
                       flags=flags + ['--pipeline-profile', profile])
    actual = costs(output)
    if reference is None:
        reference = actual
    assert actual == reference, (phase, reference, actual)
    events = [json.loads(line) for line in profile.read_text().splitlines()]
    if phase == 'warm':
        counters = [e for e in events if e.get('ev') == 'result-cache']
        assert len(counters) == 1 and counters[0]['solverStarts'] == 0, counters
    if phase == 'audit':
        counters = [e for e in events if e.get('ev') == 'persistent-translation']
        assert len(counters) == 1 and counters[0]['auditChecks'] > 0 and counters[0]['auditMismatches'] == 0, counters

negative = directory / 'false.dfy'
negative.write_text(source.read_text().replace('assert P.Value(42) == 42;', 'assert false;'))
assert 'assert false;' in negative.read_text()
text, output = run('vacuity', [negative], verify=True, expected=4)
assert 'assertion might not hold' in text and not (output / 'program-go').exists(), text
print('Go separate-package gate: cycles rejected, acyclic identities preserved, false assertion rejected')
print(f'{commands} commands; {len(reference)} per-VC records equal in fresh/cold/warm/audit')
