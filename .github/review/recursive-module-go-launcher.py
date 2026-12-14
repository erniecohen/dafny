#!/usr/bin/env python3
"""Exercise the opt-in Go module launcher, not a separate replacement launcher."""
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys


def main():
    dll, solver, fixture, directory = (Path(p).resolve() for p in sys.argv[1:])
    if directory.exists():
        shutil.rmtree(directory)
    directory.mkdir(parents=True)
    (directory / 'tmp').mkdir()
    os.environ.setdefault('TMPDIR', str(directory / 'tmp'))
    os.environ.update(MSBUILDDISABLENODEREUSE='1', UseSharedCompilation='false',
                      GOMAXPROCS='2', GOPROXY='off', GOSUMDB='off', GOTOOLCHAIN='local')
    for variable in ['DAFNY_CACHE_DIR', 'DAFNY_CACHE_PARTITION']:
        os.environ.pop(variable, None)
    real_go = shutil.which('go')
    assert real_go, 'Go is required for module launcher controls'
    commands = 0
    module = 'example.test/launcher'
    source = fixture.read_text().replace('include "Inputs/git-issue-466-stage7-library.dfy"',
                                        'include ' + json.dumps(str(fixture.parent / 'Inputs/git-issue-466-stage7-library.dfy')))
    flags = ['--type-system-refresh', '--member-invariants', '--recursive-modules',
             '--general-traits=legacy', '--standard-libraries:false', '--cores', '2',
             '--solver-path', str(solver), '--resource-limit', '1000000',
             '--verification-time-limit', '30', '--allow-external-contracts', '--show-snippets:false', '--use-basename-for-filename']

    def write(name, text):
        path = directory / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    # A valid unrelated workspace catches accidental dependence on the caller's workspace.
    write('other/go.mod', 'module example.test/other\n\ngo 1.21\n')
    workspace = write('ambient.work', 'go 1.23\n\nuse ./other\n')
    wrapper = write('bin/go', '#!' + sys.executable + '\n' + '''import json, os, sys
with open(os.environ['GO_LAUNCH_TRACE'], 'a') as log:
    log.write(json.dumps({'args': sys.argv[1:], 'cwd': os.getcwd(),
                          'module': os.environ.get('GO111MODULE'),
                          'workspace': os.environ.get('GOWORK')}) + '\\n')
if sys.argv[1] in ('run', 'build') and os.environ.get('GO_LAUNCH_FAIL') == sys.argv[1]:
    print('Go launcher failure control', file=sys.stderr)
    sys.exit(37)
os.execv(''' + repr(real_go) + ''', ['go', *sys.argv[1:]])
''')
    wrapper.chmod(0o755)

    def invoke(args, *, cwd=directory, environment=None):
        nonlocal commands
        commands += 1
        child = subprocess.Popen(list(map(str, args)), cwd=cwd, env=environment,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 text=True, start_new_session=True)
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

    def run(label, files, *, target='go', command='run', extra=(), expected=0,
            arguments=(), recursive=True, module_mode=True, fail=None, verify=False,
            standard_libraries=False, manifest=None):
        output = directory / label
        output.mkdir()
        if manifest is not None:
            (output / 'program-go').mkdir()
            (output / 'program-go/go.mod').write_text(manifest)
        args = ['dotnet', dll, *command.split(), *files, *flags]
        if not recursive:
            args[args.index('--recursive-modules')] = '--recursive-modules:false'
        if standard_libraries:
            args[args.index('--standard-libraries:false')] = '--standard-libraries'
        if command != 'verify':
            if not command.startswith('translate '):
                args += ['--target', target]
            args += ['--output', output.relative_to(directory) / 'program']
            if target == 'go' and module_mode:
                args += ['--go-module-name', module]
        if not verify:
            args += ['--no-verify']
        trace = output / 'go-invocations.jsonl'
        environment = dict(os.environ, PATH=str(wrapper.parent) + os.pathsep + os.environ['PATH'],
                           GO111MODULE='off', GOWORK=str(workspace) if module_mode else 'off',
                           GO_LAUNCH_TRACE=str(trace))
        environment.pop('GO_LAUNCH_FAIL', None)
        if fail:
            environment['GO_LAUNCH_FAIL'] = fail
        rc, text = invoke([*args, *extra, *(['--', *arguments] if arguments else [])], environment=environment)
        (output / 'run.log').write_text(text)
        assert rc == expected, (label, rc, expected, text)
        assert not re.search(r'out of resource|timed out|inconclusive|Unhandled exception', text, re.I), (label, text)
        calls = [json.loads(line) for line in trace.read_text().splitlines()] if trace.exists() else []
        native = [c for c in calls if c['args'][0] in ('build', 'run')]
        if target == 'go' and module_mode and recursive and expected == 0 and command in ('build', 'run'):
            operation = 'run' if command == 'run' and 'method Main' in Path(files[0]).read_text() else 'build'
            assert native and native[-1]['args'][0] == operation, (label, calls)
            assert native[-1]['args'][-len(arguments)-1 if arguments else -1] == '.', (label, native)
            root = output / 'program-go'
            loaders = [c for c in calls if c['args'][:3] == ['list', '-e', '-json']]
            # The preflight must load the same module package as the real build/run.
            assert loaders and all(c['args'][-1] == '.' for c in loaders), (label, loaders)
            for call in [*loaders, *native]:
                assert Path(call['cwd']) == root, (label, call)
                assert call['module'] == 'on' and call['workspace'] == 'off', (label, call)
            manifest = (root / 'go.mod').read_text()
            assert ('module ' + json.dumps(module)) in manifest and 'go 1.21' in manifest, (label, manifest)
            runtime = (root / 'System_/System_.go').read_text()
            assert '"' + module + '/dafny"' in runtime and '"dafny"' not in runtime, label
        return text, output, native

    def runtime(text):
        footer = re.search(r'Dafny program verifier (?:did not attempt verification|finished with \d+ verified, 0 errors)\n', text)
        assert footer, text
        return text[footer.end():].strip()

    program = write('source.dfy', source)
    oracle, _, _ = run('cs-source', [program], target='cs', arguments=['argument with spaces'])
    oracle = runtime(oracle)
    assert '6 7 8\n10 9 8 7' in oracle and oracle.endswith('arg argument with spaces'), oracle
    for label, extra in [('source', []), ('unerased', ['--optimize-erasable-datatype-wrapper:false', '--additional-axioms'])]:
        expected = oracle
        if extra:
            reference, _, _ = run('cs-' + label, [program], target='cs', extra=extra, arguments=['argument with spaces'])
            expected = runtime(reference)
        actual, _, _ = run(label, [program], extra=extra, arguments=['argument with spaces'])
        assert runtime(actual) == expected, (label, actual, expected)
    _, built, _ = run('build', [program], command='build')
    binary = built / ('program.exe' if os.name == 'nt' else 'program')
    assert binary.is_file(), binary
    rc, text = invoke([binary, 'argument with spaces'])
    assert rc == 0 and text.strip() == oracle, (rc, text, oracle)

    producer = fixture.parent / 'Inputs/git-issue-466-stage7-library.dfy'
    _, archive_output, _ = run('archive-producer', [producer], target='lib', command='build', verify=True)
    archive = archive_output / 'program.doo'
    assert archive.exists(), archive
    client = write('client.dfy', re.sub(r'^include .*\n', '', source, flags=re.M))
    for target in ['cs', 'go']:
        actual, _, _ = run('archive-' + target, [client], target=target,
                           extra=['--input', archive], arguments=['argument with spaces'])
        assert runtime(actual) == oracle, (target, actual, oracle)
    _, library_output, _ = run('no-main-build', [producer], command='build')
    assert (library_output / 'program.a').read_bytes().startswith(b'!<arch>'), library_output
    _, empty_run, _ = run('no-main-run', [producer])
    assert not (empty_run / 'program').exists(), empty_run

    native = write('native.dfy', '''module {:goGroupPackage "Owned"} A {
  import B
  function {:extern "Owned.Tools", "Identity"} Identity(x: int): (r: int) ensures r == x
  function Value(): int { Identity(B.Value()) }
}
module B { import A function Value(): int { 42 } function Zero(): int { 0 } }
method Main() { print A.Value(), "\\n"; }
''')
    native_oracle = write('native-cs.dfy', native.read_text().replace(
        '{:extern "Owned.Tools", "Identity"} ', '').replace('ensures r == x', 'ensures r == x { x }'))
    expected, _, _ = run('native-cs', [native_oracle], target='cs')
    assert runtime(expected) == '42', expected
    foreign = write('native.go', 'package Owned\nimport "' + module + '/dafny"\ntype tools struct{}\nvar Tools = tools{}\nfunc (tools) Identity(x dafny.Int) dafny.Int { return x.Plus(Companion_G1_Default___.Zero()) }\n')
    actual, _, _ = run('native', [native], extra=['--input', foreign])
    assert runtime(actual) == runtime(expected), (actual, expected)
    broken = write('broken.go', foreign.read_text() + '\ninvalid native syntax\n')
    errors, _, _ = run('native-invalid', [native], extra=['--input', broken], expected=3)
    assert 'syntax error' in errors, errors
    for command in ['run', 'build']:
        errors, _, _ = run('failed-' + command, [program], command=command, fail=command, expected=3)
        assert 'Go launcher failure control' in errors, errors
        errors, _, calls = run('external-runtime-' + command, [program], command=command,
                               extra=['--include-runtime:false'], expected=3)
        assert 'requires --include-runtime' in errors and not calls, errors

    cycle = write('cycle.dfy', '''module {:extern "Foreign", "example.test/launcher/Foreign"} A {
 import B method {:extern} Ping() returns (n: int)
}
module B { import A method Value() returns (n: int) { n := A.Ping(); } }
method Main() { var n := B.Value(); print n, "\\n"; }
''')
    separate = write('separate.go', 'package Foreign\nimport "' + module + '/dafny"\nfunc Ping() dafny.Int { return dafny.One }\n')
    reference = write('separate-cs.dfy', cycle.read_text().replace(
        '{:extern "Foreign", "example.test/launcher/Foreign"} ', '').replace(
        'method {:extern} Ping() returns (n: int)', 'method Ping() returns (n: int) { n := 1; }'))
    expected, _, _ = run('separate-cs', [reference], target='cs')
    actual, _, _ = run('separate', [cycle], extra=['--input', separate])
    assert runtime(actual) == runtime(expected) == '1', (actual, expected)
    separate.write_text(separate.read_text().replace('import "', 'import _ "' + module + '/DafnyGroup_Foreign"\nimport "', 1))
    errors, _, calls = run('cycle', [cycle], extra=['--input', separate], expected=3)
    assert 'cannot preserve separate packages with an import cycle' in errors and not calls, errors

    plain = write('plain.dfy', 'class Plain { var n: int constructor() { n := 42; } }\nmethod Main() { print "ordinary\\n"; }\n')
    # Reuse source/output paths so source-location comments cannot mask the exclusion.
    _, ordinary, _ = run('ordinary', [plain], command='translate go', recursive=False, module_mode=False, extra=['--include-runtime'])
    root = ordinary / 'program-go'
    before = {str(p.relative_to(root)): p.read_bytes() for p in root.rglob('*.go')}
    assert before and any(b'type Plain struct' in s for s in before.values())
    args = ['dotnet', dll, 'translate', 'go', plain, *flags, '--no-verify', '--include-runtime', '--output', ordinary / 'program']
    rc, text = invoke(args)
    assert rc == 0, text
    after = {str(p.relative_to(root)): p.read_bytes() for p in root.rglob('*.go')}
    assert before == after and not any(root.rglob('go.mod')), 'GOPATH exclusion changed'
    tests = write('tests.dfy', '''module A { import B method {:test} Good() { print B.Value(), "\\n"; } }
module B { import A function Value(): int { 42 } }
''')
    actual, _, calls = run('test', [tests], command='test')
    assert calls and calls[-1]['args'][0] == 'run' and '42' in runtime(actual), actual
    plain_tests = write('plain-tests.dfy', 'method {:test} Good() { print "executed\\n"; }\n')
    for command, input_file in [('run', plain), ('build', plain), ('test', plain_tests)]:
        errors, excluded, calls = run('module-excluded-' + command, [input_file], command=command,
                                      recursive=False, expected=3)
        assert 'Go module execution requires --recursive-modules' in errors and not calls, errors
        root = excluded / 'program-go'
        assert not (root / 'go.mod').exists(), excluded
        assert '"dafny"' in (root / 'System_/System_.go').read_text(), excluded

    # External runtime versions and dependency directives belong to the caller.
    _, external, _ = run('external-translate', [plain], command='translate go', extra=['--include-runtime:false'])
    assert not (external / 'program-go/go.mod').exists(), external
    assert any('github.com/dafny-lang/DafnyRuntimeGo/v4/' in p.read_text()
               for p in (external / 'program-go').rglob('*.go')), external
    managed = 'module example.test/launcher\n\ngo 1.21\n\nrequire github.com/dafny-lang/DafnyRuntimeGo/v4 v4.11.0\n'
    _, external, _ = run('managed-manifest', [plain], command='translate go',
                         extra=['--include-runtime:false'], manifest=managed)
    assert (external / 'program-go/go.mod').read_text() == managed, 'user manifest overwritten'

    # Module standard-library linkage remains outside this launcher's admission.
    for command in ['run', 'build', 'test']:
        errors, _, calls = run('stdlib-' + command, [tests if command == 'test' else plain], command=command,
                               standard_libraries=True, expected=3)
        assert 'Go module execution does not support --standard-libraries' in errors and not calls, errors
    reference, _, _ = run('stdlib-cs', [plain], target='cs', standard_libraries=True)
    actual, _, _ = run('stdlib-gopath', [plain], module_mode=False, standard_libraries=True)
    assert runtime(actual) == runtime(reference) == 'ordinary', (actual, reference)
    _, translated, _ = run('stdlib-translate', [plain], command='translate go', standard_libraries=True,
                           extra=['--include-runtime', '--allow-warnings'])
    assert '"Std_Wrappers"' in (translated / 'program-go/Std_Concurrent/Std_Concurrent.go').read_text(), translated
    wrong = write('wrong.dfy', source + '\nmethod Wrong() { assert A.Start == 11; }\nmethod Live() { var n := A.Count(3); assert false; }\n')
    errors, _, _ = run('false', [wrong], command='verify', expected=4, verify=True)
    assert errors.count('assertion might not hold') == 2, errors
    write('controls.json', json.dumps({'commands': commands}) + '\n')
    print('Go module build/run and embedded runtime match independent C#')
    print('Native failures, archive, exclusion and reachable-false controls pass')


if __name__ == '__main__':
    main()
