#!/usr/bin/env python3
"""Qualify native-constructor receiver-local fresh-array defaults without trusting extern contracts."""
from pathlib import Path
import json
import os
import signal
import shutil
import subprocess
import sys


def main():
    dll, solver, fixture, inputs, directory = (Path(a).resolve() for a in sys.argv[1:])
    directory.mkdir(parents=True, exist_ok=True)
    (directory / 'tmp').mkdir(exist_ok=True)
    os.environ.setdefault('TMPDIR', str(directory / 'tmp'))
    os.environ['MSBUILDDISABLENODEREUSE'] = '1'
    os.environ['UseSharedCompilation'] = 'false'
    commands = 0

    def write(name, text):
        path = directory / name
        path.write_text(text)
        return path

    def run(label, command, files, flags=(), expected=0):
        nonlocal commands
        args = ['dotnet', str(dll), *command.split(), '--type-system-refresh', '--member-invariants',
                '--recursive-modules', '--allow-external-contracts', '--standard-libraries:false', '--general-newtypes',
                '--use-basename-for-filename', '--show-snippets:false', '--solver-path', str(solver)]
        if command != 'resolve':
            args += ['--cores', '2', '--verification-time-limit', '30', '--resource-limit', '50e6']
        process = subprocess.Popen(args + list(map(str, files)) + list(map(str, flags)), cwd=directory,
                                   text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                   start_new_session=True)
        try:
            output, _ = process.communicate(timeout=180)
        finally:
            # Clean only this invocation's process group, including descendants
            # that keep its output pipes open after the launcher has exited.
            try:
                os.killpg(process.pid, signal.SIGTERM)
            except (ProcessLookupError, PermissionError):
                pass
            try:
                process.wait(timeout=3)
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except (ProcessLookupError, PermissionError):
                    pass
                process.wait()
        write(label + '.log', output)
        assert process.returncode == expected, f'{label}: exit {process.returncode}; see {label}.log'
        assert not any(s in output.lower() for s in ['out of resource', 'timed out', 'time out']), label
        commands += 1
        return output

    source = write('source.dfy', fixture.read_text())
    native_js = inputs / 'issue466_mutable_defaults.js'
    native_cs = inputs / 'issue466_mutable_defaults.cs'
    plain = ['--optimize-erasable-datatype-wrapper:false']
    expected = 'true true 0 17\ntrue 0 0\n23\n0 0\n'
    for label, flags in [('plain', plain), ('erased', []),
                         ('scheduled', plain + ['--additional-axioms', '--resolution-threads', '3'])]:
        # Compare the independently emitted C# initialization order, including a
        # second instance and a concrete refinement, rather than just contracts.
        cs = run('cs-' + label, 'run', [source], flags +
                 ['--target', 'cs', '--input', native_cs, '--output', directory / ('cs-' + label)])
        assert cs.endswith('\n' + expected), label
        js = run('js-' + label, 'run', [source], flags +
                 ['--target', 'js', '--input', native_js, '--output', directory / ('js-' + label)])
        assert js == cs, f'{label}: independent runtime outputs differ'

    qualified = write('qualified.dfy', fixture.read_text().replace(
        'class {:extern} Cell extends Storage',
        'class {:extern "NativePool", "Cell"} Cell extends Storage'))
    qualified_js = write('qualified.js', native_js.read_text() + '\nlet NativePool = {Cell: nativeFresh().Cell};\n')
    cs = run('qualified-cs', 'run', [qualified], plain +
             ['--target', 'cs', '--input', native_cs, '--output', directory / 'qualified-cs'])
    js = run('qualified-js', 'run', [qualified], plain +
             ['--target', 'js', '--input', qualified_js, '--output', directory / 'qualified-js'])
    assert js == cs and js.endswith('\n' + expected), 'qualified native base differs'
    required = write('required.dfy', fixture.read_text().replace(
        '"defaults"}', '"defaults", "./defaults.js"}').replace(
        '"RefinedFresh"}', '"RefinedFresh", "./RefinedFresh.js"}'))
    prelude = write('required.js', '{\n' + native_js.read_text() +
        '\nglobalThis.prototypeOwners = {defaults, RefinedFresh};\n}\n')
    for owner in ['defaults', 'RefinedFresh']:
        write(owner + '.js', 'module.exports = globalThis.prototypeOwners.' + owner + ';\n')
    js = run('required-js', 'run', [required], plain +
             ['--target', 'js', '--input', prelude, '--output', directory / 'required-js'])
    assert js == cs, 'required native owner differs'

    producer_text, client_text = fixture.read_text().split('// CLIENT\n')
    producer = write('producer.dfy', producer_text)
    consumer = write('client.dfy', client_text)
    archive = directory / 'group.doo'
    run('archive', 'build', [producer], plain + ['-t:lib', '--output', archive])
    cs = run('archive-cs', 'run', [consumer], plain +
             ['--target', 'cs', '--input', archive, '--input', native_cs, '--output', directory / 'archive-cs'])
    js = run('archive-js', 'run', [consumer], plain +
             ['--target', 'js', '--input', archive, '--input', native_js, '--output', directory / 'archive-js'])
    assert js == cs and js.endswith('\n' + expected), 'archive runtimes differ'
    emitted_producer = directory / 'producer.js'
    emitted_consumer = directory / 'consumer.js'
    run('producer', 'translate js', [producer], plain +
        ['--no-verify', '--include-runtime', '--output', emitted_producer])
    run('consumer', 'translate js', [consumer], plain +
        ['--no-verify', '--include-runtime:false', '--library', archive, '--output', emitted_consumer])
    link = subprocess.run(['node', str(inputs / 'git-issue-466-js-extern-link.js'), str(native_js),
                           str(emitted_producer), str(emitted_consumer)], cwd=directory, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
    write('link.log', link.stdout)
    assert link.returncode == 0 and link.stdout == expected, 'separate linkage differs'

    negative = write('negative.dfy', """include "producer.dfy"
module Negative {
  import A
  method WrongWrite() { var c := new A.Cell(true); assert c.Written[0] != 17; }
  method LiveWrite() { var c := new A.Cell(true); assert c.Written[0] == 17; assert false; }
  method WrongDefault() { var c := new A.Cell(false); assert c.Items.Length != 0; }
  method LiveDefault() { var c := new A.Cell(false); assert c.Items.Length == 0; assert false; }
  method WrongExplicit() { var c := new A.Cell.Explicit(); assert c.Written[0] != 23; }
  method LiveExplicit() { var c := new A.Cell.Explicit(); assert c.Written[0] == 23; assert false; }
  method WrongGeneric() { var c := new A.Generic<int>(); assert c.Data.Length != 0; }
  method LiveGeneric() { var c := new A.Generic<int>(); assert c.Data.Length == 0; assert false; }
}
""")
    for label, flags in [('plain', []), ('axioms', ['--additional-axioms'])]:
        errors = run('negative-' + label, 'verify', [negative], flags, 4)
        assert errors.count('Error: assertion might not hold') == 8 and '8 errors' in errors, errors

    for axioms in [False, True]:
        baseline = None
        cache = directory / ('cache-axioms' if axioms else 'cache-plain')
        # Each lit invocation has its own directory, but also allow a repeat in
        # the same directory without turning the cold control into a warm run.
        if cache.exists():
            shutil.rmtree(cache)
        for phase in ['fresh', 'cold', 'warm', 'audit']:
            label = ('axioms-' if axioms else 'plain-') + phase
            report = directory / (label + '.json')
            profile = directory / (label + '.jsonl')
            report.unlink(missing_ok=True)
            profile.unlink(missing_ok=True)
            flags = ['--resolution-cache:false'] if phase == 'fresh' else [
                '--cache-dir', cache, '--persistent-translation', '--translation-global-inputs']
            if phase == 'audit':
                flags += ['--resolution-cache-check', '--persistent-translation-audit']
            run(label, 'verify', [source], flags + ['--additional-axioms=' + str(axioms).lower(),
                '--boogie', '/normalizeDeclarationOrder:0', '--boogie', '/restartProver',
                '--log-format', 'json;LogFileName=' + str(report), '--pipeline-profile', profile])
            results = json.loads(report.read_text())['verificationResults']
            costs = sorted((r['name'], v['vcNum'], v['outcome'], v['resourceCount'])
                           for r in results for v in r['vcResults'])
            assert costs and all(row[2] == 'Valid' for row in costs), label
            if baseline is None:
                baseline = costs
            assert costs == baseline, label + ': verdict or resource count changed'
            events = [json.loads(line) for line in profile.read_text().splitlines()]
            if phase in ['cold', 'warm']:
                assert any(e.get('ev') == 'result-cache' and
                           (e['solverStarts'] > 0 if phase == 'cold' else e['solverStarts'] == 0)
                           for e in events), label + ': cache control was not exercised'
            if phase == 'warm':
                modules = [e for e in events if e.get('ev') == 'persistent-module']
                assert modules and all(e['hit'] == 'translation-key' for e in modules), label
            if phase == 'audit':
                assert any(e.get('ev') == 'persistent-translation' and e['auditChecks'] > 0 and
                           e['auditMismatches'] == 0 for e in events), label

    for label, field, declarations, diagnostic in [
            ('descriptor', 'T', '', 'per-instance type descriptor'),
            ('nested-array', 'B.Mutable', 'datatype Mutable = Mutable(data: array<int>)', 'mutable reference storage'),
            ('nonnull-witness', 'B.Selected', 'function {:extern "defaults", "NonNullWitness"} NonNullWitness(): array<int>\n'
             '  type Selected = x: array<int> | true witness NonNullWitness()', 'mutable reference storage'),
            ('witness', 'B.Shared', 'function {:extern "defaults", "ArrayWitness"} ArrayWitness(): array?<int>\n'
             '  type Shared = x: array?<int> | true witness ArrayWitness()', 'mutable reference storage'),
    ]:
        invalid = write('invalid-' + label + '.dfy', producer_text.replace(
            '    var Data: array<T>', '    var Data: array<T>\n    var Unsafe: ' + field).replace(
            'module B {', 'module B {\n  ' + declarations))
        errors = run('invalid-' + label, 'translate js', [invalid], ['--no-verify'], 3)
        assert 'require shareable prototype defaults' in errors and diagnostic in errors, errors
    codatatype = write('codatatype.dfy', producer_text.replace('module B {',
        'module B {\n  codatatype Stream = Cons(head: int, tail: Stream)'))
    errors = run('codatatype', 'resolve', [codatatype], [], 2)
    assert 'codatatype' in errors.lower(), errors
    off = run('option-off', 'resolve', [source], ['--recursive-modules:false'], 2)
    assert 'cycle' in off.lower(), off
    print('Receiver identity, prototype reads, reentrancy and native writes agree with independent C# runtimes.')
    print('Both wrapper modes, refinements, archive and separate-link initialization passed.')
    print('Fresh/cold/warm/audit verdicts and per-VC resources agree; warm hits are checked.')
    print('16 negative/vacuity assertions and 6 rejection controls passed.')
    print(f'Dafny commands checked: {commands}.')


if __name__ == '__main__':
    main()
