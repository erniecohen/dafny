#!/usr/bin/env python3
"""Qualify explicit native owners of recursive-group JavaScript static fields."""
from pathlib import Path
import json
import subprocess
import sys


def main():
    dll, solver, fixture, directory = (Path(a).resolve() for a in sys.argv[1:])
    directory.mkdir(parents=True, exist_ok=True)
    inputs = fixture.parent / 'Inputs'

    def write(name, text):
        path = directory / name
        path.write_text(text)
        return path

    def run(label, command, files, flags=(), expected=0, recursive=True):
        args = ['dotnet', str(dll), command]
        if command == 'translate':
            args.append('js')
        args += ['--type-system-refresh', '--member-invariants', '--allow-external-contracts',
                 '--standard-libraries:false', '--show-snippets:false', '--use-basename-for-filename',
                 ]
        if command != 'resolve':
            args += ['--solver-path', str(solver)]
            args += ['--cores', '2', '--verification-time-limit', '30', '--resource-limit', '16000000']
        if recursive:
            args.append('--recursive-modules')
        result = subprocess.run(args + list(map(str, files)) + list(map(str, flags)), cwd=directory,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=110)
        (directory / (label + '.log')).write_text(result.stdout)
        assert result.returncode == expected, f'{label}: exit {result.returncode}; see {label}.log'
        assert not any(s in result.stdout.lower() for s in ['out of resource', 'timed out', 'time out'])
        return result.stdout

    text = fixture.read_text().replace('"Inputs/git-issue-466-stage7-library.dfy"',
                                       json.dumps(str(inputs / 'git-issue-466-stage7-library.dfy')))
    source = write('source.dfy', text)
    native_js = write('native.js', (inputs / 'git-issue-466-js-static-fields.js').read_text())
    native_cs = write('native.cs', (inputs / 'git-issue-466-js-static-fields.cs').read_text())
    flags = ['--verify-included-files', '--main-method', 'Checks.Main']
    plain = ['--optimize-erasable-datatype-wrapper:false']
    oracle = run('source-cs', 'run', [source], flags + plain +
                 ['--target', 'cs', '--input', native_cs, '--output', directory / 'cs'])
    output = '6 7 8\n10 9 8 7\n42\n2\n4 3\n37 53 53 53\n0 9\ntrue 0\n53 67\n'
    assert oracle.endswith(output), 'reference runtime did not reach every positive control'
    for label, extra in [('plain', plain), ('scheduled', plain + ['--additional-axioms', '--resolution-threads', '3']),
                         ('erased', [])]:
        actual = run('source-js-' + label, 'run', [source], flags + extra +
                     ['--target', 'js', '--input', native_js, '--output', directory / ('js-' + label)])
        assert actual == oracle, f'{label}: independent runtimes differ'

    producer_text, client_text = text.split('// CLIENT\n', 1)
    producer, client = write('producer.dfy', producer_text), write('client.dfy', client_text)
    archive = directory / 'producer.doo'
    # Cross-module trait certificates still reject unverified extern contracts.
    # Retain that boundary; archive the otherwise identical concrete-class case.
    rejected = run('archive-trait-contract', 'build', [producer], plain +
                   ['--verify-included-files', '-t:lib', '--output', archive], 3)
    assert 'cannot build a library under --modular-termination' in rejected
    library = (inputs / 'git-issue-466-stage7-library.dfy').read_text()
    library = library.replace('class Implementation extends A.Counter', 'class Implementation')
    producer_text = producer_text.replace('include ' + json.dumps(str(inputs / 'git-issue-466-stage7-library.dfy')), library)
    client_text = client_text.replace('var counter: A.Counter :=', 'var counter :=')
    producer.write_text(producer_text)
    client.write_text(client_text)
    run('archive', 'build', [producer], plain + ['--verify-included-files', '-t:lib', '--output', archive])
    archived = []
    for target, foreign in [('cs', native_cs), ('js', native_js)]:
        actual = run('archive-' + target, 'run', [client], flags + plain +
            ['--target', target, '--input', archive, '--input', foreign,
             '--output', directory / ('archive-' + target)])
        assert actual.endswith(output), f'{target}: archive runtime output changed'
        archived.append(actual)
    assert archived[0] == archived[1], 'archive runtimes differ'
    emitted_producer, emitted_client = directory / 'producer.js', directory / 'client.js'
    run('translate-producer', 'translate', [producer], plain +
        ['--no-verify', '--include-runtime', '--output', emitted_producer])
    run('translate-client', 'translate', [client], plain +
        ['--no-verify', '--include-runtime:false', '--library', archive, '--output', emitted_client])
    link = write('link.js', '''const fs = require('fs');
const files = process.argv.slice(2).map(file => fs.readFileSync(file, 'utf8'));
const program = files.slice(0, 2).join('\\n') + '\\n{\\n' + files.slice(2).join('\\n') + '\\n}';
new Function('require', '"use strict";\\n' + program)(require);
''')
    result = subprocess.run(['node', str(link), str(native_js), str(emitted_producer), str(emitted_client)],
        cwd=directory, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=110)
    (directory / 'link.log').write_text(result.stdout)
    assert result.returncode == 0 and result.stdout == output, 'separate producer/client linkage changed'
    emitted = emitted_producer.read_text() + emitted_client.read_text()
    for owner in ['NativeOwner.Values', 'OtherOwner.Values', 'NativeOwner.Generic']:
        assert owner in emitted, f'explicit owner {owner} was lost'

    negative = write('negative.dfy', 'include "source.dfy"\n' + '''module Negative {
  import StaticA import StaticB import StaticRefined import StaticFinal
  method WrongModule() { assert StaticA.First != StaticA.First; }
  method WrongClass() { assert StaticB.Holder.Read() != StaticB.Holder.Second; }
  method LiveClass() { assert StaticB.Holder.Read() == StaticB.Holder.Second; assert false; }
  method LiveRefinement() { assert StaticFinal.Holder.Read() == StaticFinal.Holder.Second; assert false; }
}
''')
    for label, extra in [('plain', []), ('axioms', ['--additional-axioms'])]:
        errors = run('negative-' + label, 'verify', [negative], extra, 4)
        assert errors.count('Error: assertion might not hold') == 4 and '4 errors' in errors, errors
    for label, member, message in [
        ('trait', 'trait StaticTrait { static const {:extern "NativeOwner.Values", "second"} Value: int }',
         'qualified extern static fields on traits'),
        ('constructor', 'class {:extern "NativeOwner.Types", "Imported"} Bad { constructor {:extern "NativeOwner.Types", "Init"} () }',
         'constructor qualifiers on their type owner'),
    ]:
        invalid = write('invalid-' + label + '.dfy', text.replace('module StaticB {', 'module StaticB {\n' + member))
        errors = run('invalid-' + label, 'translate', [invalid], ['--no-verify'], 3)
        assert message in errors, errors
    errors = run('option-off', 'resolve', [source], recursive=False, expected=2)
    assert 'cycle' in errors, errors
    print('Qualified JavaScript static fields: runtime, archive, linkage and rejection controls passed.')


if __name__ == '__main__':
    main()
