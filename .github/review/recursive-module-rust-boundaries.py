#!/usr/bin/env python3
"""Check group-specific Rust diagnostics without changing accepted class storage."""
from pathlib import Path
import subprocess
import sys


def main():
    dll, solver, fixture, directory = (Path(a).resolve() for a in sys.argv[1:])
    directory.mkdir(parents=True, exist_ok=True)
    flags = ['--type-system-refresh', '--member-invariants', '--recursive-modules',
             '--standard-libraries:false', '--general-traits=legacy', '--enforce-determinism',
             '--allow-external-contracts', '--cores', '2', '--solver-path', str(solver),
             '--resource-limit', '1000000', '--verification-time-limit', '30',
             '--show-snippets:false', '--use-basename-for-filename']

    def write(name, text):
        path = directory / name
        path.write_text(text)
        return path

    def run(label, command, sources, extra=(), expected=0):
        result = subprocess.run(['dotnet', str(dll), *command.split(), *map(str, sources),
                                 *flags, *map(str, extra)], cwd=directory, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=110)
        write(label + '.log', result.stdout)
        assert result.returncode == expected, f'{label}: exit {result.returncode}; see {label}.log'
        assert not any(word in result.stdout.lower() for word in
                       ['out of resource', 'timed out', 'unhandled exception']), label
        return result.stdout

    source = write('source.dfy', fixture.read_text())
    producer_text, client_text = fixture.read_text().split('module Client {', 1)
    producer = write('producer.dfy', producer_text)
    client = write('client.dfy', 'module Client {' + client_text)
    archive = directory / 'producer.doo'
    run('archive', 'build', [producer], ['--target', 'lib', '--output', archive])
    for variant, files, extras in [('source', [source], ['--verify-included-files']),
                                   ('archive', [client], ['--input', archive])]:
        outputs = []
        for target in ['cs', 'rs']:
            output = run(variant + '-' + target, 'run', files,
                extras + ['--target', target, '--output', directory / (variant + '-' + target)])
            assert output.endswith('6 7 42 17\n'), 'positive runtime control was not reached'
            outputs.append(output)
        assert outputs[0] == outputs[1], 'independently emitted runtimes differ'

    inputs = fixture.parent / 'Inputs'
    cases = []
    for name, suffix, message in [
        ('trait-storage', 'traits', 'foreign-owned storage or non-class implementations are not supported'),
        ('foreign-body', 'body', 'a foreign enclosing path is not supported'),
    ]:
        text = (inputs / ('git-issue-466-rust-imported-' + suffix + '.dfy')).read_text()
        text = text[:text.index('module Refined')]
        cases.append((name, text, message))
    cases.append(('constant-storage', cases[0][1].replace('var value: int', 'const value: int'),
                  'foreign-owned storage or non-class implementations are not supported'))
    text = (inputs / 'git-issue-466-rust-constructor-foreign-body.dfy').read_text()
    cases.append(('constructor-body', text[:text.index('module Refined')],
                  'a foreign enclosing path is not supported'))
    inherited = cases[0][1].replace('  trait Root { var value: int }',
                                   '  import opened Ancestor')
    inherited = 'module Ancestor { trait Root { var value: int } }\n' + inherited
    cases.append(('library-ancestor', inherited, 'foreign-owned storage or non-class implementations are not supported'))
    cases.append(('static-body', 'module A { import B\n'
        'function {:extern "Elsewhere", "Read"} Read(): int { 31 }\n'
        '}\nmodule B { import A }\n', 'a foreign enclosing path is not supported'))
    for label, text, message in cases:
        program = write(label + '.dfy', text)
        output = run(label, 'translate rs', [program], ['--no-verify', '--output', directory / label], 3)
        assert message in output and 'Unsupported Invalid Operation' not in output, label
        library = directory / (label + '.doo')
        if label == 'library-ancestor':
            certificate = run(label + '-archive', 'build', [program],
                              ['--target', 'lib', '--no-verify', '--output', library], 3)
            assert 'cannot build a library under --modular-termination' in certificate
            continue
        run(label + '-archive', 'build', [program], ['--target', 'lib', '--no-verify', '--output', library])
        imported = 'A' if label == 'static-body' else 'Base'
        use = write(label + '-use.dfy', 'module Use { import ' + imported + ' }\n')
        archived = run(label + '-from-archive', 'build', [use, library],
            ['--target', 'rs', '--no-verify', '--output', directory / (label + '-archived')], 3)
        assert message in archived, label
    metadata_client = write('metadata-client.dfy', 'module MetadataClient { method Main() { } }\n')
    run('library-metadata', 'translate rs', [metadata_client],
        ['--library', directory / 'trait-storage.doo', '--no-verify', '--output', directory / 'metadata'])
    skipped = write('skipped.dfy', cases[0][1].replace('trait Root', 'trait {:compile false} Root').replace(
        'trait Marker', 'trait {:compile false} Marker').replace('class {:extern "Native"}', 'class {:compile false} {:extern "Native"}'))
    run('skipped', 'translate rs', [skipped], ['--no-verify', '--output', directory / 'skipped'])
    ghost = write('ghost.dfy', cases[0][1].replace('var value: int', 'ghost var value: int'))
    run('ghost', 'translate rs', [ghost], ['--no-verify', '--output', directory / 'ghost'])
    off = run('option-off', 'verify', [source], ['--recursive-modules:false'], 2)
    assert 'cycle' in off
    negative = write('negative.dfy', producer_text + """module Negative {
  import A
  method Wrong() { var value := new A.Store(42); assert value.Value() == 43; }
  method Live() { var value := new A.Store(42); assert value.Value() == 42; assert false; }
}
""")
    for label, extra in [('plain', []), ('axioms', ['--additional-axioms'])]:
        errors = run('negative-' + label, 'verify', [negative], extra, 4)
        assert errors.count('Error: assertion might not hold') == 2 and '2 errors' in errors
    print('Rust group storage and foreign-body boundaries diagnosed before lowering.')
    print('Independent C# and Rust source/archive runtimes and 4 negative/vacuity assertions passed.')
    print('Direct, inherited, static, constructor, archive, ghost and option-off controls passed.')


if __name__ == '__main__':
    main()
