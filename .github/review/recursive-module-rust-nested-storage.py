#!/usr/bin/env python3
"""A nested native owner must not prune a path-factored parent import."""
from pathlib import Path
import os
import re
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
    os.environ['CARGO_BUILD_JOBS'] = '3'
    flags = ['--type-system-refresh', '--member-invariants', '--recursive-modules',
             '--general-traits=legacy', '--allow-external-contracts', '--enforce-determinism',
             '--cores', '2', '--solver-path', str(solver), '--resource-limit', '1000000',
             '--verification-time-limit', '30', '--show-snippets:false']

    def run(label, command, source, extra=(), expected=0):
        child = subprocess.Popen(['dotnet', str(dll), command, str(source), *flags, *map(str, extra)],
                                 cwd=directory, text=True, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, start_new_session=True)
        try:
            output, _ = child.communicate(timeout=180)
        finally:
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
        (directory / (label + '.log')).write_text(output)
        assert child.returncode == expected, f'{label}: exit {child.returncode}; see {label}.log'
        assert not re.search(r'out of resource|timed out|inconclusive|unhandled exception', output, re.I)
        return output

    source = fixture.read_text()
    # Native module metadata still needs its namespace, but only NativeOwners
    # provides the class. The generated parent B reads the nested class through
    # a separately factored import, which must survive self-import pruning.
    native = directory / 'nested_native.rs'
    native.write_text((fixture.parent / 'Inputs/issue466_rust_foreign_storage.rs').read_text() +
                      '\npub mod B { pub mod Inner {} }\n')
    oracle = directory / 'oracle.dfy'
    oracle_source = re.sub(r'\{:extern(?: "[^"]*")*\}', '', source)
    oracle_source = oracle_source.replace('{:rust_trait_storage}', '').replace(
        'constructor  (v: T) ensures value == v',
        'constructor (v: T) ensures value == v { value := v; }')
    oracle.write_text(oracle_source)
    expected = '11 4\n'
    output = run('oracle-cs', 'run', oracle, ['--target', 'cs', '--output', directory / 'oracle-cs'])
    assert output.endswith(expected), 'independent constructor/field oracle was not reached'
    output = run('nested-rs', 'run', fixture, ['--target', 'rs', '--no-verify',
                 '--input', native, '--output', directory / 'nested-rs'])
    assert output.endswith(expected), 'nested storage changed the parent read or field write'
    emitted = (directory / 'nested-rs-rust/src/nested_rs.rs').read_text()
    parent = re.search(r'^pub mod B \{(.*?)^    pub mod Inner \{', emitted, re.M | re.S)
    assert parent and 'pub use crate::B::Inner::NativeStore;' in parent[1], 'parent import was pruned'
    negative = directory / 'negative.dfy'
    negative.write_text(source + '''
module Controls {
  import Peer import Parent
  method Wrong() {
    var store := new Peer.Store<int>(7);
    assert Parent.Read(store) == 8;
  }
  method Live() {
    var store := new Peer.Store<int>(7);
    assert Parent.Read(store) == 7;
    assert false;
  }
}
''')
    for axioms in [False, True]:
        output = run('negative-' + str(axioms), 'verify', negative,
                     ['--additional-axioms=' + str(axioms).lower()], 4)
        assert output.count('assertion might not hold') == 2, output
    print('Nested native storage preserves the parent import and runtime values')
    print('Wrong-value and reachable-false controls fail in both axiom modes')


if __name__ == '__main__':
    main()
