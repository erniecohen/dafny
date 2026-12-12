#!/usr/bin/env python3
"""Check real Python exports during recursive-group class initialization."""
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys


def main():
    dll, solver, fixture, directory = (Path(a).resolve() for a in sys.argv[1:])
    directory.mkdir(parents=True, exist_ok=True)
    commands = 0
    flags = ['--type-system-refresh', '--member-invariants', '--recursive-modules',
             '--standard-libraries:false', '--general-traits=legacy', '--cores', '2',
             '--solver-path', str(solver), '--resource-limit', '200000',
             '--verification-time-limit', '60']

    def write(name, text):
        path = directory / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    def invoke(label, args, expected=0, env=None):
        process = subprocess.Popen(list(map(str, args)), env=env, text=True,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                   start_new_session=True)
        try:
            output, _ = process.communicate(timeout=600)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(process.pid, signal.SIGTERM)
            except (ProcessLookupError, PermissionError):
                pass
            try:
                process.communicate(timeout=5)
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except (ProcessLookupError, PermissionError):
                    pass
                process.communicate()
            raise
        write(label + '.log', output)
        assert process.returncode == expected, (label, process.returncode, output)
        assert not any(word in output.lower() for word in
                       ['out of resource', 'timed out', 'time out', 'warning:']), (label, output)
        return output

    def run(label, command, sources, extra=(), expected=0):
        nonlocal commands
        commands += 1
        return invoke(label, ['dotnet', dll, *command, *sources, *flags, *extra], expected)

    producer_text, client_text = fixture.read_text().split('// CLIENT\n')
    producer = write('producer.dfy', producer_text)
    client = write('client.dfy', client_text)
    source = write('source.dfy', 'include "producer.dfy"\ninclude "client.dfy"\n')
    native_text = '''# Module: Foreign
from importlib import import_module
_prefix = __name__[:-len('Foreign')]
_peer = import_module(_prefix + 'Peer')
_companion = _peer.default__
_snapshot = _companion.Seed()
assert _snapshot == 41
_created = []
class Marker:
    def __init_subclass__(cls):
        assert cls.__bases__ == (Marker,)
        assert callable(cls.Value)
        _created.append(cls)
class default__:
    @staticmethod
    def Snapshot(): return _snapshot
    @staticmethod
    def Audit():
        _refined = import_module(_prefix + 'RefinedPeer')
        assert _companion is _peer.default__ and _refined.default__.Extra() == 43
        assert _created == [_peer.Ready, _refined.Ready]
        assert _peer.Ready is not _refined.Ready
        assert _peer.Ready.__bases__ == _refined.Ready.__bases__ == (Marker,)
        for cls in (_peer.Ready, _refined.Ready, _peer.Tree_Leaf):
            assert getattr(import_module(cls.__module__), cls.__name__) is cls
        try:
            _peer.NoSuchExport
        except AttributeError:
            pass
        else:
            raise AssertionError('missing export did not fail')
        return True
'''
    native = write('Foreign.py', native_text)
    expected_output = '42 42 42 43 7 true true\n'
    for label, options in [('plain', ['--optimize-erasable-datatype-wrapper:false']), ('erased', [])]:
        for target, inputs in [('cs', []), ('py', ['--input', native])]:
            output = run(label + '-' + target, ['run'], [source],
                         ['--target', target, '--verify-included-files', *options, *inputs,
                          '--output', directory / (label + '-' + target)])
            assert output.endswith('\n' + expected_output), (label, target, output)
    scheduled = run('scheduled', ['run'], [source], ['--target', 'py', '--input', native,
        '--verify-included-files', '--resolution-threads', '3', '--additional-axioms',
        '--output', directory / 'scheduled'])
    assert scheduled.endswith('\n' + expected_output), scheduled

    # Public type names must not capture the wrapper's Python built-in operations.
    # Reenter another wrapper whose classes are not ready, rather than only the
    # wrapper that started initialization. Its completed companion must work too.
    other = '''
module Empty {
  import Native
  lemma Touch() { }
}
module Other {
  import Native
  import Peer
  function Seed(): int { Peer.Seed() }
  class NotReady extends Native.Marker {
    constructor () { }
    function Value(): int { Peer.Seed() + 1 }
  }
}
'''
    shadow = write('shadow.dfy', (producer_text + other + client_text).replace('module Peer {',
        'module Peer { class getattr {} class vars {} class AttributeError {} class builtins {}').replace(
        '  import Peer\n', '  import Peer\n  import Other\n  import Empty\n', 1))
    shadow_native = write('shadow-Foreign.py', native_text.replace(
        '_companion = _peer.default__',
        "_other_module = import_module(_prefix + 'Other')\nassert _other_module.default__.Seed() == 41\n_companion = _peer.default__").replace(
        'assert _created == [_peer.Ready, _refined.Ready]',
        "assert _created == [_other_module.NotReady, _peer.Ready, _refined.Ready]\n"
        "        assert _other_module.__dict__['NotReady'] is _other_module.NotReady\n"
        "        assert _peer.__dict__['AttributeError'] is _peer.AttributeError"))
    for target, inputs in [('cs', []), ('py', ['--input', shadow_native])]:
        output = run('shadow-' + target, ['run'], [shadow], ['--target', target, *inputs,
            '--output', directory / ('shadow-' + target)])
        assert output.endswith('\n' + expected_output), (target, output)

    archive = directory / 'producer.doo'
    errors = run('archive-certificate', ['build'], [producer], ['--target', 'lib', '--output', archive], 3)
    assert 'whose implementation is not verified' in errors, errors
    # Preserve library admission: an arbitrary foreign trait implementation cannot
    # receive a termination certificate. The concrete variant qualifies linkage.
    archive_producer = write('archive-producer.dfy', producer_text.replace(' extends Native.Marker', ''))
    archive_client = write('archive-client.dfy', client_text.replace('var view: Native.Marker', 'var view'))
    archive_native = write('archive-Foreign.py', native_text.replace(
        'assert _created == [_peer.Ready, _refined.Ready]', 'assert _created == []').replace(
        '        assert _peer.Ready.__bases__ == _refined.Ready.__bases__ == (Marker,)\n', ''))
    run('archive', ['build'], [archive_producer], ['--target', 'lib', '--output', archive])
    for target, inputs in [('cs', []), ('py', ['--input', archive_native])]:
        output = run('archive-' + target, ['run'], [archive_client], ['--target', target, '--input', archive,
            *inputs, '--output', directory / ('archive-' + target)])
        assert output.endswith('\n' + expected_output), (target, output)

    env = os.environ.copy()
    env['PYTHONPATH'] = str(directory / 'link')
    direct = directory / 'direct'
    run('direct-package', ['translate', 'py'], [source], ['--no-verify', '--include-runtime',
        '--python-module-name', 'Direct.Bundle', '--output', direct])
    direct_owner = directory / 'link/Direct/Bundle'
    direct_owner.parent.mkdir(parents=True, exist_ok=True)
    if direct_owner.exists():
        shutil.rmtree(direct_owner)
    shutil.move(str(direct) + '-py', direct_owner)
    shutil.copyfile(native, direct_owner / 'Foreign.py')
    output = invoke('direct-runtime', [sys.executable, direct_owner / '__main__.py'], env=env)
    assert output == expected_output, output

    packaged = directory / 'packaged'
    run('package', ['translate', 'py'], [archive_producer], ['--no-verify', '--include-runtime',
        '--python-module-name', 'Producer.Bundle', '--output', packaged])
    owner = directory / 'link/Producer/Bundle'
    owner.parent.mkdir(parents=True, exist_ok=True)
    if owner.exists():
        shutil.rmtree(owner)
    shutil.move(str(packaged) + '-py', owner)
    shutil.copyfile(archive_native, owner / 'Foreign.py')
    consumer = directory / 'consumer'
    run('consumer', ['translate', 'py'], [archive_client], ['--no-verify', '--include-runtime',
        '--library', archive, '--translation-record', owner / 'packaged-py.dtr',
        '--python-module-name', 'Consumer.Bundle', '--output', consumer])
    installed = directory / 'link/Consumer/Bundle'
    installed.parent.mkdir(parents=True, exist_ok=True)
    if installed.exists():
        shutil.rmtree(installed)
    shutil.move(str(consumer) + '-py', installed)
    output = invoke('consumer-runtime', [sys.executable, installed / '__main__.py'], env=env)
    assert output == expected_output, output

    negative = write('negative.dfy', producer_text + '''
module Controls {
  import Peer
  import RefinedPeer
  method Wrong() { var x := new Peer.Ready(); assert x.Value() == 43; }
  method Live() { var x := new Peer.Ready(); assert x.Value() == 42; assert false; }
  method WrongRefined() { var x := new RefinedPeer.Ready(); assert x.Value() == 43; }
  method LiveRefined() { var x := new RefinedPeer.Ready(); assert x.Value() == 42; assert false; }
}
''')
    for label, options in [('plain', []), ('axioms', ['--additional-axioms'])]:
        output = run('negative-' + label, ['verify'], [negative], options, 4)
        assert output.count('Error: assertion might not hold') == 4, output
    off = run('option-off', ['verify'], [source], ['--recursive-modules:false'], 2)
    assert 'cycle' in off, off

    # A real class-definition cycle still cannot return an unfinished class.
    unready = write('unready.py', native_text.replace('_companion = _peer.default__',
                                                     '''try:
    _unready = _peer.Ready
except AttributeError as error:
    assert _peer.__name__ == 'Peer' and 'Ready' not in vars(_peer), error
    assert _peer.__spec__._initializing, error
    assert _peer.default__.Seed() == 41, error
    raise RuntimeError('checked early callback before Peer.Ready export') from error
_companion = _peer.default__'''))
    run('unready', ['translate', 'py'], [source], ['--no-verify', '--include-runtime',
        '--output', directory / 'unready'])
    shutil.copyfile(unready, directory / 'unready-py/Foreign.py')
    output = invoke('unready-runtime', [sys.executable, directory / 'unready-py'], 1)
    assert 'RuntimeError: checked early callback before Peer.Ready export' in output, output
    assert 'Python recursive-group initialization needs an unfinished generated declaration: Ready; foreign initialization must defer this callback' in output, output
    print('Completed Python exports retain class, constructor and companion identities during native initialization.')
    print('Independent C# source, archive and separate-package runtime comparisons passed.')
    print('8 negative/vacuity assertions, unfinished-class, missing-export and option-off controls passed.')
    print(f'Dafny commands checked: {commands}.')


if __name__ == '__main__':
    main()
