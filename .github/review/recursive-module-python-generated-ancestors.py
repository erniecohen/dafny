#!/usr/bin/env python3
"""Qualify checked generated ancestor DAG exports before recursive-group foreign imports."""
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys


def main():
    dll, solver, fixture, directory = (Path(a).resolve() for a in sys.argv[1:])
    directory.mkdir(parents=True, exist_ok=True)
    flags = ['--type-system-refresh', '--member-invariants', '--recursive-modules',
             '--standard-libraries:false', '--general-traits=legacy', '--cores', '2',
             '--solver-path', str(solver), '--resource-limit', '200000',
             '--verification-time-limit', '60']
    commands = 0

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

    native_text = '''# Module: Foreign
from importlib import import_module
_prefix = __name__[:-len('Foreign')]
_peer = import_module(_prefix + 'BReady')
_ready = _peer.ZReady
assert _ready().Value() == 42
_middle = import_module(_prefix + 'Middle')
_root = import_module(_prefix + 'Root')
assert _middle.ZLeft in _ready.__mro__
assert _middle.ZRight in _ready.__mro__
assert _root.ZRoot in _ready.__mro__
for _type in [_ready, _middle.ZLeft, _middle.ZRight, _root.ZRoot]:
    assert getattr(import_module(_type.__module__), _type.__name__) is _type
    assert type(_type) is type
    assert '__init_subclass__' not in vars(_type)

_other = import_module(_prefix + 'APeer')
assert 'ABlocked' not in vars(_other), 'foreign import was not early'
assert 'ZLate' not in vars(_peer), 'native ancestor was hoisted'
_created = []
_metacreated = []
class CheckMeta(type):
    def __new__(meta, name, bases, namespace):
        if name != 'Marker':
            assert _ready().Value() == 42
        result = super().__new__(meta, name, bases, namespace)
        if name != 'Marker': _metacreated.append(result)
        return result
class Marker(metaclass=CheckMeta):
    def __init_subclass__(cls):
        assert Marker in cls.__mro__
        assert callable(cls.Value)
        _created.append(cls)
class default__:
    @staticmethod
    def Snapshot(): return _ready().Value()
    @staticmethod
    def Audit():
        _other = import_module(_prefix + 'APeer')
        assert _ready is _peer.ZReady
        assert _created == [_other.ABlocked, _peer.ZLate]
        assert _metacreated == _created
        assert _other.ABlocked.__bases__ == (Marker,)
        assert getattr(import_module(_ready.__module__), _ready.__name__) is _ready
        assert _peer.__dict__['ZReady'] is _ready
        try:
            _peer.NoSuchExport
        except AttributeError as error:
            assert str(error) == 'NoSuchExport'
        else:
            raise AssertionError('unknown export did not fail')
        return True
'''
    native = write('Foreign.py', native_text)
    expected_output = '42 42 42 9 42 true\n'
    for mode, options in [('plain', ['--optimize-erasable-datatype-wrapper:false']),
                          ('erased', []),
                          ('scheduled', ['--resolution-threads', '3', '--additional-axioms'])]:
        outputs = []
        for target, inputs in [('cs', []), ('py', ['--input', native])]:
            label = 'source-' + target + ('' if mode == 'plain' else '-' + mode)
            output = run(label, ['run'], [fixture],
                         ['--target', target, *inputs, *options, '--output', directory / label])
            assert output.endswith('\n' + expected_output), (target, mode, output)
            outputs.append(output)
        assert outputs[0] == outputs[1], (mode, outputs)

    # The callback also works through package-qualified public wrappers.
    package = directory / 'package'
    run('package', ['translate', 'py'], [fixture], ['--no-verify', '--include-runtime',
        '--python-module-name', 'Checks.Bundle', '--output', package])
    installed = directory / 'link/Checks/Bundle'
    installed.parent.mkdir(parents=True, exist_ok=True)
    if installed.exists():
        shutil.rmtree(installed)
    shutil.move(str(package) + '-py', installed)
    shutil.copyfile(native, installed / 'Foreign.py')
    env = os.environ.copy()
    env['PYTHONPATH'] = str(directory / 'link')
    output = invoke('package-runtime', [sys.executable, installed / '__main__.py'], env=env)
    assert output == expected_output, output

    # Base lookup and class-creation hooks must still reject their own unfinished
    # declaration. Neither late module lookup nor a getter can manufacture it.
    diagnostic = ('Python recursive-group initialization needs an unfinished generated '
                  'declaration: ABlocked; foreign initialization must defer this callback')
    for label, old, new in [
        ('base-cycle', '_created = []',
         "_other = import_module(_prefix + 'APeer')\n_unfinished = _other.ABlocked\n_created = []"),
        ('late-cycle', '_created = []',
         "_unfinished = _peer.ZLate\n_created = []"),
        ('metaclass-cycle', "        if name != 'Marker':\n            assert _ready().Value() == 42",
         "        if name != 'Marker':\n            _unfinished = _other.ABlocked"),
        ('hook-cycle', '        _created.append(cls)',
         "        _other = import_module(_prefix + 'APeer')\n"
         "        assert _other.ABlocked is cls\n        _created.append(cls)"),
    ]:
        assert old in native_text
        shutil.copytree(directory / 'source-py-py', directory / label, dirs_exist_ok=True)
        write(label + '/Foreign.py', native_text.replace(old, new))
        output = invoke(label, [sys.executable, directory / label], 1)
        assert diagnostic.replace('ABlocked', 'ZLate' if label == 'late-cycle' else 'ABlocked') in output, (label, output)

    source = fixture.read_text()
    # The proof of hook-free ancestry is scoped to this generated group. Even a
    # currently generated acyclic ancestor is outside that checked boundary.
    outside = write('outside-group.dfy', source.replace(
        'module Root {\n  import BReady\n', 'module Root {\n'))
    output = run('outside-group', ['run'], [outside],
                 ['--target', 'py', '--input', native, '--output', directory / 'outside-group'], 3)
    assert diagnostic.replace('ABlocked', 'ZReady') in output, output
    negative = write('negative.dfy', source[:source.index('method Main()')] + '''
module Controls {
  import APeer
  import BReady
  method Wrong() { var x := new BReady.ZReady(); assert x.Value() == 43; }
  method Live() { var x := new BReady.ZReady(); assert x.Value() == 42; assert false; }
  method WrongGeneric() { var x := new BReady.Generic<int>(9); assert x.Value() == 43; }
  method LiveGeneric() { var x := new BReady.Generic<int>(9); assert x.Value() == 42; assert false; }
  method WrongNative() { var x := new APeer.ABlocked(); assert x.Value() == 43; }
  method WrongLate() { var x := new BReady.ZLate(); assert x.Value() == 43; }
  method LiveLate() { var x := new BReady.ZLate(); assert x.Value() == 42; assert false; }
  method LiveNative() { var x := new APeer.ABlocked(); assert x.Value() == 42; assert false; }
}
''')
    for label, options in [('plain', []), ('axioms', ['--additional-axioms'])]:
        output = run('negative-' + label, ['verify'], [negative], options, 4)
        assert output.count('Error: assertion might not hold') == 8, output
    off = run('option-off', ['verify'], [fixture], ['--recursive-modules:false'], 2)
    assert 'cycle' in off, off

    print('Generated Python ancestor DAG exports precede foreign initialization and retain real class identities.')
    print('Independent C# source and Python source/package runtimes agree.')
    print('16 negative/reachable-false assertions, 4 unfinished-class cycles, out-of-group-ancestor, missing-export and option-off controls passed.')
    print(f'Dafny commands checked: {commands}.')


if __name__ == '__main__':
    main()
