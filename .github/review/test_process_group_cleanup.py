"""Exercise cleanup guards without launching a compiler or signalling a process."""
import ast
import copy
import errno
from pathlib import Path
import signal
import subprocess
from types import SimpleNamespace
import unittest
from unittest.mock import Mock


HERE = Path(__file__).resolve().parent


def cleanup_sites():
    for path in sorted(HERE.glob('*.py')):
        if path.name.startswith('test_'):
            continue
        tree = ast.parse(path.read_text())
        parents = {child: node for node in ast.walk(tree)
                   for child in ast.iter_child_nodes(node)}
        for call in ast.walk(tree):
            if (isinstance(call, ast.Call)
                    and isinstance(call.func, ast.Attribute)
                    and isinstance(call.func.value, ast.Name)
                    and call.func.value.id == 'os' and call.func.attr == 'killpg'):
                yield path, call, parents[parents[call]]


class ProcessGroupCleanupTests(unittest.TestCase):
    def exercise_sites(self, error=None):
        sites = list(cleanup_sites())
        self.assertTrue(sites, 'no process-group cleanup sites found')
        for path, call, guard in sites:
            for sig in (signal.SIGTERM, signal.SIGKILL):
                with self.subTest(harness=path.name, line=call.lineno, signal=sig):
                    self.assertIsInstance(guard, ast.Try, 'unguarded cleanup kill')
                    # Execute the actual guard in isolation. A one-iteration loop
                    # also preserves handlers that break out of an escalation loop.
                    module = ast.Module(body=[ast.For(
                        target=ast.Name(id='_once', ctx=ast.Store()),
                        iter=ast.Tuple(elts=[ast.Constant(None)], ctx=ast.Load()),
                        body=[copy.deepcopy(guard)], orelse=[])], type_ignores=[])
                    kill = Mock(side_effect=error)
                    process = SimpleNamespace(pid=12345)
                    namespace = dict(os=SimpleNamespace(killpg=kill), signal=signal,
                                     child=process, process=process, proc=process,
                                     pgid=process.pid, sig=sig)
                    try:
                        exec(compile(ast.fix_missing_locations(module), path.name, 'exec'), namespace)
                    except (PermissionError, ProcessLookupError) as raised:
                        self.fail(f'cleanup propagated {type(raised).__name__}')
                    expected_signal = eval(compile(ast.Expression(call.args[1]), path.name, 'eval'), namespace)
                    kill.assert_called_once_with(process.pid, expected_signal)

    def test_permission_error_is_ignored_at_every_cleanup_site(self):
        self.exercise_sites(PermissionError(errno.EPERM, 'Operation not permitted'))

    def test_process_lookup_error_is_ignored_at_every_cleanup_site(self):
        self.exercise_sites(ProcessLookupError(errno.ESRCH, 'No such process'))

    def test_successful_cleanup_still_sends_the_signal(self):
        self.exercise_sites()

    def test_other_os_errors_are_not_suppressed(self):
        # Test each guard independently so one passing site cannot hide another.
        for path, call, guard in cleanup_sites():
            with self.subTest(harness=path.name, line=call.lineno):
                module = ast.Module(body=[ast.For(
                    target=ast.Name(id='_once', ctx=ast.Store()),
                    iter=ast.Tuple(elts=[ast.Constant(None)], ctx=ast.Load()),
                    body=[copy.deepcopy(guard)], orelse=[])], type_ignores=[])
                process = SimpleNamespace(pid=12345)
                error = OSError(errno.EIO, 'I/O error')
                namespace = dict(os=SimpleNamespace(killpg=Mock(side_effect=error)),
                                 signal=signal, child=process, process=process,
                                 proc=process, pgid=process.pid, sig=signal.SIGTERM)
                with self.assertRaises(OSError) as raised:
                    exec(compile(ast.fix_missing_locations(module), path.name, 'exec'), namespace)
                self.assertIs(raised.exception, error)

    def test_foreign_storage_invoke_preserves_result_and_timeout(self):
        path = HERE / 'recursive-module-rust-foreign-storage.py'
        tree = ast.parse(path.read_text())
        invoke = next(node for node in ast.walk(tree)
                      if isinstance(node, ast.FunctionDef) and node.name == 'invoke')
        module = ast.Module(body=[invoke], type_ignores=[])
        for error_type in (PermissionError, ProcessLookupError):
            for escalation in (False, True):
                for timed_out in (False, True):
                    with self.subTest(error=error_type.__name__, escalation=escalation,
                                      timed_out=timed_out):
                        child = Mock(pid=12345, returncode=0)
                        timeout = subprocess.TimeoutExpired(['command'], 180)
                        if timed_out:
                            child.communicate.side_effect = timeout
                        else:
                            child.communicate.return_value = ('output', None)
                        if escalation:
                            child.wait.side_effect = [subprocess.TimeoutExpired(['command'], 3), 0]
                        kill = Mock(side_effect=[None, error_type()] if escalation else error_type())
                        popen = Mock(return_value=child)
                        namespace = dict(directory='.', os=SimpleNamespace(killpg=kill),
                                         signal=signal, subprocess=SimpleNamespace(
                                             Popen=popen, PIPE=subprocess.PIPE,
                                             STDOUT=subprocess.STDOUT,
                                             TimeoutExpired=subprocess.TimeoutExpired))
                        exec(compile(module, path.name, 'exec'), namespace)
                        if timed_out:
                            with self.assertRaises(subprocess.TimeoutExpired) as raised:
                                namespace['invoke'](['command'])
                            self.assertIs(raised.exception, timeout)
                        else:
                            self.assertEqual(namespace['invoke'](['command']), (0, 'output'))
                        child.communicate.assert_called_once_with(timeout=180)
                        self.assertEqual(child.wait.call_args_list[0].kwargs, {'timeout': 3})
                        self.assertEqual(kill.call_args_list[0].args, (12345, signal.SIGTERM))
                        if escalation:
                            self.assertEqual(kill.call_args_list[1].args, (12345, signal.SIGKILL))
                            self.assertEqual(child.wait.call_args_list[1].kwargs, {})


if __name__ == '__main__':
    unittest.main()
