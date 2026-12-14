#!/usr/bin/env python3
"""Mutation run for the experimental B3 backend (docs/dev/b3/backend.md).

Each mutation changes one site of the lowering, the verdict, the selection, the option checks or the
backend switch; rebuilds the driver; and runs the backend's tests (B3BackendTests end to end, and
B3LoweringTests on Boogie programs). A failing test kills the mutation; a build failure makes it
invalid. Every file is restored after each mutation, and the restored tree must pass.

    Z3=Binaries/z3/bin/z3-5.1.0 python3 Scripts/b3-backend-mutations.py [name ...]

Set B3_MUTATION_WRAPPER to a command prefix (for example a memory guard) to run each build and test
under it.
"""
import os
import shlex
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WRAPPER = shlex.split(os.environ.get('B3_MUTATION_WRAPPER', ''))
FLAGS = ['-p:UseSharedCompilation=false', '-nodeReuse:false', '-p:NuGetAudit=false']
L = 'Source/DafnyDriver/B3/B3Lowering.cs'
B = 'Source/DafnyDriver/B3/B3VerificationBackend.cs'
M = [
  ('check-becomes-assume', L, 'Line($"check {lowered}");', 'Line($"assume {lowered}");'),
  ('unlowerable-site-silent', L, 'TargetUnsupported = "its condition is outside the supported fragment";', ''),
  ('early-return-skips-ensures', L, '            Return(returnCmd);\n            Line("return");', '            Line("return");'),
  ('fall-off-skips-ensures', L, '        Return(owner.fallOffReturn);', ''),
  ('free-ensures-checked', L, '        if (!ensures.Free) {\n          Site(B3ObligationKind.Postcondition',
   '        if (true) {\n          Site(B3ObligationKind.Postcondition'),
  ('requires-not-assumed', L, 'foreach (var requires in procedure.Requires) { Assume(requires.Condition, procedureEnvironment); }', ''),
  ('call-requires-unchecked', L, '        if (!requires.Free) {\n          Site(B3ObligationKind.Precondition',
   '        if (false) {\n          Site(B3ObligationKind.Precondition'),
  ('call-outs-kept', L, '          Line($"reinit {name}");\n          environment[callee.OutParams[i]] = name;',
   '          environment[callee.OutParams[i]] = name;'),
  ('callee-where-dropped', L, '        if (formal.TypedIdent.WhereExpr is { } where) { Assume(where, environment); }', ''),
  ('havoc-keeps-value', L, '            Line($"reinit {variables[variable]}");', ''),
  ('unexpressed-value-kept', L, 'Line(value == null ? $"reinit {target}" : $"{target} := {value}");',
   'if (value != null) { Line($"{target} := {value}"); }'),
  ('guard-dropped', L, 'Line(guard == null ? "choose {" : $"if {guard} {{");', 'Line("choose {");'),
  ('else-dropped', L, '      var elseFalls = ifCmd.ElseIf != null ? If(ifCmd.ElseIf)\n        : ifCmd.ElseBlock == null || Statements(ifCmd.ElseBlock);',
   '      var elseFalls = true;'),
  ('identity-unproven', L, 'return call.Args.Count == 1 && symbols.Identities.Contains(function) &&',
   'return call.Args.Count == 1 &&'),
  ('identity-any-axiom', L, 'axioms.Any(axiom => StatesIdentity(axiom.Expr, function))',
   'axioms.Any(axiom => axiom.Expr.ToString().Contains(function.Name))'),
  ('identity-never', L, 'return call.Args.Count == 1 && symbols.Identities.Contains(function) &&', 'return false &&'),
  ('unsupported-impl-verified', B, '      if (Unsupported != null) { return VerificationOutcome.Unsupported; }', ''),
  ('undecided-obligation-ignored', B, 'if (Obligations.FirstOrDefault(o => o.Outcome != DafnyB3.Outcome.Proved) is { } first) {',
   'if (Obligations.FirstOrDefault(o => false) is { } first) {'),
  ('unknown-not-failure', B, 'outcome is DafnyB3.Outcome.Failed or DafnyB3.Outcome.Unknown;', 'outcome is DafnyB3.Outcome.Failed;'),
  ('worker-failure-proved', B, 'return new B3ObligationResult(obligation, Outcome.ToolError, $"the worker failed: {error.Message}");',
   'return new B3ObligationResult(obligation, Outcome.Proved, null);'),
  ('selection-ignores-filter', B, '((Bpl.ExecutionEngineOptions)options).UserWantsToCheckRoutine(implementation.VerboseName) &&', ''),
  ('missing-worker-accepted', B, 'if (options.Get(Worker) is not { Exists: true }) {', 'if (options.Get(Worker) is null) {'),
  ('logging-accepted', B, '      (options.Get(CommonOptionBag.VerificationLogFormat).Any(), "--log-format"),\n', ''),
  ('filter-position-accepted', B, '      (options.Get(VerifyCommand.FilterPosition) != null, "--filter-position"),\n', ''),
  ('b3-never-selected', 'Source/DafnyDriver/CliCompilation.cs', 'return DafnyB3.Backend.B3Options.Selected(options)', 'return false'),
]
TESTS = [('Source/DafnyB3.Test', 'B3BackendTests'), ('Source/DafnyDriver.Test', 'B3LoweringTests')]


def run(arguments):
  return subprocess.run(WRAPPER + arguments, cwd=ROOT, capture_output=True, text=True)


def build():
  return all(run(['dotnet', 'build', project, '-v', 'q'] + FLAGS).returncode == 0 for project, _ in TESTS)


def test():
  failed = []
  for project, name in TESTS:
    result = run(['dotnet', 'test', project, '--no-build'] + FLAGS +
                 ['--filter', f'FullyQualifiedName~{name}', '--', 'xUnit.MaxParallelThreads=3'])
    failed += [line.strip().split(' [')[0].replace('Failed ', '') for line in result.stdout.splitlines()
               if line.strip().startswith('Failed ') and '.' in line]
    if result.returncode != 0 and not failed:
      failed.append(f'{name}: exit {result.returncode}')
  return failed


def main():
  only = set(sys.argv[1:])
  results = []
  for name, relative, original, mutated in M:
    if only and name not in only:
      continue
    path = os.path.join(ROOT, relative)
    with open(path) as file:
      saved = file.read()
    if saved.count(original) != 1:
      results.append((name, 'SITE NOT FOUND EXACTLY ONCE'))
      print(name, results[-1][1], flush=True)
      continue
    try:
      with open(path, 'w') as file:
        file.write(saved.replace(original, mutated))
      if not build():
        verdict = 'INVALID (build)'
      else:
        failed = test()
        verdict = f'KILLED by {len(failed)}: ' + '; '.join(failed[:3]) if failed else 'SURVIVED'
    finally:
      with open(path, 'w') as file:
        file.write(saved)
    results.append((name, verdict))
    print(name, verdict, flush=True)
  assert build(), 'the restored tree does not build'
  failed = test()
  print('restored tree:', 'PASS' if not failed else f'FAIL {failed}')
  print('\nSUMMARY')
  for name, verdict in results:
    print(f'{name}: {verdict}')
  killed = sum(verdict.startswith('KILLED') for _, verdict in results)
  print(f'{killed} of {len(results)} killed')


if __name__ == '__main__':
  main()
