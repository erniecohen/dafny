#!/usr/bin/env python3
"""Mutation run for the experimental B3 backend (docs/dev/b3/backend.md).

Each mutation changes a backend or worker site, rebuilds its test project, and runs the tests for
that site. The general mutations run the Boogie lowering, end-to-end, and transport tests. The worker
stack mutations run the lit tests of issues 766 and 767. The native real and bitvector mutations run the
focused lowering or worker tests. A failing test kills the mutation, and a build
failure makes it invalid. Every file is restored after each mutation, and the restored tree must pass.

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
T = 'Source/DafnyDriver/B3/B3LambdaTemplates.cs'
B = 'Source/DafnyDriver/B3/B3VerificationBackend.cs'
CLI = 'Source/DafnyDriver/DafnyNewCli.cs'
CL = 'Source/DafnyDriver/CliCompilation.cs'
N = 'Source/DafnyDriver/B3/B3Names.cs'
A = 'Source/DafnyDriver/B3/B3Attributes.cs'
C = 'Source/DafnyDriver/B3/B3LoopCuts.cs'
V = 'Source/DafnyDriver/B3/B3BitVectors.cs'
H = 'Source/DafnyDriver/B3/B3Availability.cs'
R = 'Source/DafnyB3.Worker/B3Runner.cs'
D = 'ThirdParty/B3/src/'
WC = 'Source/DafnyB3.Protocol/WorkerClient.cs'
WP = 'Source/DafnyB3.Worker/Program.cs'
M = [
  ('worker-stack-thread-pool', R, 'run = DeepStack.RunAsync(() => Run(source, unit), StackBytes, cancellationToken);',
   'run = Task.Run(() => Run(source, unit), cancellationToken);'),
  ('worker-stack-small', R, 'StackBytes = 256 * 1024 * 1024;', 'StackBytes = 1024 * 1024;'),
  ('check-becomes-assume', L, 'Line($"check {lowered}");', 'Line($"assume {lowered}");'),
  ('unlowerable-site-silent', L, 'TargetUnsupported = $"its condition is outside the supported fragment: {why}";', ''),
  ('early-return-skips-ensures', L, '          Return(returnCmd);\n          Line("return");', '          Line("return");'),
  ('fall-off-skips-ensures', L, '        Return(owner.fallOffReturn);', ''),
  ('return-path-opening-brace', L, 'implicitReturns.Length == 1 ? implicitReturns[0] : null',
   'new ReturnCmd(implementation.StructuredStmts?.EndCurly ?? implementation.tok)'),
  ('return-path-markers-dropped', L, '        Line($"{Protocol.ReturnPathLabelPrefix}{index}: {{}}");', ''),
  ('return-path-first-token', B, 'Site = lowered.ReturnPaths[path]', 'Site = lowered.ReturnPaths[0]'),
  ('return-path-explicit-token-lost', L, '          Return(returnCmd);', '          Return(owner.fallOffReturn!);'),
  ('free-ensures-checked', L, '        if (!ensures.Free) {\n          Site(B3ObligationKind.Postcondition',
   '        if (true) {\n          Site(B3ObligationKind.Postcondition'),
  ('requires-not-assumed', L, 'foreach (var requires in procedure.Requires) { Assume(requires.Condition, procedureEnvironment, requires.Attributes); }', ''),
  ('call-requires-unchecked', L, '          } else {\n            Site(B3ObligationKind.Precondition',
   '          } else if (false) {\n            Site(B3ObligationKind.Precondition'),
  ('call-outs-kept', L, '          Line(outputs[i] is { } output ? $"{name} := {output}" : $"reinit {name}");', ''),
  ('callee-where-dropped', L, '        if (formal.TypedIdent.WhereExpr is { } where) { Assume(where, environment, formal.Attributes); }', ''),
  ('havoc-keeps-value', L, '            Line($"reinit {variables[variable]}");', ''),
  ('unexpressed-value-kept', L, 'Line(value == null ? $"reinit {target}" : $"{target} := {value}");',
   'if (value != null) { Line($"{target} := {value}"); }'),
  ('guard-dropped', L, 'Arm(guard == null ? "choose {" : $"if {guard} {{", ifCmd.Guard, true);', 'Line("choose {");'),
  ('else-dropped', L, '      var elseFalls = ifCmd.ElseIf != null ? If(ifCmd.ElseIf, ends)\n        : ifCmd.ElseBlock == null || Statements(ifCmd.ElseBlock, ends);',
   '      var elseFalls = true;'),
  ('identity-unproven', L, 'return call.Args.Count == 1 && symbols.Identities.Contains(function) &&',
   'return call.Args.Count == 1 &&'),
  ('identity-any-axiom', L, 'StatesIdentity(axiom.Expr, function)))',
   'axiom.Expr.ToString().Contains(function.Name)))'),
  ('identity-never', L, 'return call.Args.Count == 1 && symbols.Identities.Contains(function) &&', 'return false &&'),
  # Issues 764 and 765: Boogie's declaration graph bounds the axioms, so a witness's type axiom is not
  # admitted through a mention of $Is. This restores the mention-based admission.
  ('witness-axioms-by-mention', L, 'restrictAxioms = prune && !legacyAxiomSelection;', 'restrictAxioms = false;'),
  # P8: availability and scope.
  ('visibility-commands-ignored', L, 'usesVisibilityCommands = blocks.Any(block => block.Cmds.Any(command => command is HideRevealCmd));',
   'usesVisibilityCommands = false;'),
  ('visibility-mask-discarded', L, 'Reachable(emitter.TargetRoots, availability[index])',
   'Reachable(emitter.TargetRoots, B3Availability.AllRevealed)'),
  ('visibility-mask-reused', L, 'Reachable(emitter.TargetRoots, availability[index])',
   'Reachable(emitter.TargetRoots, availability[0])'),
  ('visibility-mask-captured-on-entry', L, 'Masks.Add(revealScopes.Peek());', 'Masks.Add(B3Availability.AllRevealed);'),
  ('visibility-hideable-identity-inlined', L, '!axiom.CanHide && B3Attributes.Rejection(axiom.Attributes)', 'B3Attributes.Rejection(axiom.Attributes)'),
  ('visibility-rejected-identity-inlined', L, '&& B3Attributes.Rejection(axiom.Attributes) == null &&', '&&'),
  ('visibility-pruning-bypassed', B, 'NonstandardLoops(options), options.Prune, options.PruneInfeasibleEdges,',
   'NonstandardLoops(options), true, options.PruneInfeasibleEdges,'),
  ('visibility-infeasible-pruning-bypassed', B, 'NonstandardLoops(options), options.Prune, options.PruneInfeasibleEdges,',
   'NonstandardLoops(options), options.Prune, true,'),
  ('visibility-infeasible-nonpruning-accepted', L, 'if (!pruneInfeasibleEdges) {', 'if (false && !pruneInfeasibleEdges) {'),
  ('visibility-follows-infeasible-then', L, 'thenFalls = thenFalls && sourceGuard is not LiteralExpr { IsFalse: true };', ''),
  ('visibility-follows-infeasible-else', L, 'elseFalls = elseFalls && Expr.Not(sourceGuard) is not LiteralExpr { IsFalse: true };', ''),
  ('visibility-nonpruning-accepted', L, 'if (!prune) {', 'if (false && !prune) {'),
  ('visibility-else-inherits-then', L, 'revealScopes = incomingScopes;', ''),
  ('visibility-else-inherits-then-roots', L, 'visibilityRoots = incomingRoots;', ''),
  ('visibility-target-loses-prefix-roots', L, 'TargetRoots = visibilityRoots;', ''),
  ('visibility-join-loses-then-roots', L, 'if (thenFalls) { visibilityRoots = elseFalls ? thenRoots.Union(visibilityRoots) : thenRoots; }', ''),
  ('visibility-uses-suffix-roots', L, 'available?.Contains(axiom) ?? dependencies.AvailableWithoutHiding(axiom, used)',
   'dependencies.AvailableWithoutHiding(axiom, used)'),
  # P8 M2: joins of differing visibility, loops and gotos.
  ('visibility-then-state-discarded', L, 'if (thenFalls) { revealScopes = elseFalls ? Join(thenScopes, revealScopes) : thenScopes; }', ''),
  ('visibility-join-takes-then', L, 'revealScopes = elseFalls ? Join(thenScopes, revealScopes) : thenScopes;', 'revealScopes = thenScopes;'),
  ('visibility-join-untracked', L, 'if (!TracksVisibility) { return first; }', 'return first;'),
  ('visibility-meet-reveal-union', H, 'new B3Availability(true, Exceptions.Union(other.Exceptions))',
   'new B3Availability(true, Exceptions.Intersect(other.Exceptions))'),
  ('visibility-meet-hide-union', H, 'new B3Availability(false, Exceptions.Intersect(other.Exceptions))',
   'new B3Availability(false, Exceptions.Union(other.Exceptions))'),
  ('visibility-meet-takes-revealing-first', H, '(true, false) => new B3Availability(false, other.Exceptions.Except(Exceptions))',
   '(true, false) => this'),
  ('visibility-meet-takes-revealing-second', H, '(false, true) => new B3Availability(false, Exceptions.Except(other.Exceptions))',
   '(false, true) => other'),
  ('visibility-meet-depth-mismatch-accepted', H, 'if (left.Count != right.Count) { return null; }',
   'if (left.Count != right.Count) { return first; }'),
  ('visibility-meet-compares-top-only', H, 'if (left.Zip(right).All(pair => pair.First.SameAs(pair.Second))) { return first; }',
   'if (left[^1].SameAs(right[^1])) { return first; }'),
  ('visibility-meet-top-only', H, '(stack, pair) => stack.Push(pair.First.Meet(pair.Second))',
   '(stack, pair) => stack.Push(stack.Count() == left.Count - 1 ? pair.First.Meet(pair.Second) : pair.First)'),
  ('visibility-loop-exit-from-body-end', L, 'if (guardExits) { exits.Add(head); }',
   'if (guardExits) { exits.Add(Visibility); }'),
  ('visibility-loop-breaks-ignored', L, '          innermost.Exits.Add(Visibility);\n', ''),
  ('visibility-goto-exits-ignored', L, '        region.Exits.Add(Visibility);\n', ''),
  ('visibility-goto-fallthrough-ignored', L, '          if (falls) { arriving.Add(Visibility); }\n', ''),
  ('visibility-join-keeps-last-roots', L, '      visibilityRoots = incoming.Skip(1).Aggregate(incoming[0].Roots, (roots, path) => roots.Union(path.Roots));\n', ''),
  ('visibility-join-drops-later-roots', L, '(roots, path) => roots.Union(path.Roots)', '(roots, path) => roots'),
  # Issue 760: native availability is decided per split, by a fold that is not monotone.
  ('visibility-split-ignored', L, 'availability = legacyCheckVisibility ? emitter.Masks : SplitAvailability(emitter);',
   'availability = emitter.Masks;'),
  ('visibility-split-own-state-dropped', L, 'return emitter.Masks.Select(mask => mask.Meet(shared)).ToList();',
   'return emitter.Masks.Select(mask => shared).ToList();'),
  ('visibility-split-merge-hide-wins', H, '    (true, false) => this,', '    (true, false) => other,'),
  ('visibility-split-merge-reveal-union', H, '(true, true) => new B3Availability(true, Exceptions.Intersect(other.Exceptions)),\n    (false, false) => new B3Availability(false, Exceptions.Union',
   '(true, true) => new B3Availability(true, Exceptions.Union(other.Exceptions)),\n    (false, false) => new B3Availability(false, Exceptions.Union'),
  ('visibility-split-merge-hide-intersection', H, '    (false, false) => new B3Availability(false, Exceptions.Union(other.Exceptions)),\n    (true, false) => this,',
   '    (false, false) => new B3Availability(false, Exceptions.Intersect(other.Exceptions)),\n    (true, false) => this,'),
  ('visibility-split-ensures-unfolded', L, '      .Concat(ends).ToList();', '      .ToList();'),
  ('visibility-split-ends-without-ensures', L, '!implementation.Proc.Ensures.Any(ensures => !ensures.Free) ? []', 'false ? []'),
  ('visibility-split-return-not-an-end', L, '      PathEnd();\n      // Under split-on-every-assert', '      // Under split-on-every-assert'),
  ('visibility-split-cut-ends-always', L, 'splitting.RemoveEmptyBlocks ? emitter.PathEnds :', 'false ? emitter.PathEnds :'),
  ('visibility-split-cut-ends-never', L, ': emitter.PathEnds.Concat(emitter.CutEnds).ToList();', ': emitter.PathEnds;'),
  ('visibility-split-literal-false-end-unrecorded', L, '      if (B3LoopCuts.HoldsLiteralFalse(block)) {\n        PathEnd(cut: true);',
   '      if (B3LoopCuts.HoldsLiteralFalse(block)) {'),
  ('visibility-split-back-edge-end-unrecorded', L, '        // Natively the cut back edge assumes false and becomes a return.\n        PathEnd(cut: true);', ''),
  ('visibility-split-remove-empty-blocks-ignored', B, '        options.RemoveEmptyBlocks),', '        true),'),
  ('visibility-split-split-options-dropped', B, 'options.VcsMaxSplits, options.VcsMaxKeepGoingSplits,', '1, 1,'),
  ('visibility-split-isolation-option-ignored', B, 'new B3Splitting(options.VcsSplitOnEveryAssert,', 'new B3Splitting(false,'),
  ('visibility-split-isolation-attribute-ignored', L, '    implementation.CheckBooleanAttribute("vcs_split_on_every_assert", ref splitOnEveryAssert);\n', ''),
  ('visibility-split-every-return-isolated', L, 'emitter.Isolated[index] ? mask : mask.Meet(atExit)', 'mask'),
  ('visibility-split-fall-off-isolated', L, 'var isolated = returnCmd != owner.fallOffReturn &&', 'var isolated = true ||'),
  ('visibility-split-source-return-shared', L, '(returnCmd.tok.IsSourceToken ||', '(false ||'),
  ('visibility-split-max-splits-ignored', L, 'splitting.MaxSplits <= 1 &&', ''),
  ('visibility-split-keep-going-splits-ignored', L, 'splitting.MaxKeepGoingSplits <= 1 &&', ''),
  ('visibility-split-attributes-ignored', L, '&&\n                   !SplitsChecks(implementation);', ';'),
  ('visibility-split-inexact-replayed', L, 'var oneSplit = emitter.MasksExact &&', 'var oneSplit ='),
  ('visibility-split-join-assumed-exact', L, '      if (!B3Availability.SameScopes(first, second)) { MasksExact = false; }\n', ''),
  ('visibility-empty-branch-skips-scopes', L, 'if (!TracksVisibility && ifCmd.ElseIf == null', 'if (ifCmd.ElseIf == null'),
  ('visibility-root-pop-accepted', L, 'throw new UnsupportedException("the implementation pops the root hide/reveal scope");', 'break;'),
  ('visibility-scope-only-undetected', L, 'blocks.Any(block => block.Cmds.Any(command => command is ChangeScope));',
   'false;'),
  ('visibility-scope-only-untracked', L, 'target < 0 && (owner.usesVisibilityCommands || owner.checksVisibilityScopes)',
   'target < 0 && owner.usesVisibilityCommands'),
  ('visibility-scope-only-follows-infeasible-edge', L,
   '(owner.usesVisibilityCommands || TracksVisibility) && owner.pruneInfeasibleEdges && ifCmd.Guard',
   'owner.usesVisibilityCommands && ifCmd.Guard'),
  ('visibility-infeasible-edge-cut-without-pruning', L, '&& owner.pruneInfeasibleEdges && ifCmd.Guard', '&& ifCmd.Guard'),
  ('visibility-scopes-untracked-without-infeasible-pruning', L, 'checksVisibilityScopes = prune &&',
   'checksVisibilityScopes = prune && pruneInfeasibleEdges &&'),
  ('visibility-push-ignored', L, 'revealScopes = revealScopes.Push(revealScopes.Peek());', ''),
  ('visibility-pop-ignored', L, 'revealScopes = revealScopes.Pop();', ''),
  ('visibility-wildcard-keeps-exceptions', H, ': new B3Availability(reveal, []);', ': new B3Availability(reveal, Exceptions);'),
  ('visibility-named-only-adds', H, 'reveal == RevealByDefault ? Exceptions.Remove(function) : Exceptions.Add(function)', 'Exceptions.Add(function)'),
  ('visibility-always-revealed-dropped', H, 'function.AlwaysRevealed || RevealByDefault', 'RevealByDefault'),
  ('visibility-hides-unhideable', H, 'child is not Axiom { CanHide: true }', 'child is not Axiom'),
  ('visibility-hides-constant-edge', H, 'parent is not Function function ||', 'parent is Function function &&'),
  ('visibility-ignores-keep-root', H, 'roots.Concat(keepRoots)', 'roots'),
  ('visibility-follows-hidden-function-edge', H, 'mask.Reveals(function))', 'true)'),
  ('visibility-follows-nonexistent-edges', L, '?? dependencies.AvailableWithoutHiding(axiom, used)', '?? Relevant(axiom)'),
  ('unsupported-impl-verified', B, '      if (Unsupported != null) { return VerificationOutcome.Unsupported; }', ''),
  ('undecided-obligation-ignored', B, 'if (Obligations.FirstOrDefault(o => o.Outcome != DafnyB3.Outcome.Proved) is { } first) {',
   'if (Obligations.FirstOrDefault(o => false) is { } first) {'),
  ('unknown-not-failure', B, 'outcome is DafnyB3.Outcome.Failed or DafnyB3.Outcome.Unknown;', 'outcome is DafnyB3.Outcome.Failed;'),
  ('worker-failure-proved', B, 'return new B3ObligationResult(obligation, Outcome.ToolError, $"the worker failed: {error.Message}");',
   'return new B3ObligationResult(obligation, Outcome.Proved, null);'),
  ('selection-ignores-filter', B, '((Bpl.ExecutionEngineOptions)options).UserWantsToCheckRoutine(implementation.VerboseName) &&', ''),
  ('missing-worker-accepted', B, 'if (!worker.Exists) {', 'if (false) {'),
  ('filter-position-accepted', B, 'CommonOptionBag.ReadyModuleVerification, VerifyCommand.FilterPosition, VerifyCommand.FilterPositionBatch,',
   'CommonOptionBag.ReadyModuleVerification, VerifyCommand.FilterPositionBatch,'),
  ('b3-never-selected', CL, 'if (DafnyB3.Backend.B3Options.Selected(options)) {', 'if (false) {'),
  # P9: effective selection, option admission, and worker settings.
  ('options-project-backend-ignored', CLI, 'ProcessOption(context, B3Options.VerificationBackend, dafnyOptions, !backendFromCli);',
   'ProcessOption(context, B3Options.VerificationBackend, dafnyOptions, false);'),
  ('options-cli-backend-ignored', CLI, 'var b3Selected = B3Options.Selected(dafnyOptions);',
   'if (backendFromCli && dafnyOptions.DafnyProject?.TryGetValue(B3Options.VerificationBackend, out var backendValue) == true) {\n'
   '        dafnyOptions.Set(B3Options.VerificationBackend, (string)backendValue!);\n'
   '      }\n      var b3Selected = B3Options.Selected(dafnyOptions);'),
  ('options-native-invocation-accepted', B, 'if (!VerifiesWithSelectedBackend(command)) {', 'if (false) {'),
  ('options-unregistered-command-accepted', CLI, 'Equals(projectBackend, "b3") &&', 'Equals(projectBackend, "unused") &&'),
  ('options-project-worker-leaks-into-boogie', CLI,
   'var useProjectValue = !scalarOverride && !(backendPath && overridingBackendToBoogie);',
   'var useProjectValue = !scalarOverride;'),
  ('options-unavailable-project-key-ignored', B, 'if (unknown.Count != 0) {', 'if (false) {'),
  ('options-project-choice-ignored', CLI,
   'bool Requested(Option option) => FromCli(option) || dafnyOptions.DafnyProject?.Options.ContainsKey(option.Name) == true;',
   'bool Requested(Option option) => FromCli(option);'),
  ('options-effective-false-rejected', B, 'null or false => false,', 'null => false,'),
  ('options-raw-boogie-accepted', B, 'BoogieOptionBag.BoogieArguments, BoogieOptionBag.SolverOption, BoogieOptionBag.SolverPlugin,',
   'BoogieOptionBag.SolverOption, BoogieOptionBag.SolverPlugin,'),
  ('options-gate-bypassed', CLI,
   'if (hasBackendOption && B3Options.CapabilityConflict(dafnyOptions, command, Requested) is { } conflict) {',
   'if (hasBackendOption && B3Options.CapabilityConflict(dafnyOptions, command, Requested) is { } conflict && false) {'),
  ('options-time-limit-unchecked', B, 'is 0 or > B3Configuration.MaxTimeLimitSeconds) {', 'is 700) {'),
  ('options-core-count-unchecked', B, 'if (options.Get(BoogieOptionBag.Cores) > int.MaxValue) {', 'if (false) {'),
  ('options-native-batch-progress-accepted', B,
   'if (options.Get(CommonOptionBag.ProgressOption) == CommonOptionBag.ProgressLevel.Batch) {', 'if (false) {'),
  ('options-solver-override-worker-only', B, 'options.ProverOptions.Add($"PROVER_PATH={path}");',
   'options.ProverOptions.Add($"PROVER_PATH={options.Get(BoogieOptionBag.SolverPath)?.FullName}");'),
  ('options-arithmetic-ignored', B, 'arguments.AddRange(["--solver-arg", $"{name}={value}"]);', ''),
  ('options-resource-limit-ignored', B,
   'if (limits.ResourceLimit != 0) { arguments.AddRange(["--rlimit", $"{limits.ResourceLimit}"]); }', ''),
  ('options-capacity-ignored', B, 'Capacity = new SemaphoreSlim(options.VcsCores, options.VcsCores)', 'Capacity = null'),
  ('options-capacity-per-module', CL, '(_, _) => request.Value',
   '(_, _) => DafnyB3.Backend.B3VerificationBackend.CreateRequest(options)'),
  # M1: canonical names and nominal sorts.
  ('names-not-injective', N, "result.Append('$').Append(code);", "result.Append('_');"),
  ('escape-character-kept', N, "if (char.IsAsciiLetterOrDigit(c) || c == '_') {", "if (char.IsAsciiLetterOrDigit(c) || c == '_' || c == '$') {"),
  ('constants-named-as-functions', N, 'public static string Constant(string name) => "C." + Encode(name);',
   'public static string Constant(string name) => "F." + Encode(name);'),
  ('synonym-not-expanded', L, '      TypeSynonymAnnotation synonym => Expand(synonym.ExpandedType),\n', ''),
  ('sorts-merged-into-int', L, '      if (sorts.Add(name)) { typeDeclarations.Add($"type {name}"); }\n      return name;', '      return "int";'),
  ('sorts-merged', L, 'var name = B3Names.Type(decl.Name);', 'var name = B3Names.Type("Any");'),
  ('constructor-arguments-ignored', L, 'CtorType { Arguments.Count: 0, Decl: { } decl }', 'CtorType { Decl: { } decl }'),
  ('builtin-type-modeled', L, 'if (B3Attributes.Rejection(decl.Attributes) is { } rejected) {', 'if (B3Attributes.Rejection(decl.Attributes) is { } rejected && false) {'),
  ('oversized-program-sent', B, 'if (bytes > Protocol.MaxFrameBytes) {',
   'if (false) {'),
  # M2: typed expressions, the attribute and builtin table, recorded losses.
  ('builtin-as-identity', L, ' ||\n          B3Attributes.Rejection(function.Attributes) != null) {\n        continue;', ') {\n        continue;'),
  ('builtin-function-uninterpreted', L,
   'failure ??= B3Attributes.Rejection(function.Attributes) is { } rejected ? $"it carries {rejected}" : null;', ''),
  ('unknown-attribute-ignored', A, 'Table.TryGetValue(name, out var rule) ? rule.Disposition : B3Disposition.Rejected',
   'Table.TryGetValue(name, out var rule) ? rule.Disposition : B3Disposition.Ignored'),
  ('builtin-row-ignored', A, 'new("builtin", B3Disposition.Rejected', 'new("builtin", B3Disposition.Ignored'),
  ('rejected-assumption-kept', L, '      if (B3Attributes.Rejection(attributes) is { } rejected) {\n        Symbols.Lose("an assumption", condition.tok, $"it carries {rejected}");\n        return;\n      }\n', ''),
  ('rejected-check-lowered', L, 'var why = B3Attributes.Rejection(attributes) is { } rejected ? $"it carries {rejected}" : null;', 'string? why = null;'),
  ('rejected-axiom-kept', L, 'if (B3Attributes.Rejection(axiom.Attributes) is { } rejected) {', 'if (B3Attributes.Rejection(axiom.Attributes) is { } rejected && false) {'),
  ('rejected-implementation-kept', L, '        is { } rejected) {\n      Unsupported = $"the implementation carries {rejected}";', '        is { } rejected && false) {\n      Unsupported = $"the implementation carries {rejected}";'),
  ('rejected-quantifier-lowered', L, 'if (B3Attributes.Rejection(quantifier.Attributes) is { } rejected) {', 'if (B3Attributes.Rejection(quantifier.Attributes) is { } rejected && false) {'),
  ('rejected-variable-modeled', L, '&& B3Attributes.Rejection(variable.Attributes) == null) {', ') {'),
  ('multi-trigger-split', L, '{ patterns.Append($" pattern {string.Join(", ", terms)}"); }',
   '{ patterns.Append(string.Concat(terms.Select(t => $" pattern {t}"))); }'),
  ('let-right-side-bare', L, '$"(val {b.Name}: {b.Sort} := ({b.Rhs}) {acc})"', '$"(val {b.Name}: {b.Sort} := {b.Rhs} {acc})"'),
  ('lost-assumption-unrecorded', L, '          Symbols.Lose("an assumption", conjunct.tok, why ?? "an expression outside the fragment");\n', ''),
  # M3: raw maps with only the read-over-write axioms.
  ('map-r0-dropped', L, '      typeDeclarations.Add($"axiom (forall {m}: {sort}, {string.Join(", ", keys)}, {v}: {result} pattern {readBack} {readBackLaw})");', ''),
  ('map-r1-guard-dropped', L, '$"pattern {readOther} ({i[n]} == {j[n]} || {readOther} == {readBefore}))"',
   '$"pattern {readOther} ({readOther} == {readBefore}))"'),
  ('map-r1-conjunction', L, '$"pattern {readOther} ({i[n]} == {j[n]} || {readOther} == {readBefore}))"',
   '$"pattern {readOther} ({i[n]} == {j[n]} && {readOther} == {readBefore}))"'),
  # A consequence of extensionality: writing back what was read leaves the map unchanged.
  ('map-extensionality-added', L, '      // R1, once per index coordinate, as the pinned encoding states it.',
   '      typeDeclarations.Add($"axiom (forall {m}: {sort}, {string.Join(", ", keys)} pattern {store}({m}, {string.Join(", ", i)}, {select}({m}, {string.Join(", ", i)})) '
   '{store}({m}, {string.Join(", ", i)}, {select}({m}, {string.Join(", ", i)})) == {m})");'),
  ('map-result-not-in-key', L, 'var key = string.Join(",", indexes) + "->" + result;', 'var key = string.Join(",", indexes);'),
  ('map-select-store-swapped', L, '{(nary.Fun is MapSelect ? map.Select : map.Store)}', '{(nary.Fun is MapSelect ? map.Store : map.Select)}'),
  ('relevance-any-trigger-symbol', L, 'return triggers.Any(symbols => symbols.All(used.Contains));',
   'return triggers.Any(symbols => symbols.Any(used.Contains));'),
  ('relevance-nested-triggers-ignored', L, '          foreach (var arg in nary.Args) { WalkTriggers(arg, result); }\n', ''),
  ('relevance-ignores-uses', L, '      if (used.Any(symbol => symbol is Function { DefinitionAxioms: var definitions } && definitions.Contains(axiom) ||',
   '      if (false && used.Any(symbol => symbol is Function { DefinitionAxioms: var definitions } && definitions.Contains(axiom) ||'),
  # M4 review: a value of a type variable at int or bool is in the encoding's carrier, with no reverse cast.
  ('carrier-collapsed', L, '          DeclareCasts(Sort(ground)!);\n          return CarrierSort;',
   '          if (Expand(ground) is { IsInt: true } or { IsBool: true }) { return Sort(ground, out why); }\n          DeclareCasts(Sort(ground)!);\n          return CarrierSort;'),
  ('reverse-cast-added', L, '          typeDeclarations.Add($"axiom (forall {x}: {sort} pattern {toU}({x}) ({fromU}({toU}({x})) == {x}))");',
   '          typeDeclarations.Add($"axiom (forall {x}: {sort} pattern {toU}({x}) ({fromU}({toU}({x})) == {x}))");\n'
   '          typeDeclarations.Add($"axiom (forall G.r0: {CarrierSort} pattern {fromU}(G.r0) ({toU}({fromU}(G.r0)) == G.r0))");'),
  # M5: lambdas lifted to functions of their captures.
  ('lambda-captures-not-parameters', L, '        var parameters = capturedNames;', '        var parameters = capturedNames.Take(0).ToList();'),
  ('lambda-trigger-dropped', L, '$"axiom (forall {string.Join(", ", bindings)}{weight} pattern {read} ({value} == {body}))"',
   '$"axiom (forall {string.Join(", ", bindings)}{weight} ({value} == {body}))"'),
  ('lambda-merged-by-body-text', L, 'var key = typeKey + "|" + map.Sort + "(" + string.Join(",", captureSorts) + ")";',
   'lambda = lifted.Keys.FirstOrDefault(k => k.Body.ToString() == lambda.Body.ToString()) ?? lambda; var key = "";'),
  ('lambda-key-ignores-types', L, 'var key = typeKey + "|" + map.Sort', 'var key = map.Sort'),
  # P5 M5: maximal-hole templates for every monomorphic lambda without attributes.
  ('template-quantifier-kind-ignored', T, 'x.GetType() == y.GetType() && SameTypes(x.Dummies, y.Dummies)', 'SameTypes(x.Dummies, y.Dummies)'),
  ('template-triggers-ignored', T, 'Trigger? s = x.Triggers, t = y.Triggers;', 'Trigger? s = null, t = null;'),
  ('template-let-rhs-ignored', T, 'x.Rhss.Zip(y.Rhss).All(pair => SameBody(pair.First, pair.Second, renaming)) &&', 'true &&'),
  ('template-old-hole-current', T, 'Arguments.Add(inOld ? new OldExpr(expression.tok, expression) { Type = type } : expression);', 'Arguments.Add(expression);'),
  ('template-dropped-old-current', T, 'return Replace(old.Expr, true);', 'return Replace(old.Expr, false);'),
  ('template-nested-binder-free', T, '          bound.UnionWith(quantifier.Dummies);\n', ''),
  ('template-inner-lambda-unmarked', T, '            Mark(lambda.Body);\n', ''),
  ('template-attributed-binder-shared', T, 'if (reads && (quantifier.TypeParameters.Count != 0 || quantifier.Attributes != null)) { Supported = false; }',
   'if (reads && quantifier.TypeParameters.Count != 0) { Supported = false; }'),
  ('template-attributed-let-shared', T, 'if (reads && let.Attributes != null) { Supported = false; }', ''),
  # P5 M3: exact maximal-hole templates for unary predicate lambdas.
  ('predicate-hole-not-maximal', T, 'if (!dependent.Contains(expression)) {',
   'if (!dependent.Contains(expression) && expression is not NAryExpr) {'),
  ('predicate-template-not-shared', T, 'return lift with { Origin = template.Origin };', 'return lift;'),
  ('predicate-template-body-ignored', T, 'return SameBody(left.Body, right.Body, renaming);', 'return true;'),
  ('predicate-holes-reversed', L, 'var holes = template.Arguments.Select(Lower).ToList();',
   'var holes = template.Arguments.Reverse().Select(Lower).ToList();'),
  ('predicate-template-unused', L, 'if (types.Count == 0 && symbols.LambdaTemplates?.Get(lambda) is { } template)',
   'if (types.Count == int.MaxValue && symbols.LambdaTemplates?.Get(lambda) is { } template)'),
  ('predicate-mode-ignored', B, 'options.ExpandLambdas && !options.FreeVarLambdaLifting', 'true'),
  # P5 M2: lambdas that read the state capture the globals they read, current and old.
  ('lambda-globals-not-captured', L, 'case IdentifierExpr { Decl: Variable variable and not Constant }:',
   'case IdentifierExpr { Decl: Variable variable and not Constant and not GlobalVariable }:'),
  ('lambda-old-not-entered', L, '          Walk(old.Expr, bound, true, result);', '          Walk(old.Expr, bound, inOld, result);'),
  ('lambda-old-capture-is-current', L, 'var value = inOld ? old?.GetValueOrDefault(capture) ?? Read(capture)',
   'var value = inOld ? Read(capture)'),
  ('lambda-body-old-is-current', L, '(captures[i].Old ? innerOld : inner)[captures[i].Variable] = bound;', 'inner[captures[i].Variable] = bound;'),
  # P5: global state, old, calls by their contracts, where clauses, map assignments.
  ('globals-unmodeled', L, 'if (Symbols.Sort(global.TypedIdent.Type) is { } type && B3Attributes.Rejection(global.Attributes) == null) {',
   'if (false && Symbols.Sort(global.TypedIdent.Type) is { } type) {'),
  ('entry-old-is-current', L, '        entryOld[global] = entry;', '        entryOld[global] = name;'),
  ('frame-not-havocked', L, '      foreach (var global in frame) { Line($"reinit {globals[global]}"); }', ''),
  ('call-old-is-entry-old', L, 'Assume(ensures.Condition, environment, ensures.Attributes, callOld);',
   'Assume(ensures.Condition, environment, ensures.Attributes);'),
  ('call-old-is-after-call', L, '        callOld[global] = temporary;', '        callOld[global] = name;'),
  ('frame-where-not-assumed', L, '      foreach (var global in frame) { AssumeWhere(global); }', ''),
  ('targets-assigned-before-ensures', L,
   '      foreach (var ensures in callee.Ensures) { Assume(ensures.Condition, environment, ensures.Attributes, callOld); }\n'
   '      // The targets, in order, as Boogie assigns them after the call.\n'
   '      for (var i = 0; i < callee.OutParams.Count; i++) {\n'
   '        if (call.Outs[i]?.Decl is { } variable && variables.TryGetValue(variable, out var name)) {\n'
   '          Line(outputs[i] is { } output ? $"{name} := {output}" : $"reinit {name}");\n'
   '        }\n'
   '      }\n',
   '      for (var i = 0; i < callee.OutParams.Count; i++) {\n'
   '        if (call.Outs[i]?.Decl is { } variable && variables.TryGetValue(variable, out var name)) {\n'
   '          Line(outputs[i] is { } output ? $"{name} := {output}" : $"reinit {name}");\n'
   '        }\n'
   '      }\n'
   '      foreach (var ensures in callee.Ensures) { Assume(ensures.Condition, environment, ensures.Attributes, callOld); }\n'),
  ('premature-output-where', L, "      // As Boogie's call: in order, each checked requires is checked",
   '      foreach (var early in callee.OutParams) { if (early.TypedIdent.WhereExpr is { } where) { Assume(where, environment, early.Attributes); } }\n'
   "      // As Boogie's call: in order, each checked requires is checked"),
  ('havoc-where-interleaved', L,
   '            Line($"reinit {variables[variable]}");\n          }\n'
   '          foreach (var variable in havoc.Vars.Select(v => v.Decl).Where(variables.ContainsKey)) { AssumeWhere(variable); }\n',
   '            Line($"reinit {variables[variable]}");\n            AssumeWhere(variable);\n          }\n'),
  ('free-call-checks-requires', L, 'if (!requires.Free && !call.IsFree) {', 'if (!requires.Free) {'),
  ('free-call-assumes-requires', L, '} else if (requires.CanAlwaysAssume()) {\n          Assume(requires.Condition, environment, requires.Attributes);',
   '} else if (requires.CanAlwaysAssume() || call.IsFree) {\n          Assume(requires.Condition, environment, requires.Attributes);'),
  # Review W1: the where clause of a local Boogie removes as unused (EliminateDeadVariables) is not assumed.
  ('dead-local-where-assumed', L, 'if (!owner.deadLocals.Contains(variable)) { AssumeWhere(variable); }', '{ AssumeWhere(variable); }'),
  ('dead-locals-all', L, 'implementation.LocVars.Where(local => !used.Contains(local))', 'implementation.LocVars.Where(local => true)'),
  ('dead-locals-read-where-clauses', L, 'var used = new HashSet<Variable>(VariableCollector.Collect(implementation));',
   'var used = new HashSet<Variable>(VariableCollector.Collect(implementation).Concat(implementation.LocVars.Where(local => local.TypedIdent.WhereExpr != null).SelectMany(local => VariableCollector.Collect(local.TypedIdent.WhereExpr))));'),
  # P5 M4: wildcard call arguments, one existential over the checked requires, then the requires assumed.
  ('wildcard-requires-one-by-one', L, 'if (wildcards.Count != 0) {\n            checkedTogether.Add', 'if (false) {\n            checkedTogether.Add'),
  ('wildcard-existential-true', L, 'conjunction ?? Expr.True)', 'Expr.True)'),
  ('wildcard-arguments-unread', L, 'Site(B3ObligationKind.Assertion, assertion, null, exists, environment,',
   'Site(B3ObligationKind.Assertion, assertion, null, exists, new Dictionary<Variable, string>(globals),'),
  ('wildcard-not-bound', L, 'bound[formal] = new IdentifierExpr(dummy.tok, dummy);', 'bound[formal] = new IdentifierExpr(formal.tok, formal);'),
  ('wildcard-requires-not-assumed', L, '          Assume(requires.Condition, environment, null);\n', ''),
  ('wildcard-free-call-assumes-none', L, 'callee.Requires.Where(requires => !requires.Free)',
   'callee.Requires.Where(requires => !requires.Free && !call.IsFree)'),
  ('wildcard-values-unbound', L, '        foreach (var (formal, arbitrary) in wildcardTemporaries) { environment[formal] = arbitrary; }\n', ''),
  ('wildcard-not-arbitrary', L, 'Line($"var {arbitrary}: {type}");', 'Line($"val {arbitrary}: {type} := 0");'),
  ('wildcard-always-assume-over-arbitrary', L, '          wildcardTemporaries[callee.InParams[i]] = arbitrary;\n',
   '          wildcardTemporaries[callee.InParams[i]] = arbitrary;\n          environment[callee.InParams[i]] = arbitrary;\n'),
  ('map-assignment-skipped', L, '      assign = assign.AsSimpleAssignCmd;\n', ''),
  # P6: loops, cut as the pinned Boogie cuts them (B3LoopCuts).
  ('loop-entry-unchecked', L,
   'Site(B3ObligationKind.InvariantEntry, assert, null, assert.Expr, variables, true, assert.Attributes);', ''),
  ('loop-maintenance-unchecked', L,
   'Site(B3ObligationKind.InvariantMaintained, assert, null, assert.Expr, variables, true, assert.Attributes);', ''),
  ('loop-entry-reported-as-assertion', L, 'Site(B3ObligationKind.InvariantEntry,', 'Site(B3ObligationKind.Assertion,'),
  ('loop-havoc-dropped', L, 'foreach (var target in havocked) { Line($"reinit {variables[target]}"); }', ''),
  ('loop-havoc-where-dropped', L, 'foreach (var target in havocked) { AssumeWhere(target); }', ''),
  ('loop-head-unassumed', L, '          Assume(invariant.Expr, variables, invariant is AssertCmd ? null : invariant.Attributes);\n', ''),
  ('loop-free-invariant-unassumed', L,
   '          Assume(invariant.Expr, variables, invariant is AssertCmd ? null : invariant.Attributes);\n',
   '          if (invariant is AssertCmd) { Assume(invariant.Expr, variables, null); }\n'),
  ('loop-free-invariant-checked', L, 'foreach (var assert in loop.Invariants.OfType<AssertCmd>()) {',
   'foreach (var assert in loop.Invariants) {'),
  ('loop-back-edge-kept', L, 'out of what follows the loop.\n        Line("return");\n', 'out of what follows the loop.\n'),
  ('loop-guard-dropped', L, 'Arm(loopGuard == null ? "choose {" : $"if {loopGuard} {{", loop.Guard, true);', 'Line("choose {");'),
  ('loop-break-falls-through', L, '          Line($"exit {innermost.Label}");\n', ''),
  ('loop-exit-only-by-break', L, 'return exits.Count != 0;', 'return frame.Exits.Count != 0;'),
  ('loop-options-ignored', L, 'if (owner.nonstandardLoops is { } why) {', 'if (false && owner.nonstandardLoops is { } why) {'),
  ('loop-unroll-accepted', B, '      (options.LoopUnrollCount != -1, "/loopUnroll"),\n', ''),
  ('pruned-path-explored', L, 'if (B3LoopCuts.HoldsLiteralFalse(block)) {', 'if (false) {'),
  ('empty-if-emitted', L, 'if (!TracksVisibility && ifCmd.ElseIf == null && IsEmpty(ifCmd.Thn)', 'if (false && IsEmpty(ifCmd.Thn)'),
  # P6 M2: the cut computed with Boogie's graph code on Boogie's blocks, and gotos.
  ('cut-never', C, 'cuts[loop] = new Cut(true, targets);', 'cuts[loop] = new Cut(false, []);'),
  ('cut-pruning-ignored', C, ' || HoldsLiteralFalse(block.Cmds)) { continue; }', ') { continue; }'),
  ('cut-havocs-every-block', C,
   'foreach (var source in graph.BackEdgeNodes(header)) { natural.UnionWith(graph.NaturalLoops(header, source)); }',
   'natural.UnionWith(graph.Nodes);'),
  ('cut-havocs-no-block', C,
   'foreach (var source in graph.BackEdgeNodes(header)) { natural.UnionWith(graph.NaturalLoops(header, source)); }', ''),
  ('cut-foreign-head-accepted', C,
   'Unsupported = $"a back edge jumps to the block {header.Label}, which is not the head of a loop";\n        return;',
   'continue;'),
  ('cut-irreducible-accepted', C, 'if (!graph.Reducible) {', 'if (false) {'),
  ('goto-exit-dropped', L, '        exits.Add($"exit {region.Label}");\n', '        exits.Add("assume true");\n'),
  ('goto-target-unreached', L, 'falls = falls || regions[next].Region.Exited;', 'falls = falls;'),
  ('goto-first-label-only', L, 'if (exits.Count == 1) {', 'if (exits.Count >= 1) {'),
  ('goto-region-closed-late', L, 'if (next < regions.Count && regions[next].Index == i) {',
   'if (next < regions.Count && regions[next].Index == i - 1) {'),
  # The worker's frame: each direction checks the bound before it writes or buffers a byte past it.
  ('frame-read-unbounded', 'Source/DafnyB3.Protocol/Protocol.cs',
   '      if (frame.Length == MaxFrameBytes) { throw new ProtocolException("Protocol frame exceeds limit"); }\n', ''),
  ('frame-write-unbounded', 'Source/DafnyB3.Protocol/Protocol.cs', 'if (bytes.Length > MaxFrameBytes) {', 'if (false) {'),
  # M4: polymorphic functions and axioms over types, specialized on demand.
  ('reverse-box-law-added', L, '      declarations.Add(body == null ? header : $"{header} {{ {body} }}");\n      return name;',
   '      declarations.Add(body == null ? header : $"{header} {{ {body} }}");\n'
   '      if (function.Name == "$Unbox") { declarations.Add($"axiom (forall G.q0: T.Box pattern {name}(G.q0) {B3Names.Instance("$Box", typeSorts)}({name}(G.q0)) == G.q0)"); }\n'
   '      return name;'),
  ('instance-dropped', L, '      foreach (var types in product) {', '      foreach (var types in product.Skip(1)) {'),
  ('specialization-depth-unbounded', L, 'if (typeArguments.Max(Depth) > MaxTypeDepth) {', 'if (false) {'),
  ('identity-any-instance', L, 'SortOf(call.Type) is { } sort && sort == SortOf(call.Args[0].Type);', 'true;'),
  ('instance-key-ignores-types', L, 'var key = (function, string.Join(",", typeSorts));', 'var key = (function, "");'),
]
REAL_MUTATIONS = [
  ('real-sort-as-int', L, 'if (expanded.IsReal) { return "real"; }', 'if (expanded.IsReal) { return "int"; }'),
  ('real-literal-sign-dropped', L, 'return decimalValue.IsNegative ? $"(- {magnitude})" : magnitude;',
   'return magnitude;'),
  ('real-literal-fraction-dropped', L, 'var magnitude = decimalValue.Abs.ToDecimalString();',
   'var magnitude = decimalValue.Abs.ToDecimalString().Split(\'.\')[0] + ".0";'),
  ('real-negation-rejected', L, 'UnaryOperator.Opcode.Neg when SortOf(nary.Args[0].Type) is "int" or "real"',
   'UnaryOperator.Opcode.Neg when SortOf(nary.Args[0].Type) is "int"'),
  ('real-operators-rejected', L, '(operandSort != "int" && (operandSort != "real" || op is "div" or "mod"))',
   'operandSort != "int"'),
  ('real-coercion-rejected', L, 'or ArithmeticCoercion or MapSelect', 'or MapSelect'),
  ('real-coercion-not-embedded', L, '=> $"@to_real({args[0]})",', '=> args[0],'),
  ('real-floor-is-truncation', L, '=> $"@to_int({args[0]})",',
   '=> $"(if {args[0]} < 0.0 (- @to_int(- {args[0]})) else @to_int({args[0]}))",'),
  ('real-dividend-not-embedded', L, 'var left = RealOperand(nary.Args[0], args[0]!);', 'var left = args[0];'),
  ('real-divisor-not-embedded', L, 'var right = RealOperand(nary.Args[1], args[1]!);', 'var right = args[1];'),
  ('real-decimal-parsed-as-int', D + 'Parser/Parser.dfy', 'W.M(_ => RLiteral(whole, fraction))',
   'W.M(_ => ILiteral(whole))'),
  ('real-division-parsed-as-div', D + 'Parser/Parser.dfy', 'SymNotPrefix("/", ["//", "/*"]).M(_ => Operator.RealDiv)',
   'SymNotPrefix("/", ["//", "/*"]).M(_ => Operator.Div)'),
  ('real-coercions-parsed-backwards', D + 'Parser/Parser.dfy',
   'T("@to_int").e_I(parseParenthesized(c("expr"))).M(e => OperatorExpr(ToInt, [e]))',
   'T("@to_int").e_I(parseParenthesized(c("expr"))).M(e => OperatorExpr(ToReal, [e]))'),
  ('real-coercions-print-without-parentheses', D + 'Ast/Ast.dfy',
   'else if (op == Operator.ToReal || op == Operator.ToInt) && |args| == 1 then',
   'else if false then'),
  ('real-divide-uses-additive-precedence', D + 'RawAst/RawAst.dfy',
   'case Div | Mod | RealDiv => PrintUtil.BindingPower(70, 71)',
   'case Div | Mod => PrintUtil.BindingPower(70, 71)\n      case RealDiv => PrintUtil.BindingPower(60, 60)'),
  ('real-raw-printer-loses-fraction', D + 'RawAst/Printer.dfy',
   'case RLiteral(whole, fraction) => print whole, ".", fraction;',
   'case RLiteral(whole, fraction) => print whole, ".0";'),
  ('real-raw-printer-omits-coercion-argument-delimiters', D + 'RawAst/Printer.dfy',
   'else if (op == Operator.ToReal || op == Operator.ToInt) && |args| == 1 {',
   'else if false {'),
  ('real-resolved-printer-loses-fraction', D + 'Ast/ResolvedPrinter.dfy',
   'case RLiteral(whole, fraction) => print whole, ".", fraction;',
   'case RLiteral(whole, fraction) => print whole, ".0";'),
  ('real-resolved-printer-omits-coercion-argument-delimiters', D + 'Ast/ResolvedPrinter.dfy',
   'else if (op == Operator.ToReal || op == Operator.ToInt) && |args| == 1 {',
   'else if false {'),
  ('real-fraction-allows-nondigits', D + 'RawAst/Types.dfy',
   "|digits| > 0 && (forall c <- digits :: '0' <= c <= '9')", '|digits| > 0'),
  ('real-expression-type-is-int', D + 'Ast/Ast.dfy',
   'if op.ArgumentCount() == |args| then args[0].ExprType() else IntType', 'IntType'),
  ('real-custom-literal-allowed', D + 'Ast/ExprResolver.dfy',
   'typ == IntType || typ == RealType || typ.BitVectorType?', 'typ == IntType || typ.BitVectorType?'),
  ('real-type-resolves-as-int', D + 'Ast/TypeResolver.dfy', 'return Success(RealType);', 'return Success(IntType);'),
  ('real-type-checker-allows-mixed', D + 'Ast/TypeChecker.dfy',
   '          var _ :- ExpectOperandTypes(op, types, operandType);\n', ''),
  ('real-type-checker-allows-other-sorts', D + 'Ast/TypeChecker.dfy',
   'if operandType != IntType && operandType != RealType {', 'if false {'),
  ('real-incarnation-uses-int', D + 'Verifier/Incarnations.dfy', 'case RealType => r := SReal;',
   'case RealType => r := SInt;'),
  ('real-incarnation-loses-fraction', D + 'Verifier/Incarnations.dfy',
   'case RLiteral(whole, fraction) => r := RExpr.Decimal(whole, fraction);',
   'case RLiteral(whole, fraction) => r := RExpr.Decimal(whole, "0");'),
  ('real-smt-sort-is-int', D + 'Solver/SolverExpr.dfy', 'case SReal => S("Real")', 'case SReal => S("Int")'),
  ('real-smt-decimal-is-integer', D + 'Solver/RSolver.dfy',
   'case Decimal(whole, fraction) => SExpr.S(Int2String(whole) + "." + fraction)',
   'case Decimal(whole, fraction) => SExpr.S(Int2String(whole))'),
  ('real-smt-division-is-div', D + 'Solver/RSolver.dfy', 'case RealDiv => "/"', 'case RealDiv => "div"'),
  ('real-smt-floor-is-embedding', D + 'Solver/RSolver.dfy', 'case ToInt => "to_int"', 'case ToInt => "to_real"'),
  ('real-smt-embedding-is-floor', D + 'Solver/RSolver.dfy', 'case ToReal => "to_real"', 'case ToReal => "to_int"'),
]
M += REAL_MUTATIONS
# P7 M3: the carrier casts at real and positive-width bitvectors, each with the left inverse only.
CAST_MUTATIONS = [
  ('cast-real-collapsed', L, '          DeclareCasts(Sort(ground)!);\n          return CarrierSort;',
   '          if (Expand(ground).IsReal) { return Sort(ground, out why); }\n          DeclareCasts(Sort(ground)!);\n          return CarrierSort;'),
  ('cast-bv-collapsed', L, '          DeclareCasts(Sort(ground)!);\n          return CarrierSort;',
   '          if (Expand(ground).IsBv) { return Sort(ground, out why); }\n          DeclareCasts(Sort(ground)!);\n          return CarrierSort;'),
  ('cast-reverse-added-at-real', L, '          typeDeclarations.Add($"axiom (forall {x}: {sort} pattern {toU}({x}) ({fromU}({toU}({x})) == {x}))");',
   '          typeDeclarations.Add($"axiom (forall {x}: {sort} pattern {toU}({x}) ({fromU}({toU}({x})) == {x}))");\n'
   '          if (sort == "real") { typeDeclarations.Add($"axiom (forall G.r0: {CarrierSort} pattern {fromU}(G.r0) ({toU}({fromU}(G.r0)) == G.r0))"); }'),
  ('cast-reverse-added-at-bv', L, '          typeDeclarations.Add($"axiom (forall {x}: {sort} pattern {toU}({x}) ({fromU}({toU}({x})) == {x}))");',
   '          typeDeclarations.Add($"axiom (forall {x}: {sort} pattern {toU}({x}) ({fromU}({toU}({x})) == {x}))");\n'
   '          if (sort.StartsWith("@bv")) { typeDeclarations.Add($"axiom (forall G.r0: {CarrierSort} pattern {fromU}(G.r0) ({toU}({fromU}(G.r0)) == G.r0))"); }'),
  ('cast-left-inverse-dropped-at-real', L, '          typeDeclarations.Add($"axiom (forall {x}: {sort} pattern {toU}({x}) ({fromU}({toU}({x})) == {x}))");', '          if (sort != "real") { typeDeclarations.Add($"axiom (forall {x}: {sort} pattern {toU}({x}) ({fromU}({toU}({x})) == {x}))"); }'),
  ('cast-left-inverse-dropped-at-bv', L, '          typeDeclarations.Add($"axiom (forall {x}: {sort} pattern {toU}({x}) ({fromU}({toU}({x})) == {x}))");', '          if (!sort.StartsWith("@bv")) { typeDeclarations.Add($"axiom (forall {x}: {sort} pattern {toU}({x}) ({fromU}({toU}({x})) == {x}))"); }'),
  ('cast-widths-merged', L, "      var word = native.TrimStart('@');",
   "      var word = native.StartsWith(\"@bv\") ? \"bv\" : native.TrimStart('@');"),
  ('cast-real-shares-int-casts', L, "      var word = native.TrimStart('@');",
   "      var word = native == \"real\" ? \"int\" : native.TrimStart('@');"),
  ('cast-argument-not-cast', L, '      if (to == CarrierSort && IsCastSort(from)) {', '      if (to == CarrierSort && from is "int" or "bool") {'),
  ('cast-result-not-cast', L, '      if (from == CarrierSort && IsCastSort(to)) {', '      if (from == CarrierSort && to is "int" or "bool") {'),
  ('cast-bv-sort-unrecognized', V, '&& width > 0 && Sort(width) == sort;', '&& width < 0;'),
]
M += CAST_MUTATIONS
# The semantic controls first, so a mutation is reported by the soundness or completeness control that kills it;
# the structural control of the lowered text last.
CAST_TESTS = [('Source/DafnyDriver.Test', 'B3LoweringTests.' + name) for name in (
  'AnInstanceAtRealOrABitVectorHasNoReverseCast', 'NothingBeyondTheCarrierCasts', 'CarrierCastsAtRealAndBitVectors',
  'NothingBeyondTheMapsAtNativeTypeVariablesHolds', 'MapsAtNativeTypeVariables',
  'CarrierCastsAreDeclaredPerSortWithTheLeftInverseOnly')]
# P7 M4: maps over a type variable at a native type, read and written through the map sort's carrier view.
MAP_MUTATIONS = [
  ('map-select-definition-dropped', L,
   '$"({read} == {Cast($"{view.Select}({m}, {encoded})", view.Result, map.Result)!}))");', '"(true))");'),
  ('map-store-definition-dropped', L,
   '$"({written} == {view.Store}({m}, {encoded}, {Cast(v, map.Result, view.Result)!})))");', '"(true))");'),
  ('map-view-read-back-unguarded', L, 'var readBackLaw = native == null ?', 'var readBackLaw = true ?'),
  ('map-view-read-other-dropped', L, 'for (var n = 0; n < indexes.Count; n++) {\n        typeDeclarations.Add($"axiom (forall {m}: {sort}',
   'for (var n = 0; !select.Contains("selectU") && n < indexes.Count; n++) {\n        typeDeclarations.Add($"axiom (forall {m}: {sort}'),
  ('map-view-index-uncast', L, '            var componentType = i <= map.Indexes.Count ? view.Indexes[i - 1] : view.Result;',
   '            var componentType = i <= map.Indexes.Count ? component : view.Result;'),
  ('map-at-native-unsupported', L, '          if (!components.Contains(Symbols.CarrierSort)) {',
   '          if (components.Contains(Symbols.CarrierSort)) { return Fail("a map at a native type variable"); }\n          if (true) {'),
  ('map-lambda-view-unused', L, 'if (Components(origin.Type) is { } components && components.Contains(Symbols.CarrierSort)) {',
   'if (Components(origin.Type) is { } components && false) {'),
]
M += MAP_MUTATIONS
# The semantic controls first, the structural control of the lowered text last.
MAP_TESTS = [('Source/DafnyDriver.Test', 'B3LoweringTests.' + name) for name in (
  'NothingBeyondTheMapsAtNativeTypeVariablesHolds', 'MapsAtNativeTypeVariables',
  'ALambdaAtANativeTypeVariableReadsTheCarrierView', 'AMapAtANativeTypeVariableHasACarrierView')]
BITVECTOR_MUTATIONS = [
  ('bv-sort-missing', L, '      if (expanded is { IsBv: true, BvBits: > 0 } bv) { return B3BitVectors.Sort(bv.BvBits); }\n', ''),
  ('bv-sort-zero-admitted', L, 'if (expanded is { IsBv: true, BvBits: > 0 } bv)', 'if (expanded is { IsBv: true } bv)'),
  ('bv-literal-truncated', V, 'var value = literal.Value.ToBigInteger;', 'var value = literal.Value.ToBigInteger % (1L << 32);'),
  ('bv-extract-end-inclusive', L, 'B3BitVectors.Extract(extract.End - 1,', 'B3BitVectors.Extract(extract.End,'),
  ('bv-concat-operands-reversed', V, '$"@concat({high}, {low})"', '$"@concat({low}, {high})"'),
  ('bv-builtin-call-dropped', L, 'when BitVectorAttribute(function) is { } attribute:',
   'when BitVectorAttribute(function) is { } attribute && function.Name == "":'),
  ('bv-builtin-dependency-dropped', L, '          symbols.UseBuiltin(function);\n', ''),
  ('bv-captures-skip-extract', L, '          Walk(extract.Bitvector, bound, inOld, result);\n', ''),
  ('bv-captures-skip-concat-high', L, '          Walk(concat.E0, bound, inOld, result);\n', ''),
  ('bv-captures-skip-concat-low', L, '          Walk(concat.E1, bound, inOld, result);\n', ''),
  ('bv-type-instances-skip-extract', L, '          Walk(extract.Bitvector, calls);\n', ''),
  ('bv-type-instances-skip-concat-high', L, '          Walk(concat.E0, calls);\n', ''),
  ('bv-type-instances-skip-concat-low', L, '          Walk(concat.E1, calls);\n', ''),
  ('bv-triggers-skip-extract', L, '          WalkTriggers(extract.Bitvector, result);\n', ''),
  ('bv-triggers-skip-concat-high', L, '          WalkTriggers(concat.E0, result);\n', ''),
  ('bv-triggers-skip-concat-low', L, '          WalkTriggers(concat.E1, result);\n', ''),
  ('bv-symbols-skip-extract', L, '          Walk(extract.Bitvector, symbols);\n', ''),
  ('bv-symbols-skip-concat-high', L, '          Walk(concat.E0, symbols);\n', ''),
  ('bv-symbols-skip-concat-low', L, '          Walk(concat.E1, symbols);\n', ''),
  ('bv-builtin-other-attribute-ignored', V, 'B3Attributes.Rejection(function.Attributes, attribute) != null', 'false'),
  ('bv-builtin-width-unchecked', V, 'widths[0] == widths[1]', 'true'),
  ('bv-builtin-comparison-result-unchecked', V, 'EqualWidths(widths) && sort == "bool"', 'EqualWidths(widths)'),
  ('bv-builtin-int2bv-index-unchecked', V, 'index == resultWidth &&', ''),
  ('bv-builtin-extract-index-unchecked', V, 'high < operandWidth && ', ''),
  ('bv-builtin-unknown-accepted', V, '      return null;\n    }\n    var low = indexed.Groups[3];',
   '      return arguments[0];\n    }\n    var low = indexed.Groups[3];'),
  ('bv-rotate-unsafe-width-admitted', V, 'if ((resultWidth & (resultWidth - 1)) != 0) {', 'if (false) {'),
  ('bv-rotate-count-not-reduced', V, '@bvurem({count}, {bits})', '{count}'),
  ('bv-rotate-uses-same-shift-twice', V, 'var second = left ? "bvlshr" : "bvshl";', 'var second = first;'),
  ('bv-type-resolves-as-int', D + 'Ast/TypeResolver.dfy', 'return Success(BitVectorType(width.value));', 'return Success(IntType);'),
  ('bv-type-width-collapsed', D + 'RawAst/Types.dfy', 'Some(Strings.ToNat(digits))', 'Some(1)'),
  ('bv-resolver-accepts-custom-literal', D + 'Ast/ExprResolver.dfy', ' || typ.BitVectorType?', ''),
  ('bv-literal-allows-overflow', D + 'RawAst/Types.dfy', 'else if width == 0 then false', 'else if width == 0 then true'),
  ('bv-checker-accepts-untyped', D + 'Ast/TypeChecker.dfy', 'if result.None? {\n            return Failure("invalid bitvector signature',
   'if result.None? { return Success(BoolType); }\n          if false {\n            return Failure("invalid bitvector signature'),
  ('bv-typing-reports-int', D + 'Ast/Ast.dfy', 'if result.Some? then result.value else BoolType', 'IntType'),
  ('bv-static-check-allows-ill-typed', D + 'Ast/TypeChecker.dfy',
   'BitVectorResult(bv,\n              if |args| > 0 then args[0].ExprType() else BoolType,\n              if |args| > 1 then args[1].ExprType() else BoolType).Some?',
   'true'),
  ('bv-parser-allows-width-zero', D + 'Parser/Parser.dfy', 'else FailWith("bitvector width must be positive")', 'else Nothing.M<Types.BitWidth>(_ => 1)'),
  ('bv-parser-swaps-extract-indices', D + 'Parser/Parser.dfy', 'Extract(indices.0, indices.1)', 'Extract(indices.1, indices.0)'),
  ('bv-parser-drops-literal-magnitude', D + 'Parser/Parser.dfy', 'BvLiteral(indices.0, indices.1)', 'BvLiteral(indices.0, 0)'),
  ('bv-raw-printer-omits-prefix-form', D + 'RawAst/Printer.dfy', '} else if op.BitVector? {', '} else if false {'),
  ('bv-resolved-printer-omits-prefix-form', D + 'Ast/ResolvedPrinter.dfy', '} else if op.BitVector? {', '} else if false {'),
  ('bv-expression-printer-omits-prefix-form', D + 'Ast/Ast.dfy', 'else if op.BitVector? then', 'else if false then'),
  ('bv-incarnation-uses-int', D + 'Verifier/Incarnations.dfy', 'case BitVectorType(width) => r := SBitVector(width);', 'case BitVectorType(width) => r := SInt;'),
  ('bv-smt-sort-width-lost', D + 'Solver/SolverExpr.dfy', 'S("BitVec"), S(Int2String(width))', 'S("BitVec"), S("1")'),
  ('bv-smt-literal-magnitude-lost', D + 'Solver/RSolver.dfy', '"(_ bv" + Int2String(value)', '"(_ bv" + "0"'),
  ('bv-smt-extract-uses-wrong-index', D + 'Solver/RSolver.dfy', '"(_ extract " + Int2String(high)', '"(_ extract " + Int2String(high + 1)'),
  ('bv-smt-int2bv-uses-wrong-width', D + 'Solver/RSolver.dfy', '"(_ int_to_bv " + Int2String(width)', '"(_ int_to_bv " + Int2String(width + 1)'),
  ('bv-smt-unsigned-conversion-signed', D + 'Solver/RSolver.dfy', 'then "ubv_to_int"', 'then "sbv_to_int"'),
]
M += BITVECTOR_MUTATIONS

# P9 structured logs. Each mutant has a control at the narrowest layer that observes the change.
LOGGER = 'Source/DafnyDriver/B3/B3VerificationLogger.cs'
LOG_COMMAND = 'Source/DafnyDriver/Commands/VerifyCommand.cs'
LOG_FORMAT_CONTROL = 'B3BackendTests.LogsMatchNativeUnitsAcrossModules'
LOG_STATUS_CONTROL = 'B3BackendTests.LogsWorkerStatusAndCompleteResourceTotals'
LOG_METRIC_CONTROL = 'SolverSessionTests.ReadsTheCumulativeResourceCounter'
LOG_MUTATIONS = [
  ('logs-gated', B, 'CommonOptionBag.NoTimeStampForCoverageReport,',
   'CommonOptionBag.NoTimeStampForCoverageReport, CommonOptionBag.VerificationLogFormat,', LOG_FORMAT_CONTROL),
  ('logs-route-native', LOG_COMMAND, 'if (B3Options.Selected(cliCompilation.Options)) {',
   'if (false) {', LOG_FORMAT_CONTROL),
  ('logs-dropped', LOG_COMMAND, 'logger.Report(work);', '_ = work;', LOG_FORMAT_CONTROL),
  ('logs-console-not-flushed', LOGGER, 'using var writer = output.StatusWriter();',
   'var writer = output.StatusWriter();', 'B3BackendTests.LogsJsonToConsole'),
  ('logs-lost-location', LOGGER, 'token.Uri.LocalPath, token.line, token.col, outcome.ToString()',
   'token.Uri.LocalPath, 0, 0, outcome.ToString()', LOG_FORMAT_CONTROL),
  ('logs-lost-duration', B, 'Stopwatch.GetElapsedTime(started)', 'TimeSpan.Zero', LOG_FORMAT_CONTROL),
  ('logs-count-missing-is-zero', B, 'Obligations.Any(o => o.ResourceCount == null)) { return null; }',
   'Obligations.Any(o => o.ResourceCount == null)) { return 0; }', LOG_STATUS_CONTROL),
  ('logs-count-only-one-session', B, 'Obligations.Sum(o => (decimal)o.ResourceCount!.Value)',
   'Obligations[0].ResourceCount!.Value', LOG_STATUS_CONTROL),
  ('logs-unknown-reported-as-failure', B, 'DafnyB3.Outcome.Unknown => VerificationOutcome.Inconclusive,',
   'DafnyB3.Outcome.Unknown => VerificationOutcome.Failed,', LOG_STATUS_CONTROL),
  ('logs-timeout-reported-as-tool-error', B, 'DafnyB3.Outcome.Timeout => VerificationOutcome.Timeout,',
   'DafnyB3.Outcome.Timeout => VerificationOutcome.ToolError,', LOG_STATUS_CONTROL),
  ('logs-unsupported-reported-as-proof', B, 'if (Unsupported != null) { return VerificationOutcome.Unsupported; }',
   'if (Unsupported != null) { return VerificationOutcome.Verified; }', 'B3BackendTests.LogsUnsupportedAndUnavailableMetrics'),
  ('logs-worker-error-reported-as-unsupported', B, '_ => VerificationOutcome.ToolError',
   '_ => VerificationOutcome.Unsupported', LOG_STATUS_CONTROL),
  ('logs-csv-missing-as-zero', LOGGER, 'var resource = row.ResourceCount?.ToString(CultureInfo.InvariantCulture) ?? "unavailable";',
   'var resource = row.ResourceCount?.ToString(CultureInfo.InvariantCulture) ?? "0";',
   'B3BackendTests.LogsUnsupportedAndUnavailableMetrics'),
  ('logs-trx-everything-passes', LOGGER,
   'row.Outcome is nameof(VerificationOutcome.Verified) or nameof(VC.VcOutcome.Correct)', 'true', LOG_FORMAT_CONTROL),
  ('logs-trx-report-time-replaces-start', LOGGER, 'test.StartTime = startTime;', 'test.StartTime = DateTimeOffset.UtcNow;',
   LOG_FORMAT_CONTROL),
  ('logs-replace-existing-files', LOGGER, 'FileMode.CreateNew', 'FileMode.Create',
   'B3BackendTests.LogsNeverOverwriteAnExistingFile'),
  ('logs-counter-wrong-key', 'Source/DafnyB3.Solver/SolverSession.cs', 'Text: ":rlimit-count"', 'Text: ":memory"', LOG_METRIC_CONTROL),
  ('logs-counter-zero-accepted', 'Source/DafnyB3.Solver/SolverSession.cs', 'out var count) && count > 0',
   'out var count)', LOG_METRIC_CONTROL),
  ('logs-worker-skips-counter', 'Source/DafnyB3.Worker/B3Runner.cs', 'brokers is [{ Interruption: null, Session.Poisoned: false } broker]',
   'brokers is [{ Interruption: null, Session.Poisoned: true } broker]', LOG_FORMAT_CONTROL),
  ('logs-worker-drops-counter', 'Source/DafnyB3.Worker/Program.cs', 'result.Outcome, 0, result.ResourceCount',
   'result.Outcome, 0', LOG_FORMAT_CONTROL),
  ('logs-client-drops-counter', 'Source/DafnyB3.Protocol/WorkerClient.cs', 'outcomes, receipt, ledger.ResourceCount',
   'outcomes, receipt', LOG_STATUS_CONTROL),
  ('logs-client-accepts-invalid-counter', 'Source/DafnyB3.Protocol/Protocol.cs', '            response.ResourceCount is <= 0 ||\n',
   '', LOG_STATUS_CONTROL),
  ('logs-client-accepts-contradictory-outcome', 'Source/DafnyB3.Protocol/Protocol.cs',
   '            (request.Version == Protocol.SourceVersion && response.Outcome != outcomes[request.UnitId]) ||\n',
   '', LOG_STATUS_CONTROL),
]
M += [mutation[:4] for mutation in LOG_MUTATIONS]
LOG_CONTROLS = {name: test for name, _, _, _, test in LOG_MUTATIONS}

# P9 M3: the compiling commands verify with the selected backend. Each mutant has its narrowest control.
PV = 'Source/DafnyDriver/B3/B3ProgramVerification.cs'
SC = 'Source/DafnyDriver/Legacy/SynchronousCliCompilation.cs'
PROPAGATION_E2E = 'Source/DafnyB3.Test'
PROPAGATION_UNIT = 'Source/DafnyDriver.Test'
PROPAGATION_MUTATIONS = [
  ('propagation-native-verifier', SC, '          if (b3) {\n', '          if (false) {\n',
   (PROPAGATION_E2E, 'B3BackendTests.CompilingCommandsTakeTheB3Verdict')),
  ('propagation-compiling-commands-rejected', B,
   'command.Name is "verify" or "build" or "run" or "test" or "server" || IsTranslateTarget(command);',
   'command.Name is "verify" or "server";',
   (PROPAGATION_E2E, 'B3BackendTests.CompilingCommandsVerifyWithB3BeforeCompiling')),
  ('propagation-translate-unregistered', CLI, 'if (command.Name == "translate") {', 'if (false) {',
   (PROPAGATION_E2E, 'B3BackendTests.CompilingCommandsVerifyWithB3BeforeCompiling')),
  ('propagation-failure-compiled', PV, '        verified &= work.Result.IsVerified;\n', '',
   (PROPAGATION_E2E, 'B3BackendTests.CompilingCommandsVerifyWithB3BeforeCompiling')),
  ('propagation-diagnostics-dropped', PV, '        reporter.MessageCore(diagnostic);', '',
   (PROPAGATION_E2E, 'B3BackendTests.CompilingCommandsVerifyWithB3BeforeCompiling')),
  ('propagation-capacity-per-module', PV, 'VerifyModuleAsync(options, configuration, module.Item2)',
   'VerifyModuleAsync(options, B3Configuration.For(options), module.Item2)',
   (PROPAGATION_E2E, 'B3BackendTests.WorkerCapacityIsSharedAcrossModules')),
  ('propagation-non-proof-counted-verified', PV,
   '        // Unsupported, cancelled and tool-error outcomes cannot disappear as success.\n        statistics.SolverExceptionCount++;',
   '        statistics.VerifiedCount++;', (PROPAGATION_E2E, 'B3BackendTests.CompilingCommandsReportEveryNonProof')),
  ('propagation-timeout-counted-verified', PV, '        statistics.TimeoutCount++;', '        statistics.VerifiedCount++;',
   (PROPAGATION_E2E, 'B3BackendTests.CompilingCommandsReportEveryNonProof')),
  ('propagation-preparation-failure-verified', PV, '      if (module.PreparationError is { } error) {\n        verified = false;',
   '      if (module.PreparationError is { } error) {', (PROPAGATION_UNIT, 'B3ProgramVerificationTests')),
  ('propagation-preparation-failure-silent', PV,
   '        reporter.Error(MessageSource.Verifier, Microsoft.Dafny.Token.Cli,\n'
   '          $"The B3 backend could not prepare module {moduleName}: {error.Message}");', '',
   (PROPAGATION_UNIT, 'B3ProgramVerificationTests')),
  ('propagation-run-failure-verified', PV, 'new VerificationWorkResult(VerificationOutcome.ToolError,',
   'new VerificationWorkResult(VerificationOutcome.Verified,', (PROPAGATION_UNIT, 'B3ProgramVerificationTests')),
  ('propagation-incomplete-run-accepted', PV, 'throw new InvalidOperationException("the B3 work item ended without a result");',
   'return new VerificationWorkItemResult(work, new VerificationWorkResult(VerificationOutcome.Verified));',
   (PROPAGATION_UNIT, 'B3ProgramVerificationTests')),
  ('propagation-logs-native', SC, '      } else if (DafnyB3.Backend.B3Options.Selected(options)) {\n        // The B3 log',
   '      } else if (false) {\n        // The B3 log', (PROPAGATION_E2E, 'B3BackendTests.CompilingCommandsHonorTheEffectiveBackend')),
  ('propagation-logs-dropped', SC, '            B3Results.AddRange(b3Result.WorkResults);', '',
   (PROPAGATION_E2E, 'B3BackendTests.CompilingCommandsHonorTheEffectiveBackend')),
  ('propagation-log-error-ignored', SC, '          exitValue = ExitValue.PREPROCESSING_ERROR;\n        }\n      } else if',
   '        }\n      } else if', (PROPAGATION_E2E, 'B3BackendTests.CompilingCommandsNeverOverwriteALog')),
  ('propagation-modular-library-accepted', SC, 'if (b3 && options.Backend is LibraryBackend &&',
   'if (false && options.Backend is LibraryBackend &&',
   (PROPAGATION_E2E, 'B3BackendTests.ALibraryWithAModularTerminationRecordNeedsNativeVerification')),
  ('propagation-progress-accepted', B, 'if (command.Name != "verify" && requested(CommonOptionBag.ProgressOption) &&',
   'if (false && requested(CommonOptionBag.ProgressOption) &&',
   (PROPAGATION_E2E, 'B3BackendTests.CompilingCommandsRejectNativeOnlyOptions')),
]
# P9 M4: the language server verifies with each project's backend, and caches never cross backends.
IB = 'Source/DafnyDriver/B3/B3IdeVerificationBackends.cs'
IV = 'Source/DafnyLanguageServer/Workspace/IdeVerificationBackend.cs'
PM = 'Source/DafnyLanguageServer/Workspace/ProjectManager.cs'
PMD = 'Source/DafnyLanguageServer/Workspace/ProjectManagerDatabase.cs'
LSE = 'Source/DafnyLanguageServer/Language/LanguageServerExtensions.cs'
IS = 'Source/DafnyLanguageServer/Workspace/IdeState.cs'
NP = 'Source/DafnyLanguageServer/Workspace/NotificationPublisher.cs'
HV = 'Source/DafnyLanguageServer/Handlers/DafnyHoverHandler.cs'
CE = 'Source/DafnyLanguageServer/Handlers/Custom/DafnyCounterExampleHandler.cs'
VPP = 'Source/DafnyCore/Pipeline/Verification/VerificationPreparationPipeline.cs'
IDE_LS = 'Source/DafnyLanguageServer.Test'
IDE_UNIT = 'Source/DafnyDriver.Test'
IDE_CACHE = 'Source/DafnyCore.Test'
LST = 'B3LanguageServerTest.'
IDE_MUTATIONS = [
  ('ide-project-backend-ignored', IB, 'var b3 = B3Options.Selected(options);', 'var b3 = false;',
   (IDE_LS, LST + 'ChangingTheProjectBackendChangesTheVerdictSource')),
  ('ide-gate-bypassed', IB, 'if (B3Options.CapabilityConflict(options, Server.Value, Requested) is { } conflict) {',
   'if (B3Options.CapabilityConflict(options, Server.Value, Requested) is { } conflict && false) {',
   (IDE_UNIT, 'B3IdeVerificationBackendsTests')),
  ('ide-native-only-server-options-accepted', IB, 'if (nativeOnly.Count != 0) {', 'if (false) {',
   (IDE_UNIT, 'B3IdeVerificationBackendsTests')),
  ('ide-solver-unconfigured', IB, 'if (B3Options.ConfigureSolver(options) is { } solverConflict) {',
   'if (B3Options.ConfigureSolver(options) is { } solverConflict && false) {', (IDE_LS, LST + 'ARejectedSelectionVerifiesNothing')),
  ('ide-explicit-backend-ignored', IB, '      return explicitServerOptions.Contains(option);\n', '      return false;\n',
   (IDE_LS, LST + 'AnExplicitServerSelectionOverridesTheProjectFile')),
  ('ide-explicit-native-keeps-project-worker', IB,
   '(explicitServerOptions.Contains(option) || serverSelectsNativeExplicitly)', 'explicitServerOptions.Contains(option)',
   (IDE_UNIT, 'B3IdeVerificationBackendsTests')),
  ('ide-server-command-rejected', B, 'command.Name is "verify" or "build" or "run" or "test" or "server"',
   'command.Name is "verify" or "build" or "run" or "test"', (IDE_LS, LST + 'B3ProvesTheCorrectAndReportsTheFailing')),
  ('ide-server-value-ignored', PM, 'if (backends.ServerValuePrevails(option)) {', 'if (false) {',
   (IDE_LS, LST + 'AnExplicitServerSelectionOverridesTheProjectFile')),
  ('ide-backend-errors-dropped', PM, '      errors.Error(MessageSource.Project, project.StartingToken, error);\n', '',
   (IDE_LS, LST + 'ARejectedSelectionVerifiesNothing')),
  ('ide-backend-warnings-dropped', PM, '      errors.Warning(MessageSource.Project, "", project.StartingToken, warning);\n', '',
   (IDE_LS, LST + 'TheDisabledFeaturesAreNamedAndCounterexamplesAreRefused')),
  ('ide-native-server-verifies-b3', IV, '    if (VerificationBackendOptions.SelectsB3(projectOptions)) {\n      return',
   '    if (false) {\n      return', (IDE_LS, 'NativeOnlyLanguageServerTest')),
  ('ide-native-compilation', LSE, 'if (!backend.IsNative || backend.Errors.Count != 0) {', 'if (false) {',
   (IDE_LS, LST + 'ChangingTheProjectBackendChangesTheVerdictSource')),
  ('ide-neutral-diagnostics-dropped', IS, '      diagnostics = NeutralDiagnostics(options, previousState.Uri, verificationUpdate.CanVerify,\n'
   '        verificationUpdate.VerificationTask, neutral.Result).Select(d => d.ToLspDiagnostic()).ToList();',
   '      diagnostics = [];', (IDE_LS, LST + 'B3ProvesTheCorrectAndReportsTheFailing')),
  ('ide-native-gutter-for-b3', NP, 'var verificationStatusGutter = IdeVerificationBackend.SelectsNative(state.Input.Options)',
   'var verificationStatusGutter = true', (IDE_LS, LST + 'SwitchingToB3ClearsTheNativeLineStatus')),
  ('ide-native-hover-for-b3', HV, 'if (!IdeVerificationBackend.SelectsNative(state.Input.Options)) {', 'if (false) {',
   (IDE_LS, LST + 'TheDisabledFeaturesAreNamedAndCounterexamplesAreRefused')),
  ('ide-counterexamples-answered', CE, 'if (projectManager is { Backend.IsNative: false }) {', 'if (false) {',
   (IDE_LS, LST + 'TheDisabledFeaturesAreNamedAndCounterexamplesAreRefused')),
  ('ide-cancel-not-stale', B, '        statuses.OnNext(new VerificationWorkStale());\n', '',
   (IDE_LS, LST + 'CancellingARunningB3SymbolLeavesItStale')),
  ('ide-cancelled-run-blocks-the-next', B, 'if (latest is { Cancellation.IsCancellationRequested: false }) {', 'if (latest != null) {',
   (IDE_LS, LST + 'AVerificationRequestedRightAfterACancellationIsNotLost')),
  ('ide-queued-run-does-not-wait', B, '          await cancelled.Ended.Task.WaitAsync(run.Cancellation.Token);\n', '',
   (IDE_UNIT, 'B3VerificationWorkTests')),
  ('ide-queued-run-ends-early', B, '        if (cancelled != null) { await cancelled.Ended.Task; }\n', '',
   (IDE_UNIT, 'B3VerificationWorkTests')),
  ('ide-superseded-run-kept', PMD, '              retired.Dispose();\n', '',
   (IDE_LS, LST + 'AProjectChangeRetiresTheRunningVerificationOfTheOtherBackend')),
  ('cache-backend-guard-dropped', VPP, '    if (backend != VerificationBackendOptions.Native) {\n      return null;\n    }\n', '',
   (IDE_CACHE, 'PersistentCacheBackendTests')),
  ('cache-request-backend-dropped', VPP, 'request.Capture, request.RequiresNativeTasks, request.AcceptsCachedIdeReports, request.Backend);',
   'request.Capture, request.RequiresNativeTasks, request.AcceptsCachedIdeReports);', (IDE_CACHE, 'PersistentCacheBackendTests')),
  ('cache-b3-request-native', B, '(options, configuration),\n      Backend: VerificationBackendOptions.B3);', '(options, configuration));', (IDE_UNIT, 'B3IdeVerificationBackendsTests')),
]
# The acceptance audit of P5 and P6 (issues 122 and 123): each mutation at a site that the audit's new controls
# guard, with the narrowest of those controls.
ACCEPT = ('Source/DafnyDriver.Test', 'B3LoweringTests.')
ACCEPTANCE_MUTATIONS = [
  ('accept-return-free-ensures-hoisted', L,
   '      foreach (var ensures in Implementation.Proc.Ensures) {\n        if (!ensures.Free) {\n          Site(',
   '      foreach (var free in Implementation.Proc.Ensures.Where(e => e.Free && e.CanAlwaysAssume())) { Assume(free.Condition, procedureEnvironment, free.Attributes); }\n'
   '      foreach (var ensures in Implementation.Proc.Ensures) {\n        if (!ensures.Free) {\n          Site(',
   (ACCEPT[0], ACCEPT[1] + 'FreeAndCheckedClausesKeepTheirOrder')),
  ('accept-call-free-requires-hoisted', L, '      var checkedTogether = new List<Expr>();\n',
   '      var checkedTogether = new List<Expr>();\n'
   '      foreach (var free in callee.Requires.Where(r => r.Free && r.CanAlwaysAssume())) { Assume(free.Condition, environment, free.Attributes); }\n',
   (ACCEPT[0], ACCEPT[1] + 'FreeAndCheckedClausesKeepTheirOrder')),
  ('accept-entry-free-requires-dropped', L,
   'foreach (var requires in procedure.Requires) { Assume(requires.Condition, procedureEnvironment, requires.Attributes); }',
   'foreach (var requires in procedure.Requires.Where(r => !r.Free)) { Assume(requires.Condition, procedureEnvironment, requires.Attributes); }',
   (ACCEPT[0], ACCEPT[1] + 'FreeAndCheckedClausesKeepTheirOrder')),
  ('accept-assignment-sequential', L, 'if (value != null && assign.Lhss.Count > 1) {', 'if (false) {',
   (ACCEPT[0], ACCEPT[1] + 'ASimultaneousAssignmentReadsEveryValueFirst')),
  ('accept-aggregate-last-only', B,
   'public VerificationOutcome Outcome => Obligations.Any(o => IsFailure(o.Outcome))\n    ? VerificationOutcome.Failed : StructuredOutcome;',
   'public VerificationOutcome Outcome => Obligations.TakeLast(1).Any(o => IsFailure(o.Outcome))\n    ? VerificationOutcome.Failed : VerificationOutcome.Verified;',
   (ACCEPT[0], ACCEPT[1] + 'AnEarlierFailureOfAnySiteKindStaysInTheAggregate')),
  ('accept-nondeterministic-else-dropped', L,
   '      var elseFalls = ifCmd.ElseIf != null ? If(ifCmd.ElseIf, ends)\n',
   '      if (guard == null) { Line("assume false"); }\n      var elseFalls = guard == null ? false : ifCmd.ElseIf != null ? If(ifCmd.ElseIf, ends)\n',
   (ACCEPT[0], ACCEPT[1] + 'NoBranchDropsAFailingPath')),
  ('accept-else-if-chain-truncated', L, 'var elseFalls = ifCmd.ElseIf != null ? If(ifCmd.ElseIf, ends)\n',
   'var elseFalls = ifCmd.ElseIf != null ? If(new IfCmd(ifCmd.ElseIf.tok, ifCmd.ElseIf.Guard, ifCmd.ElseIf.Thn, null, null), ends)\n',
   (ACCEPT[0], ACCEPT[1] + 'NoBranchDropsAFailingPath')),
  ('accept-guarded-then-vacuous', L, '      Arm(guard == null ? "choose {" : $"if {guard} {{", ifCmd.Guard, true);\n',
   '      Arm(guard == null ? "choose {" : $"if {guard} {{", ifCmd.Guard, true);\n      if (guard != null) { Line("assume false"); }\n',
   (ACCEPT[0], ACCEPT[1] + 'ARarelyReachedAssertionIsChecked')),
  ('accept-free-invariant-on-entry', L, '        } else if (invariant is AssertCmd assert) {\n          Site(B3ObligationKind.InvariantEntry',
   '        } else if (invariant is not AssertCmd) {\n          Assume(invariant.Expr, variables, invariant.Attributes);\n'
   '        } else if (invariant is AssertCmd assert) {\n          Site(B3ObligationKind.InvariantEntry',
   (ACCEPT[0], ACCEPT[1] + 'AFreeInvariantIsAssumedAtTheHeadOnly')),
  ('accept-free-invariant-at-back-edge', L,
   '          foreach (var assert in loop.Invariants.OfType<AssertCmd>()) {\n            Site(B3ObligationKind.InvariantMaintained',
   '          foreach (var free in loop.Invariants.OfType<AssumeCmd>()) { Assume(free.Expr, variables, free.Attributes); }\n'
   '          foreach (var assert in loop.Invariants.OfType<AssertCmd>()) {\n            Site(B3ObligationKind.InvariantMaintained',
   (ACCEPT[0], ACCEPT[1] + 'AFreeInvariantIsAssumedAtTheHeadOnly')),
  ('accept-loop-globals-kept', L, 'var havocked = cut.Targets.Where(variables.ContainsKey).ToList();',
   'var havocked = cut.Targets.Where(t => variables.ContainsKey(t) && !globals.ContainsKey(t)).ToList();',
   (ACCEPT[0], ACCEPT[1] + 'AFreeInvariantIsAssumedAtTheHeadOnly')),
  ('accept-jump-to-end-dropped', L, 'falls = falls || regions[next].Region.Exited;',
   'falls = falls || regions[next].Region.Exited && i < blocks.Count - 1;',
   (ACCEPT[0], ACCEPT[1] + 'APostconditionIsCheckedAtTheEndReachedByAJump')),
]
PROPAGATION_MUTATIONS += ACCEPTANCE_MUTATIONS
PROPAGATION_MUTATIONS += IDE_MUTATIONS
# P9 M5: a project dependency is verified with its own effective backend, through the gate of the invoked command.
DEP = 'Source/DafnyDriver/B3/B3Dependencies.cs'
DEP_MATRIX = (PROPAGATION_E2E, 'B3BackendTests.ProjectDependencyBuildsWithItsEffectiveBackend')
DEP_POSITIVE = (PROPAGATION_E2E, 'B3BackendTests.AProjectDependencyBuildsWithB3')
DEP_GATE = (PROPAGATION_E2E, 'B3BackendTests.AProjectDependencyIsGatedForB3')
DEPENDENCY_MUTATIONS = [
  ('dependency-backend-unconfigured', CLI,
   'if (B3Dependencies.Configure(options, dependencyOptions, dependencyProject) is { } conflict) {',
   'if (((string?)null) is { } conflict) {', DEP_MATRIX),
  ('dependency-cli-choice-unrecorded', CLI, 'new CliInvocation(command, command.Options.Where(FromCli).ToHashSet(),',
   'new CliInvocation(command, new HashSet<Option>(),', DEP_MATRIX),
  ('dependency-cli-choice-ignored', DEP, 'var backend = fromCli.Contains(B3Options.VerificationBackend) ?',
   'var backend = false ?', DEP_MATRIX),
  ('dependency-project-choice-ignored', DEP, ': ProjectValue(dependencyProject, B3Options.VerificationBackend) as string ??',
   ': null as string ??', DEP_MATRIX),
  ('dependency-inherits-b3', DEP,
   '      if (B3Options.Selected(dependencyOptions)) {\n        dependencyOptions.Options.OptionArguments[B3Options.VerificationBackend] = backend;\n      }\n',
   '', DEP_MATRIX),
  ('dependency-legacy-falls-back-native', DEP, '      return Unsupported;\n',
   '      dependencyOptions.Options.OptionArguments[B3Options.VerificationBackend] = VerificationBackendOptions.Native;\n'
   '      return null;\n', (PROPAGATION_E2E, 'B3BackendTests.TheLegacyCliRefusesAB3Dependency')),
  ('dependency-project-worker-ignored', DEP,
   'if (!fromCli.Contains(option) && ProjectValue(dependencyProject, option) is { } value) {',
   'if (!fromCli.Contains(option) && ProjectValue(dependencyProject, option) is { } value && value is null) {', DEP_POSITIVE),
  ('dependency-project-worker-overrides-cli', DEP,
   'if (!fromCli.Contains(option) && ProjectValue(dependencyProject, option) is { } value) {',
   'if (ProjectValue(dependencyProject, option) is { } value) {', DEP_POSITIVE),
  ('dependency-gate-bypassed', DEP,
   '    return B3Options.CapabilityConflict(dependencyOptions, invocation.Command,\n'
   '             option => fromCli.Contains(option) || invocation.ProjectOptionNames.Contains(option.Name) ||\n'
   '                       dependencyProject.Options.ContainsKey(option.Name)) ??\n           B3Options',
   '    return B3Options', DEP_GATE),
  ('dependency-gate-ignores-root-project', DEP, ' || invocation.ProjectOptionNames.Contains(option.Name) ||', ' ||', DEP_GATE),
  ('dependency-gate-ignores-own-project', DEP, ' ||\n                       dependencyProject.Options.ContainsKey(option.Name))',
   ')', DEP_GATE),
  ('dependency-gate-root-project-keys', DEP, '    dependencyOptions.DafnyProject = dependencyProject;\n', '', DEP_GATE),
  ('dependency-solver-unconfigured', DEP, ' ??\n           B3Options.ConfigureSolver(dependencyOptions);', ';', DEP_GATE),
  ('dependency-library-solver-unrecorded', SC, '            options.ProcessSolverOptions(dafnyProgram.Reporter, Token.Cli);\n', '',
   DEP_POSITIVE),
]
PROPAGATION_MUTATIONS += DEPENDENCY_MUTATIONS
M += [mutation[:4] for mutation in PROPAGATION_MUTATIONS]
PROPAGATION_CONTROLS = {name: control for name, _, _, _, control in PROPAGATION_MUTATIONS}

# Issue 767: deep nesting (a string literal of n characters is a term nested n levels deep). Outgoing SMT
# commands are parsed without the response bounds, and the lowering runs on a stack of its own. B3 in the
# worker runs on a stack of its own too: the worker-stack- mutations above cover it.
DEEP_NESTING_MUTATIONS = [
  ('smt-command-depth-limit', 'Source/DafnyB3.Solver/SExpr.cs',
   'maxBytes: null, maxDepth: null', 'maxBytes: null, maxDepth: DefaultMaxDepth',
   ('Source/DafnyB3.Test', 'SmtReaderTests.DeepCommandsRoundTrip')),
  ('smt-command-byte-limit', 'Source/DafnyB3.Solver/SExpr.cs',
   'maxBytes: null, maxDepth: null', 'maxBytes: DefaultMaxBytes, maxDepth: null',
   ('Source/DafnyB3.Test', 'SmtReaderTests.LargeCommandsRoundTrip')),
  ('smt-broker-parses-commands-as-responses', 'Source/DafnyB3.Worker/SolverBroker.cs',
   'SmtReader.ParseCommand(command)', 'SmtReader.ParseSingle(command)',
   ('Source/DafnyB3.Test', 'SolverBrokerTests.DeeplyNestedCommandsAreDecided')),
  ('smt-session-parses-commands-as-responses', 'Source/DafnyB3.Solver/SolverSession.cs',
   'SmtReader.ParseCommand(text)', 'SmtReader.ParseSingle(text)',
   ('Source/DafnyB3.Test', 'SolverBrokerTests.DeeplyNestedCommandsAreDecided')),
  ('lowering-on-default-stack', 'Source/DafnyDriver/B3/B3VerificationBackend.cs',
   'LoweringStackBytes = 256 << 20', 'LoweringStackBytes = 0',
   ('Source/DafnyDriver.Test', 'B3LoweringTests.ADeeplyNestedTermIsLoweredWhole')),
]
M += [mutation[:4] for mutation in DEEP_NESTING_MUTATIONS]
DEEP_NESTING_CONTROLS = {name: control for name, _, _, _, control in DEEP_NESTING_MUTATIONS}

SESSION = 'Source/DafnyB3.Solver/SolverSession.cs'
BROKER = 'Source/DafnyB3.Worker/SolverBroker.cs'
VERDICT = 'Source/DafnyB3.Worker/UnitVerdict.cs'
INTERRUPTED = 'SolverBrokerTests.AnInterruptionRestartsBeforeTheNextGoal'
RESTART_BOUND = 'SolverBrokerTests.RepeatedCancellationExhaustsTheRestartBudget'
PREAMBLE = 'SolverBrokerTests.AChangedPreambleCannotProveAfterRestart'
INCOMPLETE = 'SolverBrokerTests.AnIncompleteCheckCanBeFollowedByAProof'
INTERRUPTED_UNIT = 'UnitVerdictTests.AnInterruptionAlsoBlocksProofWhenNoFurtherGoalsWereRequested'
RECOVERY_MUTATIONS = [
  ('solver-continues-after-limit', BROKER, '        if (result.Interrupted) { Interrupt(result.Outcome); }', '', INTERRUPTED),
  ('solver-forwards-after-interruption', BROKER,
   '    if (needsRestart) {\n      if (restarts < MaxRestarts) { deferred.Enqueue(command); }\n      return;\n    }\n', '', INTERRUPTED),
  ('solver-skipped-goal-proved', BROKER, 'new GoalResult(goalId, Outcome.Unknown, null,',
   'new GoalResult(goalId, Outcome.Proved, null,', RESTART_BOUND),
  ('solver-limit-lost-during-cleanup', SESSION, 'result = interrupted ?? new GoalResult(goalId, error.Outcome,',
   'result = new GoalResult(goalId, error.Outcome,', INTERRUPTED),
  ('solver-canceled-is-tool-error', SESSION, 'return new SolverInterruptedException(CanceledOutcome);',
   'return new SolverException("Solver reported an error");', INTERRUPTED),
  ('solver-retires-on-any-unknown', BROKER, 'if (result.Interrupted) { Interrupt(result.Outcome); }',
   'if (result.Interrupted || result.Outcome == Outcome.Unknown) { Interrupt(result.Outcome); }', INCOMPLETE),
  ('solver-unit-ignores-interruption', VERDICT, 'if ((interruption ?? inconclusive) is { } other)',
   'if (inconclusive is { } other)', INTERRUPTED_UNIT),
  ('solver-restart-disabled', BROKER, '        if (needsRestart) { Resume(); }', '', INTERRUPTED),
  ('solver-restart-unbounded', BROKER, 'private const int MaxRestarts = 2;', 'private const int MaxRestarts = int.MaxValue;', RESTART_BOUND),
  ('solver-preamble-check-skipped', SESSION,
   '    if (preamble.Count != retired.preamble.Count ||\n'
   '        !preamble.Zip(retired.preamble).All(pair => pair.First.Bytes.AsSpan().SequenceEqual(pair.Second.Bytes))) {\n'
   '      throw new SolverException("Replayed solver preamble differs from the original");\n    }\n', '', PREAMBLE),
]
M += [mutation[:4] for mutation in RECOVERY_MUTATIONS]
RECOVERY_CONTROLS = {name: [('Source/DafnyB3.Test', test)] for name, _, _, _, test in RECOVERY_MUTATIONS}
RECOVERY_TESTS = [('Source/DafnyB3.Test', test) for test in
                  (INTERRUPTED, INCOMPLETE, INTERRUPTED_UNIT, RESTART_BOUND, PREAMBLE,
                   'SolverBrokerTests.ACommandCanceledBeforeTheFirstGoalIsReplayed',
                   'B3WorkerTests.ASolverLimitDoesNotBecomeAWorkerError')]

# Issue 741: no binder in a binding's right-hand side, a resource limit exhausted before the check, and the
# native return token where control falls off the end. Each mutant has its narrowest control.
SS = 'Source/DafnyB3.Solver/SolverSession.cs'
BINDINGS = ('Source/DafnyDriver.Test', 'B3LoweringTests.ABindingHoldsNoBinderInItsRightHandSide')
FALL_OFF = ('Source/DafnyDriver.Test', 'B3LoweringTests.AFallOff')
LIMIT_SESSION = ('Source/DafnyB3.Test', 'SolverSessionTests.AnExhaustedLimit')
LIMIT_WORKER = ('Source/DafnyB3.Test', 'B3WorkerTests.AnExhaustedLimitIsOutOfResourceThroughTheWorker')
ISSUE741_MUTATIONS = [
  ('binding-rhs-not-floated', L,
   'var lowering = ReferenceEquals(target, sink) ? this : new ExprLowering(symbols, environment, types, Root, typeBinder, old, target);',
   'var lowering = this;', BINDINGS),
  ('binding-let-body-not-floated', L, 'var body = new ExprLowering(symbols, inner, types, Root, old: old, sink: sink).Lower(let.Body);',
   'var body = new ExprLowering(symbols, inner, types, Root, old: old).Lower(let.Body);', BINDINGS),
  ('binding-old-not-floated', L, 'return new ExprLowering(symbols, inner, types, Root, typeBinder, old, sink).Lower(oldExpr.Expr);',
   'return new ExprLowering(symbols, inner, types, Root, typeBinder, old).Lower(oldExpr.Expr);', BINDINGS),
  ('binding-quantifier-bound', L, '      if (binder) { return $"({value})"; }\n', '', BINDINGS),
  ('binding-quantifier-unflagged', L, '      if (sink != null) { sink.Binder = true; }\n', '', BINDINGS),
  ('binding-floated-dropped', L, 'private string Close(LetSink target, string body) => ReferenceEquals(target, sink) ? body',
   'private string Close(LetSink target, string body) => true ? body', BINDINGS),
  ('limit-error-is-tool-error', SS, 'text.EndsWith(ResourceLimitError, StringComparison.Ordinal)', 'false', LIMIT_SESSION),
  ('limit-any-error-accepted', SS, 'text.EndsWith(ResourceLimitError, StringComparison.Ordinal)', 'true', LIMIT_SESSION),
  ('limit-unconfigured-accepted', SS, 'if (options.ResourceLimit != null &&\n        response is SList', 'if (response is SList', LIMIT_SESSION),
  ('limit-goal-is-tool-error', SS, 'when (exhaustion.ResourceLimit)', 'when (false)', LIMIT_SESSION),
  ('limit-ended-session-forgotten', SS, 'private SolverException Unusable() => exhausted', 'private SolverException Unusable() => false',
   LIMIT_SESSION),
  ('limit-broker-forgets', 'Source/DafnyB3.Worker/SolverBroker.cs',
   '      if (failure == null) { FailedAtResourceLimit = error is SolverException { ResourceLimit: true }; }\n', '', LIMIT_WORKER),
  ('limit-verdict-tool-error', 'Source/DafnyB3.Worker/UnitVerdict.cs',
   '      if (brokerFailedAtResourceLimit) { return new(Outcome.ResourceLimit, brokerFailure); }\n', '',
   ('Source/DafnyB3.Test', 'UnitVerdictTests.ABrokenSessionIsNeverAProof')),
  ('limit-runner-drops-flag', 'Source/DafnyB3.Worker/B3Runner.cs', 'broker.Failure, broker.FailedAtResourceLimit, broker.Interruption);',
   'broker.Failure, interruption: broker.Interruption);', LIMIT_WORKER),
  ('fall-off-at-end-curly', L, 'new ReturnCmd(fallOffs.FirstOrDefault() ?? owner.fallOffToken);',
   'new ReturnCmd(owner.fallOffToken);', FALL_OFF),
  ('fall-off-every-block-ends', L, 'falls = Block(blocks[i], ends && i == blocks.Count - 1, list.EndCurly);',
   'falls = Block(blocks[i], ends, list.EndCurly);', FALL_OFF),
  ('fall-off-loop-dropped', L, '      if (ends && guardExits) { fallOffs.Add(loop.tok); }\n', '', FALL_OFF),
  ('fall-off-break-dropped', L, '          if (innermost.Ends) { fallOffs.Add(breakCmd.tok); }\n', '', FALL_OFF),
  ('fall-off-if-dropped', L, '        fallOffs.Add(ifCmd.tok);\n        MarkReturnPath', '        MarkReturnPath',
   FALL_OFF),
  ('fall-off-empty-if-dropped', L, '          fallOffs.Add(ifCmd.Thn.EndCurly);\n', '', FALL_OFF),
]
M += [mutation[:4] for mutation in ISSUE741_MUTATIONS]
ISSUE741_CONTROLS = {name: control for name, _, _, _, control in ISSUE741_MUTATIONS}

# Issue 783: a quantifier over no variables is its body, and a map type without indexes is not modeled.
EMPTY_BINDER = ('Source/DafnyDriver.Test', 'B3LoweringTests.AQuantifierOverNoVariables')
EMPTY_BINDER_SITE = 'if (quantifier.Dummies.Count == 0) { return Lower(quantifier.Body); }'
ISSUE783_MUTATIONS = [
  ('empty-binder-emitted', L, EMPTY_BINDER_SITE, '', EMPTY_BINDER),
  ('empty-binder-forall-only', L, EMPTY_BINDER_SITE,
   'if (quantifier.Dummies.Count == 0 && quantifier is ForallExpr) { return Lower(quantifier.Body); }', EMPTY_BINDER),
  ('empty-binder-vacuous', L, EMPTY_BINDER_SITE,
   'if (quantifier.Dummies.Count == 0) { return quantifier is ForallExpr ? "true" : "false"; }', EMPTY_BINDER),
  ('empty-binder-body-not-floated', L, EMPTY_BINDER_SITE,
   'if (quantifier.Dummies.Count == 0) { return new ExprLowering(symbols, environment, types, Root, old: old).Lower(quantifier.Body); }',
   EMPTY_BINDER),
  ('map-without-indexes-modeled', L, 'if (map.Arguments.Count == 0) {', 'if (false) {',
   ('Source/DafnyDriver.Test', 'B3LoweringTests.AMapWithoutIndexesIsNotModeled')),
]
M += [mutation[:4] for mutation in ISSUE783_MUTATIONS]
ISSUE783_CONTROLS = {name: control for name, _, _, _, control in ISSUE783_MUTATIONS}

# Issue 789: calls of inline functions are expanded, in triggers too, within bounds.
INLINE = {name: ('Source/DafnyDriver.Test', 'B3LoweringTests.' + name) for name in [
  'InlineFunctionsAreExpandedInTriggers', 'InlineFunctionsAreExpandedWithoutCapture', 'IllegalExpandedPatternsAreDropped',
  'ExpandedPatternsAreThoseOfBoogie', 'ExpandedCallsSelectAxioms', 'ExpandedCallsSelectTypeInstances',
  'InlineExpansionIsBounded', 'InlineCyclesStayCalls']}
ISSUE789_MUTATIONS = [
  ('inline-never', L, 'if (function.Body == null) { return null; }', 'if (function != null) { return null; }',
   INLINE['InlineFunctionsAreExpandedInTriggers']),
  ('inline-kept-in-triggers', L, '!IsIdentity(inlined, nary) ? symbols.Inline(inlined) : null',
   '!IsIdentity(inlined, nary) && PatternTerm == null ? symbols.Inline(inlined) : null',
   INLINE['InlineFunctionsAreExpandedInTriggers']),
  ('inline-formals-swapped', L, 'formals[function.InParams[i]] = cast;',
   'formals[function.InParams[args.Count - 1 - i]] = cast;', INLINE['InlineFunctionsAreExpandedWithoutCapture']),
  ('inline-comparison-kept', L, 'if (op is "==" or "<==>" or "!=" && ReferenceEquals(nary, PatternTerm)) {', 'if (false) {',
   INLINE['ExpandedPatternsAreThoseOfBoogie']),
  ('inline-comparison-stripped-everywhere', L, 'if (op is "==" or "<==>" or "!=" && ReferenceEquals(nary, PatternTerm)) {',
   'if (op is "==" or "<==>" or "!=") {', INLINE['InlineFunctionsAreExpandedWithoutCapture']),
  ('inline-pattern-operators-unchecked', L, 'NotInPatterns.Any(part => term.Contains(part, StringComparison.Ordinal))',
   'false', INLINE['IllegalExpandedPatternsAreDropped']),
  ('inline-pattern-lone-variable', L, "terms.All(term => term.Contains('(') &&", 'terms.All(term =>',
   INLINE['IllegalExpandedPatternsAreDropped']),
  ('inline-pattern-misses-variable', L, 'bound.All(name => terms.Any(term => Mentions(term, name)));', 'true;',
   INLINE['IllegalExpandedPatternsAreDropped']),
  ('inline-use-unrecorded', L, 'used.Add(function);\n      RegisterInstance(instance, typeArguments);',
   'RegisterInstance(instance, typeArguments);', INLINE['ExpandedCallsSelectAxioms']),
  ('inline-instance-unrecorded', L, '      RegisterInstance(instance, typeArguments);\n', '',
   INLINE['ExpandedCallsSelectTypeInstances']),
  ('inline-body-unbounded', L, 'if (nodes > MaxInlinedNodes || ', 'if (', INLINE['InlineExpansionIsBounded']),
  ('inline-arguments-unbounded', L,
   'if (args.Select((arg, i) => inline.Uses[i] * arg!.Length).Sum() > MaxInlinedChars) { return null; }', '',
   INLINE['InlineExpansionIsBounded']),
  ('inline-cycle-expanded', L, ' && !ReachesItself(function) ? Measure(function) : null;', ' ? Measure(function) : null;',
   INLINE['InlineCyclesStayCalls']),
]
M += [mutation[:4] for mutation in ISSUE789_MUTATIONS]
ISSUE789_CONTROLS = {name: control for name, _, _, _, control in ISSUE789_MUTATIONS}

# Issue 747: a variable that stands for a quantifier keeps every right-hand side that reads it unbound, what is
# substituted is bounded, and a halt of the snapshot is named. Each mutant has its narrowest control.
SUBSTITUTION = ('Source/DafnyDriver.Test', 'B3LoweringTests.ASubstitutedRightHandSideIsBounded')
ISSUE747_MUTATIONS = [
  ('binding-substituted-quantifier-unflagged', L,
   "if (sink != null && value != null && ContainsQuantifier(value)) { sink.Binder = true; }", '', BINDINGS),
  ('binding-captured-quantifier-unflagged', L, '?? Read(capture) : Read(capture);',
   '?? environment.GetValueOrDefault(capture) : environment.GetValueOrDefault(capture);',
   ('Source/DafnyDriver.Test', 'B3LoweringTests.ACapturedQuantifierIsNotBoundUnderFreeVariableLifting')),
  ('binding-quantifier-in-pattern', L, 'return value == null || target.Binder ? null : Close(target, value);',
   'return value == null ? null : Close(target, value);',
   ('Source/DafnyDriver.Test', 'B3LoweringTests.ATriggerThatReadsASubstitutedQuantifierIsDropped')),
  ('binding-substitution-unbounded', L, 'return substituted && binder && value?.Length > LetSink.MaxSubstitutedChars', 'return false',
   SUBSTITUTION),
  ('halt-unnamed', 'Source/DafnyB3.Worker/B3Runner.cs',
   '$"B3 runtime failed in {error.TargetSite?.Name ?? "VerifyUnit"} ({error.GetType().Name})"', '"B3 halted"',
   ('Source/DafnyB3.Test', 'B3WorkerTests.AHaltOfTheSnapshotNamesTheMethodThatFailed')),
  ('silent-tool-error-unexplained', B, 'if (outcome == Outcome.ToolError && reason == null) {', 'if (false) {',
   ('Source/DafnyB3.Test', 'B3BackendTests.CompilingCommandsReportEveryNonProof')),
]
M += [mutation[:4] for mutation in ISSUE747_MUTATIONS]
ISSUE747_CONTROLS = {name: control for name, _, _, _, control in ISSUE747_MUTATIONS}

# Issue 788: a proven identity stays a function where a trigger needs it. Each mutant has its narrowest control.
ISSUE788_MUTATIONS = [
  ('literal-never-kept', L, 'while (needed.Count != 0) {', 'while (false) {', 'ACallAtALiteralIsUnrolled'),
  # The smaller design: the literal axiom is used, and its trigger matches every call.
  ('literal-erased-from-trigger', L, '      lowered = next;\n',
   '      lowered = next with { Program = next.Program.Replace("F.Lit(G.q1)", "G.q1") };\n',
   'ACallAtAnotherArgumentIsUnrolledOncePerLayer'),
  ('literal-one-round', L, '(var next, needed) = Lower(index, includeReturnPaths, erased);',
   '(var next, _) = Lower(index, includeReturnPaths, erased);\n      needed = new HashSet<Function>();',
   'AnIdentityIsKeptWhereverATriggerNeedsIt'),
  ('literal-overflow-not-erased', L, '      if (next.Program == null) { break; }\n', '',
   'AnIdentityBeyondTheSpecializationBoundsIsErased'),
  ('literal-not-a-root', L, 'Reachable(emitter.Symbols.Mentioned, B3Availability.AllRevealed)',
   'Reachable(emitter.Symbols.Used, B3Availability.AllRevealed)', 'ACallAtALiteralIsUnrolled'),
  ('literal-reflexive-axiom-needs-it', L, ' && !ErasesToReflexivity(axiom.Expr))', ')', 'AnIdentityNoTriggerNeedsIsErased'),
  ('literal-needed-by-any-trigger', L,
   'trigger.Overlaps(erased) && trigger.All(symbol => used.Contains(symbol) || erased.Contains(symbol))',
   'trigger.Overlaps(erased)', 'AnIdentityNoTriggerNeedsIsErased'),
]
M += [mutation[:4] for mutation in ISSUE788_MUTATIONS]
ISSUE788_CONTROLS = {name: ('Source/DafnyDriver.Test', 'B3LoweringTests.' + control)
                     for name, _, _, _, control in ISSUE788_MUTATIONS}

# Issue 792: a quantifier's weight, at each place that passes it on: dropped, constant, or another quantifier's.
OWN_WEIGHT = 'B3LoweringTests.EachQuantifierHasItsOwnWeight'
LAMBDA_WEIGHT = 'B3LoweringTests.ALambdasWeightIsReadAsNatively'
READ_WEIGHT = 'B3LoweringTests.AWeightIsReadAsNatively'
WEIGHT_TO_SOLVER = 'B3WorkerTests.AQuantifiersWeightReachesTheSolver'
NESTED_WEIGHTS = 'B3WorkerTests.NestedQuantifiersKeepTheirOwnWeights'
ISSUE792_MUTATIONS = [
  ('weight-not-lowered', L, '{Weight(quantifier.Attributes)}', '', OWN_WEIGHT),
  ('weight-lowered-constant', L, ' ? "" : $" weight {weight}";', ' ? "" : " weight 3";', OWN_WEIGHT),
  ('weight-lowered-from-the-inner', L, '{Weight(quantifier.Attributes)}',
   '{Weight((quantifier.Body as QuantifierExpr ?? quantifier).Attributes)}', OWN_WEIGHT),
  ('weight-default-lowered', L, 'return weight == 1 ? "" : ', 'return ', OWN_WEIGHT),
  ('weight-of-a-lambda-dropped', L, 'symbols.LambdaTemplates == null ? Weight(origin.Attributes) : ""', '""', LAMBDA_WEIGHT),
  ('weight-of-a-lambda-kept', L, 'symbols.LambdaTemplates == null ? Weight(origin.Attributes) : ""',
   'Weight(origin.Attributes)', LAMBDA_WEIGHT),
  ('weight-out-of-range', L, 'literal.asBigNum is { InInt32: true, IsNegative: false } number ? number.ToInt : 1;',
   'literal.asBigNum is { IsNegative: false } number ? unchecked((int)(uint)(number.ToBigInteger & uint.MaxValue)) : 1;', READ_WEIGHT),
  ('weight-not-parsed', D + 'Parser/Parser.dfy', 'maybeWeight.GetOr(1)', '1', WEIGHT_TO_SOLVER),
  ('weight-parsed-constant', D + 'Parser/Parser.dfy', 'maybeWeight.GetOr(1)', 'if maybeWeight.Some? then 5 else 1', WEIGHT_TO_SOLVER),
  ('weight-parsed-from-the-inner', D + 'Parser/Parser.dfy',
   'c("expr").M(body => QuantifierExpr(universal, bindings, patterns, body, maybeWeight.GetOr(1)))',
   'c("expr").M((body: Expr) => QuantifierExpr(universal, bindings, patterns, body, if body.QuantifierExpr? then body.weight else maybeWeight.GetOr(1)))', WEIGHT_TO_SOLVER),
]
for site, path, before, now in [
    ('resolved', D + 'Ast/ExprResolver.dfy', 'QuantifierExpr(univ, boundVars, trs, b, weight)', 'QuantifierExpr(univ, boundVars, trs, b, {})'),
    ('substituted', D + 'Verifier/Incarnations.dfy', 'QuantifierExpr(univ, sVars, trs, b, weight)', 'QuantifierExpr(univ, sVars, trs, b, {})'),
    ('emitted', D + 'Solver/RSolver.dfy', 'SNumericAnnotation("weight", weight)', 'SNumericAnnotation("weight", {})')]:
  ISSUE792_MUTATIONS += [
    (f'weight-not-{site}', path, before, now.format('1'), WEIGHT_TO_SOLVER),
    (f'weight-{site}-constant', path, before, now.format('if weight == 1 then 1 else 5'), WEIGHT_TO_SOLVER),
    (f'weight-{site}-from-the-inner', path, before, now.format('if body.QuantifierExpr? then body.weight else weight'), WEIGHT_TO_SOLVER)]
ISSUE792_MUTATIONS += [
  ('weight-default-emitted', D + 'Solver/RSolver.dfy', '(if weight == 1 then [] else [SNumericAnnotation("weight", weight)])',
   '[SNumericAnnotation("weight", weight)]', WEIGHT_TO_SOLVER),
  ('weight-zero-not-emitted', D + 'Solver/RSolver.dfy', '(if weight == 1 then [] else [SNumericAnnotation("weight", weight)])',
   '(if weight <= 1 then [] else [SNumericAnnotation("weight", weight)])', WEIGHT_TO_SOLVER),
  ('weight-parenthesized', D + 'Solver/RSolver.dfy', '[SExpr.S(":" + name), SExpr.S(Int2String(value))]',
   '[SExpr.S(":" + name), SExpr.PP([SExpr.S(Int2String(value))])]', NESTED_WEIGHTS),
  ('weight-is-a-keyword', D + 'Parser/Parser.dfy', 'Try(T("weight").e_I<nat>(Nat.I_e(W)))',
   'Try(T("weight")).Then((keyword: Option<string>) => if keyword.Some? then Nat.I_e(W).M(n => Some(n)) else W.M(_ => None))',
   'B3WorkerTests.WeightRemainsAnIdentifier'),
]
M += [mutation[:4] for mutation in ISSUE792_MUTATIONS]
ISSUE792_CONTROLS = {name: ('Source/DafnyDriver.Test' if relative == L else 'Source/DafnyB3.Test', control)
                     for name, relative, _, _, control in ISSUE792_MUTATIONS}

# Issue 793: the code no check follows is left out, and so is an arm that a constant guard excludes. Each mutant has its
# narrowest control.
X = 'Source/DafnyDriver/B3/B3DeadCode.cs'
DEAD_CODE, DEAD_ARM = 'WhatNoCheckFollowsIsLeftOut', 'AnArmThatNoPathEntersIsLeftOut'
DEAD_PATHS, DEAD_GOALS = 'CodeAfterTheCheckAddsNoPaths', 'LeavingOutDeadCodeKeepsEveryGoal'
CONSTANT_ARM, ONLY_EXCLUDED = 'AnArmExcludedByAConstantAddsNoGoals', 'ACheckThatNoPathReachesKeepsItsGoals'
LOOP_ARM = 'ALoopArmExcludedByAConstantAddsNoGoals'
ISSUE793_MUTATIONS = [
  ('dead-code-kept', L, '= B3DeadCode.Remove(emitter.Body, emitter.InfeasibleArms);', '= emitter.Body;', DEAD_PATHS),
  ('dead-code-runs-on', X, 'if (block.After) { output.Add(', 'if (false) { output.Add(', DEAD_GOALS),
  ('dead-code-after-a-jump-kept', X, 'output.RemoveRange(block.List, output.Count - block.List);', '', DEAD_CODE),
  ('dead-code-statement-dropped', X, '} else if (live) {', '} else if (live && blocks.Count == 1) {', DEAD_GOALS),
  ('dead-code-statement-kept', X, '} else if (live) {', '} else {', DEAD_CODE),
  ('dead-code-arm-ignored', X, 'live |= block.AnyArm;', '', DEAD_GOALS),
  ('dead-code-arm-inherits', X, 'live = block.After;', '', DEAD_GOALS),
  ('dead-code-exit-dead', X, 'if (labels[line[Exit.Length..]]) {', 'if (false) {', DEAD_GOALS),
  ('dead-code-exit-live', X, 'if (labels[line[Exit.Length..]]) {', 'if (true) {', DEAD_CODE),
  ('dead-code-label-dead', X, 'labels.Add(label, live);', 'labels.Add(label, false);', DEAD_GOALS),
  ('dead-code-fallback-dropped', X, 'return feasible.Count != 0 ? feasible : ', 'return true ? feasible : ', ONLY_EXCLUDED),
  ('dead-code-then-arm-kept', X, 'if (infeasible.Contains(i)) { Dead(i); }\n        var block = blocks.Pop();',
   'var block = blocks.Pop();', DEAD_ARM),
  ('dead-code-else-arm-kept', X, 'if (infeasible.Contains(i)) { Dead(i); }\n        var block = blocks.Peek();',
   'var block = blocks.Peek();', DEAD_ARM),
  ('constant-arm-swapped', L, 'if (Constant(guard) == !taken)', 'if (Constant(guard) == taken)', CONSTANT_ARM),
  ('constant-arm-unknown', L, 'if (Constant(guard) == !taken)', 'if (Constant(guard) != taken)', CONSTANT_ARM),
  ('constant-or-is-and', L, 'return Constant(or.Args[0]) | Constant(or.Args[1]);',
   'return Constant(or.Args[0]) & Constant(or.Args[1]);', CONSTANT_ARM),
  ('constant-and-is-or', L, 'return Constant(and.Args[0]) & Constant(and.Args[1]);',
   'return Constant(and.Args[0]) | Constant(and.Args[1]);', CONSTANT_ARM),
  ('constant-implies-is-or', L, 'return !Constant(implication.Args[0]) | ', 'return Constant(implication.Args[0]) | ',
   CONSTANT_ARM),
  ('constant-not-dropped', L, 'return !Constant(negation.Args[0]);', 'return Constant(negation.Args[0]);', CONSTANT_ARM),
  ('constant-any-function', L, 'call when owner.identities.Contains(function):\n          return Constant',
   'call when function.InParams.Count == 1:\n          return Constant', CONSTANT_ARM),
  ('constant-loop-body', L, '"choose {" : $"if {loopGuard} {{", loop.Guard, true);',
   '"choose {" : $"if {loopGuard} {{", loop.Guard, false);', LOOP_ARM),
  ('constant-loop-exit', L, '"} or {" : "} else {", loop.Guard, false);', '"} or {" : "} else {", loop.Guard, true);',
   LOOP_ARM),
]
M += [mutation[:4] for mutation in ISSUE793_MUTATIONS]
ISSUE793_CONTROLS = {name: ('Source/DafnyDriver.Test', 'B3LoweringTests.' + control)
                     for name, _, _, _, control in ISSUE793_MUTATIONS}

# Issue 806: the paths to a check join again. An interpreter runs the joined form and the paths on the same small bodies.
J = 'Source/DafnyDriver/B3/B3Joins.cs'
JOINS, JOIN_ORACLE = 'B3JoinsTests.AJoinKeepsEachPathsFacts', 'B3JoinsTests.TheJoinedFormFailsWhereAPathDoes'
JOIN_THRESHOLD = 'B3JoinsTests.OnlyMoreGoalsThanTheThresholdAreJoined'
ISSUE806_MUTATIONS = [
  ('join-not-used', L, 'in B3Joins.Apply(body, joinThreshold))', 'in body)', 'B3LoweringTests.BranchesInARowHaveOneGoal'),
  ('join-assumption-unguarded', J, 'if (path != null && line.StartsWith(Assume)) {', 'if (false) {', JOINS),
  ('join-check-unguarded', J, 'new[] { path, source.Condition }', 'new[] { source.Condition }', JOINS),
  ('join-guard-dropped', J, 'if (guard != null) { Assumption(', 'if (false) { Assumption(', JOINS),
  ('join-guard-not-negated', J, 'i == 0 ? guard : $"!({guard})"', 'guard', JOINS),
  ('join-outer-path-dropped', J, 'if (path != null) { Line($"{Assume}({paths[i]} ==> {path})"); }', '', JOINS),
  ('join-disjunction-dropped', J, 'Line($"{Assume}({path} ==> ({string.Join(" || ", edges.Select(edge => edge.From.Path))}))");', '', JOINS),
  ('join-equality-dropped', J, 'foreach (var edge in edges) { Line(', 'foreach (var edge in edges.Skip(1)) { Line(', JOINS),
  ('join-equality-of-another-arm', J, '({name} == {edge.Values[name].Copy})', '({name} == {edges[0].Values[name].Copy})', JOINS),
  ('join-equality-unguarded', J, '({edge.From.Path} ==> ({name} == {edge.Values[name].Copy}))', '({name} == {edge.Values[name].Copy})', JOINS),
  ('join-values-of-the-last-arm', J, '.Distinct().Count() == 1)', '.Distinct().Any())', JOINS),
  ('join-arm-starts-with-the-last-arms-values', J,
   'foreach (var name in LiveAfter(before.Keys, node.Arms[i].Start)) { Restore(name, before[name]); }', '', JOINS),
  ('join-exit-edge-omitted', J, 'edges.Add(EdgeFrom(point, joined));', '', JOINS),
  ('join-fall-through-edge-omitted', J, 'if (List(node.Arms[0].Nodes, point) is { } end) { edges.Add(EdgeFrom(end, joined)); }',
   'List(node.Arms[0].Nodes, point);', JOINS),
  ('join-return-adds-an-edge', J, 'case Kind.Return:\n            return null;', 'case Kind.Return:\n            return point;', JOINS),
  ('join-single-edge-keeps-the-wrong-value', J, 'foreach (var name in joined) { Restore(name, only.Values[name]); }', '', JOINS),
  ('join-single-edge-loses-its-path', J, 'return only.From;', 'return new Point(null, only.From.Sources);', JOINS),
  ('join-change-not-seen', J, 'if (Target(line) is { } target) {\n        Changed(target);', 'if (Target(line) is { } target) {', JOINS),
  ('join-live-variable-dead', J, 'lastMention[name] > line)', 'lastMention[name] > line + 1)', JOINS),
  ('join-return-path-dropped', J, 'point.Sources.OrderBy(source => source.Marker != null)',
   'point.Sources.OrderBy(source => source.Marker != null).Take(1)', JOINS),
  ('join-return-paths-swapped', J, 'if (source.Marker != null) { Line(source.Marker); }',
   'if (source.Marker != null) { Line(point.Sources.Last(other => other.Marker != null).Marker!); }', JOINS),
  ('join-return-path-unguarded', J, 'new[] { path, source.Condition }', 'new[] { path }', JOINS),
  ('join-unmarked-goal-last', J, 'OrderBy(source => source.Marker != null)', 'OrderBy(source => source.Marker == null)', JOINS),
  ('join-earlier-marker-kept', J, 'Sources = [new Source(node.Text, null)]', 'Sources = [.. point.Sources, new Source(node.Text, null)]', JOINS),
  ('join-return-paths-of-the-first-edge', J, 'if (edges.All(edge => ReferenceEquals(edge.From.Sources, first))) { return first; }',
   'return first;', JOINS),
  ('join-threshold-off-by-one', J, 'Goals(nodes) <= threshold ?', 'Goals(nodes) < threshold ?', JOIN_THRESHOLD),
  ('join-threshold-ignored', J, 'Goals(nodes) <= threshold ?', 'false ?', JOIN_THRESHOLD),
  ('join-goals-not-multiplied', J, '(sum, arm) => sum + Count(arm.Nodes, paths)', '(sum, arm) => Count(arm.Nodes, paths)', JOIN_THRESHOLD),
  ('join-exits-not-counted', J, 'exits[node.Text] += paths;', '', JOINS),
]
M += [mutation[:4] for mutation in ISSUE806_MUTATIONS]
ISSUE806_CONTROLS = {name: ('Source/DafnyDriver.Test', control) for name, _, _, _, control in ISSUE806_MUTATIONS}

# Issue 906: the settings that B3 accepted and ignored, or refused without need. Each mutant has its narrowest control.
W = 'Source/DafnyCore/Rewriters/B3SplittingAttributeWarning.cs'
E2E = 'Source/DafnyB3.Test'
LIMITS = (E2E, 'B3BackendTests.ADeclarationsLimitsReachTheWorker')
LIMIT_RANGE = (E2E, 'B3BackendTests.ATimeLimitOutsideTheRangeOfB3IsUnsupported')
SPLITTING = (E2E, 'B3BackendTests.SplittingAttributesAreReportedOncePerDeclaration')
OTHER_COMMAND = (E2E, 'B3BackendTests.AnUnknownOrNativeOnlyProjectOptionIsRefused')
LOG_CHECK = (E2E, 'B3BackendTests.AnInvalidLogConfigurationIsRefusedBeforeVerification')
ISSUE906_MUTATIONS = [
  ('limit-time-attribute-ignored', B, 'new(implementation.GetTimeLimit(options),', 'new(options.TimeLimit,', LIMITS),
  ('limit-resource-attribute-ignored', B, 'implementation.GetResourceLimit(options));', 'options.ResourceLimit);', LIMITS),
  ('limit-smaller-time-wins', B, 'new(implementation.GetTimeLimit(options),',
   'new(Math.Min(options.TimeLimit, implementation.GetTimeLimit(options)),', LIMITS),
  ('limit-time-unbounded', B, 'TimeLimitSeconds is >= 1 and <=', 'TimeLimitSeconds is >= 1 or <=', LIMIT_RANGE),
  ('limit-time-none-accepted', B, 'TimeLimitSeconds is >= 1 and <=', 'TimeLimitSeconds is <=', LIMIT_RANGE),
  ('splitting-warned-natively', W, '!program.Options.Verify || !VerificationBackendOptions.SelectsB3(program.Options)',
   '!program.Options.Verify', SPLITTING),
  ('splitting-warned-without-verification', W, '!program.Options.Verify || ', '', SPLITTING),
  ('splitting-in-the-body-missed', W, '        Collect(bearer.Attributes, names);', '', SPLITTING),
  ('splitting-on-a-quantifier-warned', W, ' and not ComprehensionExpr', '', SPLITTING),
  ('splitting-argument-count-ignored', W, ''' &&
          arities.Contains(attribute.Args.Count)''', '', SPLITTING),
  ('splitting-unverified-warned', W, 'if (!verify || ', 'if (', SPLITTING),
  ('splitting-name-forgotten', W, '    ["focus"] = [0],\n', '',
   ('Source/DafnyDriver.Test', 'B3LoweringTests.DafnyWarnsAboutTheSplittingAttributes')),
  ('project-option-of-another-command-refused', B, 'unavailable.Where(name => !known.Contains(name))', 'unavailable',
   (E2E, 'B3BackendTests.AProjectOptionOfAnotherCommandIsIgnoredAsNatively')),
  ('project-native-only-option-ignored', B, 'if (native.Count != 0) {', 'if (false) {', OTHER_COMMAND),
  ('project-server-cache-ignored', B, 'level is not 0u)', 'false)', OTHER_COMMAND),
  ('project-option-of-another-command-read', B, 'command.Options.Contains(option) && requested(option)', 'requested(option)',
   (E2E, 'B3BackendTests.AProjectOptionOfAnotherCommandIsIgnoredAsNatively')),
  ('project-native-only-off-refused', B, 'out var value) || IsRequest(value)))', 'out var value) || true))',
   (E2E, 'B3BackendTests.AProjectOptionOfAnotherCommandIsIgnoredAsNatively')),
  ('command-unclassified-accepted', B, 'NeverVerifies(command) ? null : $"dafny', 'true ? null : $"dafny',
   ('Source/DafnyDriver.Test', 'B3OptionInventoryTest.EveryCommandWithoutABackendOptionNeverVerifies')),
  ('command-resolve-refused', B, ' or "resolve" ||', ' ||', (E2E, 'B3BackendTests.ACommandThatNeverVerifiesTakesAB3Project')),
  ('command-builds-b3-dependency', 'Source/DafnyDriver/B3/B3Dependencies.cs',
   'if (invocation == null || !B3Options.VerifiesWithSelectedBackend(invocation.Command) ||', 'if (invocation == null ||',
   (E2E, 'B3BackendTests.ACommandThatNeverVerifiesBuildsNoB3Dependency')),
  ('ide-related-locations-dropped', B, 'information.AddAuxInfo(requires.tok, requires.Description.FailureDescription, "Related location");', '',
   (IDE_LS, LST + 'ADiagnosticHasItsRelatedLocationsAndDefinitionsAreFound')),
  ('ide-dependents-not-reverified', PM, 'AutomaticVerificationMode == VerifyOnMode.Change ? triggeringFile : null', 'triggeringFile',
   (IDE_LS, LST + 'AnEditOfAnotherFileChangesTheVerdictOfItsDependent')),
  ('logs-not-checked-before-verification', B, 'if (command.Name != "server" && B3VerificationLogger.ConfigurationConflict(options) is { } logConflict) {',
   'if (command.Name != "server" && B3VerificationLogger.ConfigurationConflict(options) is { } logConflict && false) {', LOG_CHECK),
  # The language server writes no logs, and its options may have no value for --log-format.
  ('logs-checked-by-the-server', B, 'if (command.Name != "server" && B3VerificationLogger', 'if (B3VerificationLogger',
   (IDE_UNIT, 'B3IdeVerificationBackendsTests.TheGateOfDafnyVerifyAppliesAndRejectionsNeverVerifyNatively')),
  ('logs-existing-file-found-late', LOGGER, 'if (File.Exists(path) || Directory.Exists(path)) {', 'if (Directory.Exists(path)) {',
   (E2E, 'B3BackendTests.LogsNeverOverwriteAnExistingFile')),
  ('logs-missing-directory-found-late', LOGGER, 'if (!Directory.Exists(Path.GetDirectoryName(path))) {', 'if (false) {', LOG_CHECK),
  ('logs-same-file-found-late', LOGGER, 'if (!paths.Add(path)) {', 'if (false) {', LOG_CHECK),
]
M += [mutation[:4] for mutation in ISSUE906_MUTATIONS]
ISSUE906_CONTROLS = {name: control for name, _, _, _, control in ISSUE906_MUTATIONS}
COMMANDS = ('Source/DafnyDriver.Test', 'B3OptionInventoryTest.EveryCommandWithoutABackendOptionNeverVerifies')
ISSUE906_CONTROLS['options-unregistered-command-accepted'] = COMMANDS
ISSUE906_CONTROLS['logs-replace-existing-files'] = ('Source/DafnyDriver.Test', 'B3VerificationWorkTests.ALogCreatedDuringTheRunIsNotOverwritten')

# Issue 794: the worker runs only as long as its client holds its input open. Each mutant has its narrowest control.
KILLED_CLIENT = 'B3WorkerTests.NothingOutlivesAKilledClient'
CUT_SHORT = 'B3WorkerTests.ARunCutShortReportsNoResult'
ISSUE794_MUTATIONS = [
  ('input-closed-after-the-request', WC, 'if (request.Version == Protocol.Version) { stream.Close(); }', 'stream.Close();',
   'B3WorkerTests.SlowGoalsCanExceedTheOriginalRequestBudget'),
  ('input-never-closed', WC, 'if (request.Version == Protocol.Version) { stream.Close(); }', '', 'TransportTests'),
  ('input-end-ignored', WP, 'finally { await abandoned.CancelAsync(); }', 'finally { }', KILLED_CLIENT),
  ('input-end-not-passed-on', WP, 'v2.Value.Options, abandoned.Token, request.ReportProgress',
   'v2.Value.Options, CancellationToken.None, request.ReportProgress', KILLED_CLIENT),
  ('input-second-request-ignored', WP, 'try { await input.ReadAsync(new byte[1]); } finally { await abandoned.CancelAsync(); }',
   'if (await input.ReadAsync(new byte[1]) == 0) { await abandoned.CancelAsync(); }', CUT_SHORT),
  ('cut-short-result-sent', WP, '  abandoned.Token.ThrowIfCancellationRequested();\n', '', CUT_SHORT),
  ('cut-short-goal-is-progress', WP, 'if (abandoned.IsCancellationRequested) { return; }', '', CUT_SHORT),
  ('cut-short-waits-for-b3', R, 'await run.WaitAsync(cancellationToken);', 'await run;', KILLED_CLIENT),
  ('cut-short-waits-without-limit', R, 'await Task.WhenAny(run, Task.Delay(StopGrace));',
   'await Task.WhenAny(run);', KILLED_CLIENT),
]
M += [mutation[:4] for mutation in ISSUE794_MUTATIONS]
ISSUE794_CONTROLS = {name: ('Source/DafnyB3.Test', control) for name, _, _, _, control in ISSUE794_MUTATIONS}

# Issue 771: a conditional's guard is parenthesized, unique constants of one sort are distinct, and a program the
# worker's B3 rejects says why on one line. Each mutant has its narrowest control.
RUNNER = 'Source/DafnyB3.Worker/B3Runner.cs'
CONDITIONAL_CONTROL = ('Source/DafnyDriver.Test', 'B3LoweringTests.AConditionalWithAVariableGuardAndAParenthesizedBranchIsLowered')
UNIQUE_CONTROL = ('Source/DafnyDriver.Test', 'B3LoweringTests.UniqueConstantsOfOneTypeAreDistinct')
REJECTION_CONTROLS = [('Source/DafnyB3.Test', 'B3WorkerTests.AParseFailureIsOneLineWithItsPositionAndMessages'),
                      ('Source/DafnyB3.Test', 'B3WorkerTests.ARejectedProgramSaysWhyOnItsFirstDiagnosticLine')]
ISSUE_771_MUTATIONS = [
  ('ite-guard-bare', L, 'return $"(if ({args[0]}) {args[1]} else {args[2]})";',
   'return $"(if {args[0]} {args[1]} else {args[2]})";', [CONDITIONAL_CONTROL]),
  ('unique-dropped', L, 'if (constant.Unique) { Distinguish(name, type); }', '', [UNIQUE_CONTROL]),
  ('unique-any-constant', L, 'if (constant.Unique) { Distinguish(name, type); }', 'Distinguish(name, type);', [UNIQUE_CONTROL]),
  ('unique-same-number', L, 'uniques[sort] = (tag.Function, tag.Count + 1);', 'uniques[sort] = (tag.Function, tag.Count);',
   [UNIQUE_CONTROL]),
  ('unique-one-function-for-all-sorts', L, 'tag = (B3Names.Generated("unique", uniques.Count), 0);',
   'tag = (B3Names.Generated("unique", 0), 0);', [UNIQUE_CONTROL]),
  ('rejection-first-line-only', RUNNER, 'Rejection(outcome.dtor_error.ToVerbatimString(false))',
   'Bound(outcome.dtor_error.ToVerbatimString(false))', REJECTION_CONTROLS),
  ('rejection-source-line-kept', RUNNER, 'parts.Add($"at line {lines[i][..colon]}, column {column + 1}:");\n        i++;',
   'parts.Add(line);', REJECTION_CONTROLS),
  ('rejection-messages-dropped', RUNNER, '      parts.Add(line);\n    }', '    }', REJECTION_CONTROLS),
]
M += [mutation[:4] for mutation in ISSUE_771_MUTATIONS]
ISSUE_771_CONTROLS = {name: (relative, controls) for name, relative, _, _, controls in ISSUE_771_MUTATIONS}

# The faster suite first: a mutation is killed by the first suite that fails, and the rest is skipped.
TESTS = [('Source/DafnyDriver.Test', 'B3LoweringTests'), ('Source/DafnyB3.Test', 'B3BackendTests'),
         ('Source/DafnyDriver.Test', 'B3JoinsTests'), ('Source/DafnyB3.Test', 'TransportTests'), ('Source/DafnyB3.Test', 'B3WorkerTests.NativeReal'), ('Source/DafnyB3.Test', 'B3WorkerTests.NativeBitVectors')]
STACK_DEPTH_TESTS = [('Source/IntegrationTests', 'git-issue-766.dfy'), ('Source/IntegrationTests', 'git-issue-767.dfy'),
                     ('Source/DafnyB3.Test', 'B3WorkerTests.DeeplyNestedProgramsAreVerified')]
REAL_LOWERING_TESTS = [('Source/DafnyDriver.Test', 'B3LoweringTests.AReal')]
REAL_WORKER_TESTS = [('Source/DafnyB3.Test', 'B3WorkerTests.NativeReal')]
BITVECTOR_LOWERING_TESTS = [('Source/DafnyDriver.Test', 'B3LoweringTests.ABitVector')]
BITVECTOR_WORKER_TESTS = [('Source/DafnyB3.Test', 'B3WorkerTests.NativeBitVectors')]
BITVECTOR_CONTROLS = {
  'bv-sort-missing': 'ExpressionKeepsWidthsAndOrder',
  'bv-sort-zero-admitted': 'OfWidthZeroIsNotAnSmtSort',
  'bv-literal-truncated': 'ExpressionKeepsWidthsAndOrder',
  'bv-extract-end-inclusive': 'ExpressionKeepsWidthsAndOrder',
  'bv-concat-operands-reversed': 'ExpressionKeepsWidthsAndOrder',
  'bv-builtin-call-dropped': 'BuiltinKeepsItsSourceDependencies',
  'bv-builtin-dependency-dropped': 'BuiltinKeepsItsSourceDependencies',
  'bv-builtin-other-attribute-ignored': 'BuiltinRejectsUnsupportedInterpretations',
  'bv-builtin-width-unchecked': 'BuiltinRejectsUnsupportedInterpretations',
  'bv-builtin-comparison-result-unchecked': 'BuiltinRejectsUnsupportedInterpretations',
  'bv-builtin-int2bv-index-unchecked': 'BuiltinRejectsUnsupportedInterpretations',
  'bv-builtin-extract-index-unchecked': 'BuiltinRejectsUnsupportedInterpretations',
  'bv-builtin-unknown-accepted': 'BuiltinRejectsUnsupportedInterpretations',
  'bv-rotate-unsafe-width-admitted': 'BuiltinRejectsUnsupportedInterpretations',
  'bv-rotate-count-not-reduced': 'RotationWrapsItsCountAndBits',
  'bv-rotate-uses-same-shift-twice': 'RotationWrapsItsCountAndBits',
}
BITVECTOR_WALK_CONTROLS = {
  'bv-captures-': 'LambdaCapturesBothOperands',
  'bv-type-instances-': 'OperationCarriesTypeInstancesFromItsOperands',
  'bv-triggers-': 'OperandKeepsTheRelevanceOfANestedTrigger',
  'bv-symbols-': 'OperandKeepsAReferencedAxiom',
}
OPTION_CONTROLS = {
  'filter-position-accepted': 'TheBackendIsOptInAndRejectsWhatItCannotHonor',
  'b3-never-selected': 'ProjectSelectionAndScalarOverridesAreEffective',
  'options-project-backend-ignored': 'ProjectSelectionAndScalarOverridesAreEffective',
  'options-cli-backend-ignored': 'ProjectSelectionAndScalarOverridesAreEffective',
  'options-native-invocation-accepted': 'UnsupportedCommandsRejectDirectAndProjectSelection',
  'options-project-worker-leaks-into-boogie': 'ProjectSelectionAndScalarOverridesAreEffective',
  'options-unavailable-project-key-ignored': 'AnUnknownOrNativeOnlyProjectOptionIsRefused',
  'options-project-choice-ignored': 'ProjectOptionsAreGatedAfterMerging',
  'options-effective-false-rejected': 'ProjectOptionsAreGatedAfterMerging',
  'options-raw-boogie-accepted': 'UnsupportedOptionsFailBeforeVerification',
  'options-gate-bypassed': 'TheBackendIsOptInAndRejectsWhatItCannotHonor',
  'options-time-limit-unchecked': 'UnsupportedLimitsFailBeforeVerification',
  'options-core-count-unchecked': 'UnsupportedLimitsFailBeforeVerification',
  'options-native-batch-progress-accepted': 'BatchProgressRequiresNativeVerification',
  'options-solver-override-worker-only': 'WorkerLimitsAndArgumentsAreApplied',
  'options-arithmetic-ignored': 'WorkerLimitsAndArgumentsAreApplied',
  'options-resource-limit-ignored': 'WorkerLimitsAndArgumentsAreApplied',
  'options-capacity-ignored': 'WorkerCapacityIsSharedAcrossModules',
  'options-capacity-per-module': 'WorkerCapacityIsSharedAcrossModules',
}
DEADLINE_CONTROLS = {
  'worker-progress-not-requested': 'B3BackendTests.WorkerLimitsAndArgumentsAreApplied',
  'worker-progress-no-overhead': 'TransportTests.WorkerProgressBudgetIncludesTheGoalAndOverhead',
  'worker-watchdog-not-armed': 'TransportTests.WorkerThatStopsMakingGoalProgressIsKilledAsAToolError',
  'worker-watchdog-fixed': 'B3WorkerTests.SlowGoalsCanExceedTheOriginalRequestBudget',
  'worker-watchdog-disarmed': 'TransportTests.WorkerThatStopsMakingGoalProgressIsKilledAsAToolError',
  'worker-watchdog-misreported': 'TransportTests.WorkerThatStopsMakingGoalProgressIsKilledAsAToolError',
  'worker-fixed-request-cap': 'B3WorkerTests.SlowGoalsCanExceedTheOriginalRequestBudget',
  'worker-no-solver-timeout': 'B3WorkerTests.SlowGoalsCanExceedTheOriginalRequestBudget',
  'worker-no-exchange-grace': 'B3WorkerTests.SlowGoalsCanExceedTheOriginalRequestBudget',
  'worker-no-exchange-cap': 'B3WorkerTests.UnresponsiveSolverIsACompletedGoalTimeout',
}


def run(arguments):
  return subprocess.run(WRAPPER + arguments, cwd=ROOT, capture_output=True, text=True)


def built(command):
  result = run(command)
  if result.returncode != 0:
    for line in (result.stdout + result.stderr).splitlines():
      if ' error ' in line or 'Error(s)' in line:
        print(line, flush=True)
  return result.returncode == 0


def build(suites=TESTS, driver_only=False):
  command = ['dotnet', 'build', '-c', 'Release', '-m:2', '-v', 'q'] + FLAGS
  if driver_only:
    # A driver-only mutation must exercise the real worker from the unmutated build.
    # Rebuilding the project graph here would also run the mutated Dafny as the worker translator.
    if not built(command + ['Source/DafnyDriver']):
      return False
    command += ['-p:BuildProjectReferences=false']
  return all(built(command + [project]) for project in dict.fromkeys(project for project, _ in suites))


def test(complete=False, suites=TESTS):
  failed, errors = [], []
  for project, name in suites:
    if (failed or errors) and not complete:
      break
    property_name = 'DisplayName' if project == 'Source/IntegrationTests' else 'FullyQualifiedName'
    result = run(['dotnet', 'test', project, '-c', 'Release', '--no-build'] + FLAGS +
                 ['--filter', f'{property_name}~{name}', '--', 'xUnit.MaxParallelThreads=3'])
    if complete:
      for line in result.stdout.splitlines():
        if line.startswith(('Passed!', 'Failed!')):
          print(f'{name}: {line}', flush=True)
    cases = [line.strip().split(' [')[0].replace('Failed ', '') for line in result.stdout.splitlines()
             if line.strip().startswith('Failed ') and '.' in line]
    failed += cases
    if not cases and (result.returncode != 0 or 'Passed!' not in result.stdout):
      errors.append(f'{name}: exit {result.returncode} without test results')
  return failed, errors


def main():
  only = set(sys.argv[1:])
  # A run of only the recovery, deadline and join families builds and checks only their narrow controls, before and after.
  narrow = list(dict.fromkeys(
    (RECOVERY_TESTS if only & RECOVERY_CONTROLS.keys() else []) +
    [('Source/DafnyB3.Test', DEADLINE_CONTROLS[m]) for m in sorted(only & DEADLINE_CONTROLS.keys())] +
    [ISSUE806_CONTROLS[m] for m in sorted(only & ISSUE806_CONTROLS.keys())] +
    [ISSUE906_CONTROLS[m] for m in sorted(only & ISSUE906_CONTROLS.keys())]))
  restored_suites = narrow if only and only <= RECOVERY_CONTROLS.keys() | DEADLINE_CONTROLS.keys() | \
    ISSUE806_CONTROLS.keys() | ISSUE906_CONTROLS.keys() else TESTS + narrow
  if not only or any(name.startswith('worker-stack-') for name in only):
    restored_suites = restored_suites + STACK_DEPTH_TESTS
  assert build(restored_suites), 'the unmutated tree does not build'
  results = []
  for name, relative, original, mutated in M:
    if only and name not in only:
      continue
    path = os.path.join(ROOT, relative)
    suites = TESTS
    if name.startswith('worker-stack-'):
      suites = STACK_DEPTH_TESTS
    if name == 'unexpressed-value-kept':
      suites = [('Source/DafnyDriver.Test', 'B3LoweringTests.AnUnexpressedValueLeavesItsTargetArbitrary')]
    if name.startswith('real-'):
      suites = REAL_LOWERING_TESTS if relative == L else REAL_WORKER_TESTS
    if name.startswith('visibility-'):
      suites = [('Source/DafnyDriver.Test', 'B3LoweringTests.Visibility')]
    if name.startswith('return-path-'):
      suites = [('Source/DafnyB3.Test', 'B3BackendTests.APostconditionFailureUsesTheFailingReturnToken')]
    if name.startswith('cast-'):
      suites = CAST_TESTS
    if name.startswith('map-'):
      suites = MAP_TESTS
    if name == 'witness-axioms-by-mention':
      suites = [('Source/DafnyDriver.Test', 'B3LoweringTests.AWitnessCheckDoesNotAdmitTheWitnessAxioms')]
    if name == 'identity-any-axiom':
      suites = [('Source/DafnyDriver.Test', 'B3LoweringTests.TheIdentityAttributeAloneIsNotTrusted')]
    if name in OPTION_CONTROLS:
      suites = [('Source/DafnyB3.Test', 'B3BackendTests.' + OPTION_CONTROLS[name])]
    if name in DEADLINE_CONTROLS:
      suites = [('Source/DafnyB3.Test', DEADLINE_CONTROLS[name])]
    if name in LOG_CONTROLS:
      suites = [('Source/DafnyB3.Test', LOG_CONTROLS[name])]
    if name in PROPAGATION_CONTROLS:
      suites = [PROPAGATION_CONTROLS[name]]
    if name in DEEP_NESTING_CONTROLS:
      suites = [DEEP_NESTING_CONTROLS[name]]
    if name in RECOVERY_CONTROLS:
      suites = RECOVERY_CONTROLS[name]
    if name in ISSUE741_CONTROLS:
      suites = [ISSUE741_CONTROLS[name]]
    if name in ISSUE783_CONTROLS:
      suites = [ISSUE783_CONTROLS[name]]
    if name in ISSUE789_CONTROLS:
      suites = [ISSUE789_CONTROLS[name]]
    if name in ISSUE747_CONTROLS:
      suites = [ISSUE747_CONTROLS[name]]
    if name in ISSUE788_CONTROLS:
      suites = [ISSUE788_CONTROLS[name]]
    if name in ISSUE794_CONTROLS:
      suites = [ISSUE794_CONTROLS[name]]
    if name in ISSUE792_CONTROLS:
      suites = [ISSUE792_CONTROLS[name]]
    if name in ISSUE793_CONTROLS:
      suites = [ISSUE793_CONTROLS[name]]
    if name in ISSUE806_CONTROLS:
      suites = [ISSUE806_CONTROLS[name]]
    if name in ISSUE906_CONTROLS:
      suites = [ISSUE906_CONTROLS[name]]
    if name in ISSUE_771_CONTROLS:
      suites = ISSUE_771_CONTROLS[name][1]
    if name.startswith('bv-'):
      suites = BITVECTOR_WORKER_TESTS if relative.startswith(D) else BITVECTOR_LOWERING_TESTS
      control = BITVECTOR_CONTROLS.get(name) or next(
        (test for prefix, test in BITVECTOR_WALK_CONTROLS.items() if name.startswith(prefix)), None)
      if control:
        suites = [(project, prefix + control) for project, prefix in suites]
    with open(path) as file:
      saved = file.read()
    if saved.count(original) != 1:
      results.append((name, 'SITE NOT FOUND EXACTLY ONCE'))
      print(name, results[-1][1], flush=True)
      continue
    try:
      with open(path, 'w') as file:
        file.write(saved.replace(original, mutated))
      driver_only = name in OPTION_CONTROLS or name.startswith(('visibility-', 'cast-', 'map-', 'return-path-')) or name.startswith('bv-') and relative in (L, V)
      driver_only |= name in LOG_CONTROLS and relative.startswith('Source/DafnyDriver/')
      driver_only |= name in PROPAGATION_CONTROLS
      driver_only |= name in DEADLINE_CONTROLS and relative == B
      driver_only |= name in ISSUE741_CONTROLS and relative == L
      driver_only |= name in ISSUE783_CONTROLS
      driver_only |= name in ISSUE788_CONTROLS
      driver_only |= name in ISSUE789_CONTROLS
      driver_only |= name in ISSUE792_CONTROLS and relative == L
      driver_only |= name in ISSUE793_CONTROLS
      driver_only |= name in ISSUE806_CONTROLS
      driver_only |= name in ISSUE906_CONTROLS
      driver_only |= name in ISSUE747_CONTROLS and relative in (L, B)
      driver_only |= name == 'witness-axioms-by-mention'
      driver_only |= name in ISSUE_771_CONTROLS and ISSUE_771_CONTROLS[name][0] == L
      if not build(suites, driver_only=driver_only):
        verdict = 'INVALID (build)'
      else:
        failed, errors = test(suites=suites)
        if errors:
          verdict = 'INVALID (test): ' + '; '.join(errors)
        else:
          verdict = f'KILLED by {len(failed)}: ' + '; '.join(failed[:3]) if failed else 'SURVIVED'
    finally:
      with open(path, 'w') as file:
        file.write(saved)
    results.append((name, verdict))
    print(name, verdict, flush=True)
  assert build(restored_suites), 'the restored tree does not build'
  failed, errors = test(complete=True, suites=restored_suites)
  print('restored tree:', 'PASS' if not failed and not errors else f'FAIL {failed + errors}')
  print('\nSUMMARY')
  for name, verdict in results:
    print(f'{name}: {verdict}')
  killed = sum(verdict.startswith('KILLED') for _, verdict in results)
  print(f'{killed} of {len(results)} killed')
  return 0 if not failed and not errors and killed == len(results) else 1


if __name__ == '__main__':
  sys.exit(main())
