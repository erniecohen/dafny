#nullable enable
using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Runtime.CompilerServices;
using System.Text;
using DafnyB3;
using Microsoft.Boogie;
using VCGeneration;

namespace DafnyB3.Backend;

/// <summary>
/// What a checked site is, for reporting a failure as the native backend does. A loop invariant is checked on entry
/// and when an iteration is done; natively those are the <c>LoopInitAssertCmd</c> and <c>LoopInvMaintainedAssertCmd</c>
/// that Boogie makes of the invariant when it cuts the loop's back edges.
/// </summary>
public enum B3ObligationKind { Assertion, Precondition, Postcondition, InvariantEntry, InvariantMaintained }

/// <summary>
/// One checked site of an implementation, in a fixed traversal order. <see cref="Site"/> is the Boogie
/// command that checks it (an assert, a loop invariant, a call or a return), and <see cref="Clause"/> the callee's
/// requires or the procedure's ensures that it checks, if any.
/// </summary>
public sealed record B3Obligation(int Index, B3ObligationKind Kind, Absy Site, Absy? Clause) {
  public IToken Token => Site.tok;
}

/// <summary>
/// One obligation's B3 program, or why its own condition cannot be lowered, and what the program leaves out
/// (<see cref="B3Lowering.Symbols.Losses"/>).
/// </summary>
public sealed record B3LoweredObligation(string? Program, string? Unsupported, IReadOnlyList<string> Losses) {
  public IReadOnlyList<ReturnCmd> ReturnPaths { get; init; } = [];
}

/// <summary>
/// The options by which the pinned Boogie splits an implementation's checks: <c>/vcsSplitOnEveryAssert</c>
/// (<c>--isolate-assertions</c>), <c>/vcsMaxSplits</c> and <c>/vcsMaxKeepGoingSplits</c>, which an implementation's
/// attributes can override. They decide which checks share a split, and so a definition's availability under hiding.
/// With <c>/removeEmptyBlocks</c> (on by default) Boogie prunes infeasible edges again after it has made the exit block,
/// so a path that a literal false ends, including a cut back edge, no longer reaches the ensures.
/// </summary>
public sealed record B3Splitting(bool SplitOnEveryAssert, int MaxSplits, int MaxKeepGoingSplits, bool RemoveEmptyBlocks) {
  public static readonly B3Splitting Default = new(false, 1, 1, true);
}

/// <summary>
/// Lowers one Boogie implementation of the shared pre-VC translation, and the declarations and axioms
/// it depends on, to B3: one B3 program per checked site. The program for site k checks site k and
/// treats every other site as an assumption, as Boogie's own per-assertion splitting does.
///
/// The fragment is deliberately small: variables, functions and constants of the modeled sorts (int,
/// bool, real, each zero-arity type constructor as a sort of its own, and each monomorphic map type as a sort
/// with select and store, see <see cref="Symbols.Sort"/>);
/// arithmetic, comparisons, equality, map reads and writes, connectives, conditionals, lets and
/// quantifiers over them;
/// assignments, havoc, assume, assert, if (deterministic or not), return, calls by their
/// specifications, while loops with their invariants and unlabeled breaks, and gotos forward to a label of an
/// enclosing statement list, with the loops cut as Boogie cuts them (<see cref="B3LoopCuts"/>). Symbols get canonical names (<see cref="B3Names"/>). Global variables of the modeled
/// sorts are modeled, with their values on entry for <c>old</c>, and a call havocs exactly its callee's
/// frame (P5; docs/dev/b3/backend.md, "State, old and calls"). Everything else is handled so that no
/// result rests on it:
/// - an assumption, precondition, where clause or axiom that cannot be lowered is dropped, which
///   only weakens what the solver may use (a conjunction keeps the conjuncts it can lower);
/// - an assignment whose right-hand side cannot be lowered makes its target arbitrary;
/// - a variable of any other type is not modeled, so nothing that mentions it can be lowered;
/// - a check that cannot be lowered is reported unsupported, and never proved;
/// - any other statement (other gotos, labeled breaks, and the rest) makes the whole
///   implementation unsupported, and so does a loop under options that change how Boogie cuts loops, and a back edge
///   Boogie finds to a block that is not the head of a while.
/// </summary>
public sealed class B3Lowering {
  public const string UnitName = "Obligation";

  private readonly Implementation implementation;
  private readonly IReadOnlyList<Axiom> axioms;
  private readonly HashSet<Function> identities;
  private readonly IReadOnlyList<GlobalVariable> globals;
  private readonly B3LambdaTemplates? lambdaTemplates;
  private readonly IToken fallOffToken;
  // Set once: here with a single implicit return, otherwise by the traversal that collects the obligations.
  private ReturnCmd? fallOffReturn;
  private readonly ReturnCmd[] implicitReturns;
  private readonly Dictionary<IToken, int> implicitReturnPaths = new(ReferenceEqualityComparer.Instance);
  private readonly HashSet<Variable> deadLocals;
  private readonly string? nonstandardLoops;
  private readonly B3LoopCuts? loopCuts;
  private readonly B3AxiomDependencies? axiomDependencies;
  private readonly bool usesVisibilityCommands;
  private readonly bool checksVisibilityScopes;
  private readonly bool pruneInfeasibleEdges;
  private readonly bool restrictAxioms;
  private readonly IReadOnlyList<B3Availability> availability = [];
  private readonly B3Splitting splitting;
  private readonly int joinThreshold;

  /// <summary>The labels some <c>goto</c> of the implementation names.</summary>
  private readonly HashSet<string> jumpTargets = [];

  /// <summary>Why the whole implementation is outside the fragment, or null.</summary>
  public string? Unsupported { get; }
  public IReadOnlyList<B3Obligation> Obligations { get; } = [];

  /// <param name="nonstandardLoops">
  /// Why Boogie would not cut loops in its standard way (such as <c>/loopUnroll</c> or <c>/kInductionDepth</c>), or
  /// null. With a reason, an implementation with a loop is unsupported.
  /// </param>
  /// <param name="splitting">How the native verifier would split the implementation; by default as Boogie's defaults.</param>
  /// <param name="legacyCheckVisibility">
  /// Use the visibility state at each check alone, as before issue 760, even where a native split shares a smaller one
  /// (<c>--legacy-b3-check-visibility</c>, for comparison and migration only).
  /// </param>
  /// <param name="joinThreshold">
  /// How many goals an obligation may take before its paths are joined (<see cref="B3Joins"/>); negative for any number.
  /// </param>
  public B3Lowering(Program program, Implementation implementation, bool shareLambdaTemplates = true,
    string? nonstandardLoops = null, bool prune = true, bool pruneInfeasibleEdges = true,
    bool legacyAxiomSelection = false, B3Splitting? splitting = null, bool legacyCheckVisibility = false,
    int joinThreshold = -1) {
    this.joinThreshold = joinThreshold;
    this.nonstandardLoops = nonstandardLoops;
    this.splitting = splitting ?? B3Splitting.Default;
    this.implementation = implementation;
    axioms = program.TopLevelDeclarations.OfType<Axiom>().ToList();
    identities = ProvenIdentities(program, axioms);
    globals = program.GlobalVariables.ToList();
    lambdaTemplates = shareLambdaTemplates ? new B3LambdaTemplates() : null;
    var blocks = implementation.Blocks ?? [];
    implicitReturns = blocks.Select(block => block.TransferCmd)
      .OfType<ReturnCmd>().Where(command => command.tok is ImplicitJump).ToArray();
    // Boogie's DesugarReturns preserves the original ReturnCmd when unifying the exit.
    fallOffReturn = implicitReturns.Length == 1 ? implicitReturns[0] : null;
    if (implicitReturns.Length > 1) {
      for (var i = 0; i < implicitReturns.Length; i++) {
        implicitReturnPaths.TryAdd(((ImplicitJump)implicitReturns[i].tok).Inner, i);
      }
    }
    fallOffToken = implementation.StructuredStmts?.EndCurly ?? implementation.tok;
    deadLocals = DeadLocals(implementation);
    if (implementation.StructuredStmts == null) {
      Unsupported = "the implementation has no structured body";
      return;
    }
    if (implementation.TypeParameters.Count != 0 || implementation.Proc.TypeParameters.Count != 0) {
      Unsupported = "the implementation is polymorphic";
      return;
    }
    if ((B3Attributes.Rejection(implementation.Attributes) ?? B3Attributes.Rejection(implementation.Proc.Attributes))
        is { } rejected) {
      Unsupported = $"the implementation carries {rejected}";
      return;
    }
    loopCuts = new B3LoopCuts(implementation);
    if (loopCuts.Unsupported != null) {
      Unsupported = loopCuts.Unsupported;
      return;
    }
    jumpTargets = JumpTargets(implementation.StructuredStmts);
    usesVisibilityCommands = blocks.Any(block => block.Cmds.Any(command => command is HideRevealCmd));
    // With pruning on, the pinned pruner runs its reveal-state analysis on every split, so it also fails on
    // unbalanced push and pop commands when no named or wildcard visibility command occurs.
    this.pruneInfeasibleEdges = pruneInfeasibleEdges;
    checksVisibilityScopes = prune &&
      blocks.Any(block => block.Cmds.Any(command => command is ChangeScope));
    if (usesVisibilityCommands) {
      if (!prune) {
        Unsupported = "the implementation uses hide/reveal with Boogie's pruning disabled";
        return;
      }
      if (!pruneInfeasibleEdges) {
        Unsupported = "the implementation uses hide/reveal with Boogie's infeasible-edge pruning disabled";
        return;
      }
    }
    restrictAxioms = prune && !legacyAxiomSelection;
    axiomDependencies = restrictAxioms || prune && axioms.Any(axiom => axiom.CanHide)
      ? B3AxiomDependencies.For(program)
      : null;
    try {
      var emitter = new Emitter(this, -1);
      emitter.Procedure();
      Obligations = emitter.Collected;
      availability = legacyCheckVisibility ? emitter.Masks : SplitAvailability(emitter);
    } catch (UnsupportedException unsupported) {
      Unsupported = unsupported.Message;
    }
  }

  /// <summary>
  /// The availability at each check: what its own state reveals and what native Boogie reveals for every split that
  /// can contain the check. The pinned pruner does not use the state at a check. It folds the states of all the
  /// assertions of a split with the merge (<c>Pruner.GetRevealedState</c>, <see cref="B3Availability.Merge"/>) and
  /// prunes the definitions that the fold hides from the whole split. The checked ensures are asserted once, in the
  /// exit block that every return goes on to, in the state merged over those paths (and over the paths a literal false
  /// ends, without <c>/removeEmptyBlocks</c>). The merge is not monotone, so a split can hide what the state at one of
  /// its checks reveals (issue 760).
  /// - Under split-on-every-assert, each split holds one assertion and the paths to it. A return that the pinned
  ///   Boogie isolates (one from the source, or marked <c>{:isolate}</c>) gets its own split for the ensures. The own
  ///   state is a lower bound there. The ensures after any other return are also bounded by the meet of the states
  ///   at every path end that reaches the exit block.
  /// - With one split for the whole implementation, and every recorded state exactly the native one (no join of
  ///   differing states, no arm the infeasible-edge pass cuts), the fold is replayed exactly.
  /// - Otherwise each split folds the states of a subset of the assertions, each state at least B3's, and each merge
  ///   reveals at least the meet. So the meet over every check and every path end that reaches the exit block bounds
  ///   every split from below.
  /// Each result is met with the check's own state, so this only removes availability.
  /// </summary>
  private IReadOnlyList<B3Availability> SplitAvailability(Emitter emitter) {
    var splitOnEveryAssert = splitting.SplitOnEveryAssert;
    implementation.CheckBooleanAttribute("vcs_split_on_every_assert", ref splitOnEveryAssert);
    // Without a checked ensures the exit block asserts nothing, and the states of the path ends are never folded.
    IReadOnlyList<B3Availability> ends = !implementation.Proc.Ensures.Any(ensures => !ensures.Free) ? []
      : splitting.RemoveEmptyBlocks ? emitter.PathEnds : emitter.PathEnds.Concat(emitter.CutEnds).ToList();
    if (splitOnEveryAssert) {
      var atExit = ends.Aggregate(B3Availability.AllRevealed, (meet, state) => meet.Meet(state));
      return emitter.Masks.Select((mask, index) => emitter.Isolated[index] ? mask : mask.Meet(atExit)).ToList();
    }
    // {:vcs_max_splits} and {:vcs_max_keep_going_splits} on the implementation are split attributes (SplitsChecks).
    var oneSplit = emitter.MasksExact && splitting.MaxSplits <= 1 && splitting.MaxKeepGoingSplits <= 1 &&
                   !SplitsChecks(implementation);
    // The assertions of the native implementation: every check but the ensures, which the exit block asserts.
    var asserted = emitter.Masks.Where((_, index) => emitter.Collected[index].Kind != B3ObligationKind.Postcondition)
      .Concat(ends).ToList();
    var shared = oneSplit
      ? asserted.Aggregate(B3Availability.AllHidden, (fold, state) => fold.Merge(state))
      : asserted.Aggregate(B3Availability.AllRevealed, (meet, state) => meet.Meet(state));
    return emitter.Masks.Select(mask => mask.Meet(shared)).ToList();
  }

  /// <summary>Whether an attribute of the implementation, its procedure or a command splits, selects or focuses checks.</summary>
  private static bool SplitsChecks(Implementation implementation) =>
    B3Attributes.Splits(implementation.Attributes) || B3Attributes.Splits(implementation.Proc.Attributes) ||
    implementation.Blocks.Any(block =>
      block.Cmds.Any(command => command is ICarriesAttributes carrier && B3Attributes.Splits(carrier.Attributes)) ||
      block.TransferCmd switch {
        ReturnCmd returnCmd => B3Attributes.Splits(returnCmd.Attributes),
        GotoCmd jump => B3Attributes.Splits(jump.Attributes),
        _ => false
      });

  private static HashSet<string> JumpTargets(StmtList list) {
    var result = new HashSet<string>();
    void Visit(StmtList statements) {
      foreach (var block in statements.BigBlocks) {
        if (block.tc is GotoCmd jump) { result.UnionWith(jump.LabelNames); }
        switch (block.ec) {
          case IfCmd ifCmd:
            for (var branch = ifCmd; branch != null; branch = branch.ElseIf) {
              Visit(branch.Thn);
              if (branch.ElseBlock != null) { Visit(branch.ElseBlock); }
            }
            break;
          case WhileCmd loop:
            Visit(loop.Body);
            break;
        }
      }
    }
    Visit(list);
    return result;
  }

  /// <summary>
  /// The locals the pinned Boogie removes before it verifies. Dafny's native route runs
  /// <c>ExecutionEngine.EliminateDeadVariables</c> first, and its <c>UnusedVarEliminator</c> keeps only the locals
  /// that a <c>VariableCollector</c> finds in the implementation: its blocks, its procedure and its formals. The
  /// collector does not visit where clauses (<c>ReadOnlyVisitor.VisitTypedIdent</c> visits only the type), so a local
  /// read only in a where clause, its own or another's, is removed with its where clause, and natively that clause
  /// is assumed nowhere. The same collector runs here; it changes nothing it visits.
  /// </summary>
  private static HashSet<Variable> DeadLocals(Implementation implementation) {
    var used = new HashSet<Variable>(VariableCollector.Collect(implementation));
    return implementation.LocVars.Where(local => !used.Contains(local)).ToHashSet();
  }

  /// <summary>
  /// The B3 program that checks obligation <paramref name="index"/>, or null with the reason when that
  /// obligation's own condition cannot be lowered, and every assumption, axiom and definition the program
  /// leaves out.
  /// </summary>
  public B3LoweredObligation Lower(int index, bool includeReturnPaths = true) {
    if (Unsupported != null) { return new B3LoweredObligation(null, Unsupported, []); }
    var (lowered, needed) = Lower(index, includeReturnPaths, identities);
    // A proven identity whose application some trigger needs stays a function (issue 788). Keeping one can bring
    // axioms into use that need another, so this repeats; each round keeps at least one more.
    var erased = identities;
    while (needed.Count != 0) {
      erased = erased.Except(needed).ToHashSet();
      (var next, needed) = Lower(index, includeReturnPaths, erased);
      // An instance of the identity can exceed the bounds of specialization. The erased program is sound too.
      if (next.Program == null) { break; }
      lowered = next;
    }
    return lowered;
  }

  /// <summary>
  /// The program with the calls of <paramref name="erased"/>, all proven identities, replaced by their arguments,
  /// and which of them a trigger needs as functions (<see cref="Symbols.NeededIdentities"/>).
  /// </summary>
  private (B3LoweredObligation Lowered, IReadOnlySet<Function> Needed) Lower(int index, bool includeReturnPaths,
    HashSet<Function> erased) {
    var emitter = new Emitter(this, index, includeReturnPaths, erased);
    emitter.Procedure();
    if (emitter.TargetUnsupported != null) {
      return (new B3LoweredObligation(null, emitter.TargetUnsupported, emitter.Symbols.Losses), new HashSet<Function>());
    }
    if (!emitter.TargetEmitted) {
      throw new InvalidOperationException($"Obligation {index} was not emitted");
    }
    var text = new StringBuilder();
    // The worker receives just this obligation's program and starts a fresh solver for it.
    var available = usesVisibilityCommands
      ? axiomDependencies?.Reachable(emitter.TargetRoots, availability[index])
      : null;
    // Compute the ceiling before lowering any axioms. B3's own relevance fixpoint must not
    // introduce symbols that open paths the native pruner did not have.
    var reachable = restrictAxioms
      ? available ?? axiomDependencies!.Reachable(emitter.Symbols.Mentioned, B3Availability.AllRevealed)
      : null;
    var included = emitter.Symbols.IncludeAxioms(axioms, axiomDependencies, available, reachable);
    // Specialization that does not reach a fixpoint within the bounds is never truncated.
    if (emitter.Symbols.Overflow is { } overflow) {
      return (new B3LoweredObligation(null, overflow, emitter.Symbols.Losses), new HashSet<Function>());
    }
    var needed = emitter.Symbols.NeededIdentities(axioms.Where(axiom => reachable?.Contains(axiom) != false));
    foreach (var declaration in emitter.Symbols.TypeDeclarations) { text.AppendLine(declaration); }
    foreach (var declaration in emitter.Symbols.Declarations) { text.AppendLine(declaration); }
    foreach (var axiom in included) { text.AppendLine(axiom); }
    text.AppendLine($"procedure {UnitName}() {{");
    // Without the code that no check follows: B3 would explore every path through it (issue 793).
    var body = B3DeadCode.Remove(emitter.Body, emitter.InfeasibleArms);
    // The branches that are left join again if they give too many goals (issue 806). What the program mentions, and so
    // the axioms and the visible definitions, was settled above.
    foreach (var line in B3Joins.Apply(body, joinThreshold)) { text.AppendLine(line); }
    text.AppendLine("}");
    return (new B3LoweredObligation(text.ToString(), null, emitter.Symbols.Losses) {
      ReturnPaths = emitter.TracksReturnPaths ? implicitReturns : []
    }, needed);
  }

  private sealed class UnsupportedException(string reason) : Exception(reason);

  /// <summary>
  /// The one-argument functions marked {:identity} that the program itself defines as the identity:
  /// by their body, or by an axiom <c>forall x :: f(x) == x</c> (Dafny's Lit, LitInt and LitReal).
  /// The attribute alone is not trusted.
  /// </summary>
  private static HashSet<Function> ProvenIdentities(Program program, IReadOnlyList<Axiom> axioms) {
    var result = new HashSet<Function>();
    foreach (var function in program.Functions) {
      var claimed = false;
      if (function.InParams.Count != 1 || !function.CheckBooleanAttribute("identity", ref claimed) || !claimed ||
          B3Attributes.Rejection(function.Attributes) != null) {
        continue;
      }
      if (Bare(function.Body) is IdentifierExpr { Decl: { } formal } && formal == function.InParams[0] ||
          axioms.Any(axiom => !axiom.CanHide && B3Attributes.Rejection(axiom.Attributes) == null &&
                              StatesIdentity(axiom.Expr, function))) {
        result.Add(function);
      }
    }
    return result;
  }

  private static Expr? Bare(Expr? expr) =>
    expr is NAryExpr { Fun: TypeCoercion } coercion ? Bare(coercion.Args[0]) : expr;

  private static bool StatesIdentity(Expr expr, Function function) =>
    expr is ForallExpr { Dummies.Count: 1 } forall &&
    Bare(forall.Body) is NAryExpr { Fun: BinaryOperator { Op: BinaryOperator.Opcode.Eq } } equality &&
    Bare(equality.Args[0]) is NAryExpr { Fun: FunctionCall call, Args.Count: 1 } application &&
    call.Func == function &&
    Bare(application.Args[0]) is IdentifierExpr { Decl: { } argument } && argument == forall.Dummies[0] &&
    Bare(equality.Args[1]) is IdentifierExpr { Decl: { } result } && result == forall.Dummies[0];

  /// <summary>
  /// Sorts, functions and constants, declared on demand under their canonical names (<see cref="B3Names"/>),
  /// and the axioms that are relevant to them.
  /// </summary>
  internal sealed class Symbols(IReadOnlySet<Function> identities, B3LambdaTemplates? lambdaTemplates) {
    /// <summary>The proven identities whose calls are lowered to their arguments.</summary>
    public IReadOnlySet<Function> Identities => identities;

    /// <summary>Those of them that the program lowered so far applies.</summary>
    private readonly HashSet<Declaration> erased = [];
    public void Erase(Function identity) => erased.Add(identity);

    /// <summary>The symbols in use, and the identities whose calls were erased: the native pruner's roots.</summary>
    public IReadOnlySet<Declaration> Mentioned => used.Concat(erased).ToHashSet();

    /// <summary>
    /// The erased identities that the triggers of <paramref name="candidates"/> need: those of each trigger whose
    /// other symbols are in use. Such a trigger matches only where the program applies the identity, as Dafny's axiom
    /// that unrolls a function at literal arguments, <c>{ f($LS(ly), Lit(n)) }</c>, does only at a literal
    /// (issue 788). Erased, the axiom is out of use, or its trigger matches every application of <c>f</c>. An axiom
    /// that erasure makes a reflexive equation, as Dafny's that move <c>Lit</c> through <c>$Box</c>, needs nothing.
    /// </summary>
    public IReadOnlySet<Function> NeededIdentities(IEnumerable<Axiom> candidates) {
      if (erased.Count == 0) { return new HashSet<Function>(); }
      return candidates.Where(axiom => B3Attributes.Rejection(axiom.Attributes) == null && !ErasesToReflexivity(axiom.Expr))
        .SelectMany(axiom => SymbolCollector.Triggers(axiom.Expr))
        .Where(trigger => trigger.Overlaps(erased) && trigger.All(symbol => used.Contains(symbol) || erased.Contains(symbol)))
        .SelectMany(trigger => trigger.Where(erased.Contains)).OfType<Function>()
        .Where(identities.Contains).ToHashSet(); // so each round of Lower erases fewer identities, and the last ends
    }

    private bool ErasesToReflexivity(Expr expr) => expr switch {
      ForallExpr forall => ErasesToReflexivity(forall.Body),
      NAryExpr { Fun: BinaryOperator { Op: BinaryOperator.Opcode.Eq } } equality =>
        SameErased(equality.Args[0], equality.Args[1]),
      _ => false
    };

    private bool SameErased(Expr left, Expr right) => (Erased(left), Erased(right)) switch {
      (IdentifierExpr first, IdentifierExpr second) => first.Decl == second.Decl,
      (NAryExpr { Fun: FunctionCall first } a, NAryExpr { Fun: FunctionCall second } b) =>
        first.Func == second.Func && a.Args.Zip(b.Args).All(pair => SameErased(pair.First, pair.Second)),
      _ => false
    };

    private Expr Erased(Expr expr) =>
      Bare(expr) is NAryExpr { Fun: FunctionCall { Func: { } function } } call && identities.Contains(function)
        ? Erased(call.Args[0]) : Bare(expr)!;

    public B3LambdaTemplates? LambdaTemplates => lambdaTemplates;
    private readonly Dictionary<LambdaExpr, Dictionary<string, string>> lifted = new(ReferenceEqualityComparer.Instance);
    private int lambdas;
    private readonly Dictionary<Declaration, string?> names = new();
    private readonly List<string> typeDeclarations = [];
    private readonly HashSet<string> sorts = [];
    private readonly Dictionary<string, MapSort> maps = new();
    private readonly Dictionary<(Function, string), (string? Name, string? Why)> instanceNames = new();
    private readonly Dictionary<Function, List<IReadOnlyList<Microsoft.Boogie.Type>>> instances = new();
    private readonly HashSet<(Axiom, string)> instantiated = [];
    private readonly List<string> declarations = [];
    private readonly HashSet<Declaration> used = [];
    public IReadOnlySet<Declaration> Used => used;
    private readonly Dictionary<Declaration, string> unmodeled = new();
    private readonly List<string> losses = [];
    private int bound;
    public IReadOnlyList<string> TypeDeclarations => typeDeclarations;
    public IReadOnlyList<string> Declarations => declarations;

    /// <summary>
    /// What the program leaves out, in order: each assumption, axiom and function definition that could not be
    /// lowered, with where it is and why. Leaving one out only weakens what the solver may use.
    /// </summary>
    public IReadOnlyList<string> Losses => losses;

    public void Lose(string what, IToken token, string why) =>
      losses.Add($"{what} at {token.filename}({token.line},{token.col}): {why}");

    /// <summary>Why a function or constant is not modeled, once it has been asked for.</summary>
    public string WhyUnmodeled(Declaration declaration) =>
      unmodeled.GetValueOrDefault(declaration) ?? $"{declaration} is not modeled";

    public void UseBuiltin(Function function) => used.Add(function);

    public string NewBound() => B3Names.Generated("q", bound++);

    /// <summary>
    /// Lowers a closed declaration (an axiom, a function body, a map sort's axioms), numbering its bound
    /// variables from zero: they need only be distinct within it. The numbering of whatever is being lowered
    /// around it resumes afterwards.
    /// </summary>
    public T Closed<T>(Func<T> lower) {
      var saved = bound;
      bound = 0;
      try {
        return lower();
      } finally {
        bound = saved;
      }
    }

    /// <summary>
    /// The lifted function of a lambda occurrence at the given types (<paramref name="typeKey"/>, the ground sorts
    /// of the type variables bound where it occurs) and capture and map sorts, declared on first use by
    /// <paramref name="declare"/>, which returns the function's declaration and axiom, or null with the lowering
    /// failure recorded. The caller supplies the representative occurrence for a shared predicate template.
    /// </summary>
    public string? Lift(LambdaExpr lambda, string typeKey, IReadOnlyList<string> captureSorts, MapSort map,
      Func<string, IReadOnlyList<string>?> declare) {
      // The body is lowered at the types bound where the occurrence is (an axiom over types, an instance), so
      // their ground sorts are part of the key: one occurrence at two types is two functions.
      var key = typeKey + "|" + map.Sort + "(" + string.Join(",", captureSorts) + ")";
      if (!lifted.TryGetValue(lambda, out var byType)) { lifted[lambda] = byType = new(); }
      if (byType.TryGetValue(key, out var known)) { return known; }
      // Numbered when allocated: a lambda inside this one is lifted while this one is.
      var name = B3Names.Generated("lambda", lambdas++);
      var lines = Closed(() => declare(name));
      if (lines == null) { return null; }
      byType[key] = name;
      declarations.AddRange(lines);
      return name;
    }

    /// <summary>The most instances of polymorphic functions one program may have.</summary>
    public const int MaxInstances = 1000;

    /// <summary>The deepest type argument an instance may have.</summary>
    public const int MaxTypeDepth = 8;

    /// <summary>Why specialization did not reach a fixpoint within the bounds, or null.</summary>
    public string? Overflow { get; private set; }

    /// <summary>
    /// The B3 type of a Boogie type, or null when the type is not modeled. B3 has native sorts for
    /// <c>int</c>, <c>bool</c>, <c>real</c>, and positive-width bitvectors. After expanding type synonyms,
    /// each supported type constructor of arity zero becomes its own uninterpreted, nonempty B3 sort,
    /// declared on first use. Constructors with arguments or <c>{:builtin}</c> interpretations, Boogie
    /// datatypes, polymorphic maps, and undetermined type variables are unsupported. A map type whose indexes and
    /// result are modeled is a sort of its own, one per signature (<see cref="Map"/>).
    /// </summary>
    public string? Sort(Microsoft.Boogie.Type? type) => Sort(type, out _);

    /// <summary>As <see cref="Sort(Microsoft.Boogie.Type?)"/>, with why a type is not modeled.</summary>
    public string? Sort(Microsoft.Boogie.Type? type, out string? why) {
      why = null;
      if (type == null) {
        why = "an untyped expression";
        return null;
      }
      var expanded = Expand(type);
      if (expanded.IsInt) { return "int"; }
      if (expanded.IsBool) { return "bool"; }
      if (expanded.IsReal) { return "real"; }
      if (expanded is { IsBv: true, BvBits: > 0 } bv) { return B3BitVectors.Sort(bv.BvBits); }
      if (expanded is MapType) { return Map(expanded, out why)?.Sort; }
      if (expanded is TypeVariable variable) {
        why = $"the undetermined type variable {variable.Name}";
        return null;
      }
      if (expanded is not CtorType { Arguments.Count: 0, Decl: { } decl }) {
        why = $"the type {type}, which is not modeled";
        return null;
      }
      if (decl is DatatypeTypeCtorDecl) {
        why = $"the Boogie datatype {decl.Name}, which is not modeled";
        return null;
      }
      if (B3Attributes.Rejection(decl.Attributes) is { } rejected) {
        why = $"the type {decl.Name}, which carries {rejected}";
        return null;
      }
      var name = B3Names.Type(decl.Name);
      if (sorts.Add(name)) { typeDeclarations.Add($"type {name}"); }
      return name;
    }

    /// <summary>
    /// The sort of the encoding's carrier <c>U</c>, where an instance holds a value of a type variable at int, bool,
    /// real or a positive-width bitvector.
    /// </summary>
    public const string CarrierSort = "G.U";
    private bool carrierDeclared;
    private readonly HashSet<string> castsDeclared = [];

    /// <summary>
    /// Declares the carrier <c>U</c> and the casts between it and a native sort, with the one law the pinned
    /// arguments encoding gives them (TypeAxiomBuilderIntBoolU.GetTypeCasts), the left inverse
    /// <c>U2Int(Int2U(n)) == n</c> triggered on the cast into U. Not the reverse cast
    /// <c>Int2U(U2Int(u)) == u</c>, which the encoding deliberately omits: it would make every value of U an int.
    /// The pinned Boogie makes the same pair, with the same single law, for every type it keeps native:
    /// int, bool, real and each bitvector width. int and bool are declared together, as before; real and each
    /// bitvector sort only where they are used.
    /// </summary>
    private void DeclareCasts(string native) {
      if (!carrierDeclared) {
        carrierDeclared = true;
        typeDeclarations.Add($"type {CarrierSort}");
      }
      var natives = native is "int" or "bool" ? new[] { "int", "bool" } : new[] { native };
      foreach (var sort in natives) {
        if (!castsDeclared.Add(sort)) { continue; }
        var (toU, fromU) = Casts(sort);
        typeDeclarations.Add($"function {toU}({B3Names.Generated("p", 0)}: {sort}): {CarrierSort}");
        typeDeclarations.Add($"function {fromU}({B3Names.Generated("p", 0)}: {CarrierSort}): {sort}");
        Closed(() => {
          var x = NewBound();
          typeDeclarations.Add($"axiom (forall {x}: {sort} pattern {toU}({x}) ({fromU}({toU}({x})) == {x}))");
          return true;
        });
      }
    }

    /// <summary>
    /// The casts of a native sort: <c>G.int2U</c> and <c>G.U2int</c>, and likewise for bool and real; for a
    /// bitvector sort <c>@bvN</c>, <c>G.bvN_2U</c> and <c>G.U2bvN</c>. The underscore keeps the width apart from the
    /// cast, so the names of distinct sorts are distinct.
    /// </summary>
    private static (string ToU, string FromU) Casts(string native) {
      var word = native.TrimStart('@');
      return (word.StartsWith("bv") ? $"G.{word}_2U" : $"G.{word}2U", $"G.U2{word}");
    }

    /// <summary>
    /// The sort of a type as declared in a polymorphic declaration, at the given (ground) values of its type
    /// variables. In the pinned arguments encoding a value of a type variable is a value of the carrier U, also
    /// where the variable stands for a native type, int, bool, real or a bitvector: there the sort is
    /// <see cref="CarrierSort"/>, never the native sort, whose casts from U are not invertible. Elsewhere it is the
    /// sort of the ground type. A map type is the sort of its ground signature, also where a type variable among its
    /// components stands for a native type: in the encoding every map is a value of U, whatever its type, and a
    /// read or write at such a component goes through the map's carrier view (<see cref="CarrierView"/>).
    /// </summary>
    public string? CarriedSort(Microsoft.Boogie.Type type, IReadOnlyDictionary<TypeVariable, Microsoft.Boogie.Type> types,
      out string? why) {
      why = null;
      var expanded = Expand(type);
      if (expanded is TypeVariable variable && types.TryGetValue(variable, out var ground)) {
        if (IsCast(ground)) {
          DeclareCasts(Sort(ground)!);
          return CarrierSort;
        }
        if (IsNative(ground)) {
          why = $"the type variable {variable.Name} at {ground}, whose carrier cast is not modeled";
          return null;
        }
        return Sort(ground, out why);
      }
      return Sort(Ground(type, types), out why);
    }

    /// <summary>A native type whose carrier casts the lowering models: int, bool, real and a positive-width bitvector.</summary>
    private static bool IsCast(Microsoft.Boogie.Type type) =>
      Expand(type) is { IsInt: true } or { IsBool: true } or { IsReal: true } or { IsBv: true, BvBits: > 0 };

    /// <summary>A type the pinned encoding keeps native, cast to and from U at a type variable: a bitvector of width zero included.</summary>
    private static bool IsNative(Microsoft.Boogie.Type type) => IsCast(type) || Expand(type).IsBv;

    /// <summary>
    /// A value of one sort where the other is expected: the same, or cast between a native sort and the carrier,
    /// as the pinned encoding casts at a call (<c>Int2U(U2Int(t))</c> for an int at a U position); null otherwise.
    /// </summary>
    public string? Cast(string value, string from, string to) {
      if (from == to) { return value; }
      if (to == CarrierSort && IsCastSort(from)) {
        DeclareCasts(from);
        return $"{Casts(from).ToU}({value})";
      }
      if (from == CarrierSort && IsCastSort(to)) {
        DeclareCasts(to);
        return $"{Casts(to).FromU}({value})";
      }
      return null;
    }

    private static bool IsCastSort(string sort) => sort is "int" or "bool" or "real" || B3BitVectors.IsSort(sort);

    /// <summary>
    /// The sort of a map type and its select and store functions, declared on first use with the axioms of
    /// the pinned arguments encoding (<c>/typeEncoding:a</c>, which Dafny sets): R0, a read of the index just
    /// written gives the value written, and for each index coordinate one R1, a read that differs from the
    /// write in that coordinate reads the map before the write. Nothing else: no extensionality, so maps that
    /// agree everywhere are not thereby equal. One sort per signature: the sorts of all the indexes and of
    /// the result. Null, with the reason, for a polymorphic map type (<c>&lt;a&gt;[Field a]a</c>) or one with a
    /// component that is not modeled.
    /// </summary>
    public MapSort? Map(Microsoft.Boogie.Type? type, out string? why) {
      why = null;
      if (type == null || Expand(type) is not MapType map) {
        why = $"the type {type}, which is not a map type";
        return null;
      }
      if (map.TypeParameters.Count != 0 || map.FreeVariables.Count != 0) {
        why = $"the polymorphic map type {type}, which is not modeled";
        return null;
      }
      if (map.Arguments.Count == 0) {
        // Its laws would have an empty list of indexes. Boogie's syntax allows it; Dafny never emits it.
        why = $"the map type without indexes {type}, which is not modeled";
        return null;
      }
      var indexes = new List<string>();
      foreach (var argument in map.Arguments) {
        if (Sort(argument, out var argumentWhy) is not { } sort) {
          why = $"the map type {type}: {argumentWhy}";
          return null;
        }
        indexes.Add(sort);
      }
      if (Sort(map.Result, out var resultWhy) is not { } result) {
        why = $"the map type {type}: {resultWhy}";
        return null;
      }
      // Sort names contain no comma, so the key is injective on signatures.
      var key = string.Join(",", indexes) + "->" + result;
      if (maps.TryGetValue(key, out var known)) { return known; }
      var index = maps.Count;
      var declared = new MapSort(B3Names.Generated("map", index), B3Names.Generated("select", index),
        B3Names.Generated("store", index), indexes, result);
      maps[key] = declared;
      Closed(() => {
        DeclareMap(declared, indexes, result);
        return true;
      });
      return declared;
    }

    private void DeclareMap(MapSort map, IReadOnlyList<string> indexes, string result) {
      typeDeclarations.Add($"type {map.Sort}");
      DeclareSelectStore(map, null);
    }

    /// <summary>
    /// The select and store functions of a view of a map sort, with R0 and one R1 per index coordinate. R0 is guarded,
    /// as the pinned encoding guards it, where the view's result holds the carrier encoding of a native sort
    /// (<paramref name="native"/>): only a canonical value, one that the casts of that sort take back to itself, is
    /// read back as written.
    /// </summary>
    private void DeclareSelectStore(MapSort map, string? native) {
      var (sort, select, store, indexes, result) = map;
      var m = NewBound();
      var v = NewBound();
      var i = indexes.Select(_ => NewBound()).ToList();
      var j = indexes.Select(_ => NewBound()).ToList();
      var keys = indexes.Select((k, n) => $"{i[n]}: {k}");
      var formals = indexes.Select((k, n) => $"{B3Names.Generated("p", n + 1)}: {k}").Prepend($"{B3Names.Generated("p", 0)}: {sort}");
      typeDeclarations.Add($"function {select}({string.Join(", ", formals)}): {result}");
      typeDeclarations.Add($"function {store}({string.Join(", ", formals)}, {B3Names.Generated("p", indexes.Count + 1)}: {result}): {sort}");
      var written = $"{store}({m}, {string.Join(", ", i)}, {v})";
      // R0. The pinned encoding guards it, for a native result sort, by the value being canonical: a value of
      // int or bool always is (its encoding decodes to itself), so the guard is true of every B3 value. In the
      // carrier view the value is the carrier's, which need not be canonical, and the guard is kept.
      var readBack = $"{select}({written}, {string.Join(", ", i)})";
      var readBackLaw = native == null ? $"({readBack} == {v})"
        : $"(({Casts(native).ToU}({Casts(native).FromU}({v})) == {v}) ==> ({readBack} == {v}))";
      typeDeclarations.Add($"axiom (forall {m}: {sort}, {string.Join(", ", keys)}, {v}: {result} pattern {readBack} {readBackLaw})");
      // R1, once per index coordinate, as the pinned encoding states it.
      var readOther = $"{select}({written}, {string.Join(", ", j)})";
      var readBefore = $"{select}({m}, {string.Join(", ", j)})";
      var otherKeys = indexes.Select((k, n) => $"{j[n]}: {k}");
      for (var n = 0; n < indexes.Count; n++) {
        typeDeclarations.Add($"axiom (forall {m}: {sort}, {string.Join(", ", keys)}, {string.Join(", ", otherKeys)}, {v}: {result} " +
                             $"pattern {readOther} ({i[n]} == {j[n]} || {readOther} == {readBefore}))");
      }
    }

    private readonly Dictionary<string, MapSort> carrierViews = new();

    /// <summary>
    /// The carrier view of a map sort: its select and store functions as the pinned encoding has them, with every
    /// component of a native sort (int, bool, real, a positive-width bitvector) in the carrier <c>U</c>, and every other
    /// component, whose encoding is the identity, in its own sort. The encoding's select and store take and give all
    /// components in U (MapTypeAbstractionBuilderArguments.GenSelectStoreFunctions), and a read or write at a
    /// component of a native type casts there (OpTypeEraserArguments.AssembleOpExpression); a component that is a type
    /// variable at a native type is not cast, since its value is already in U. So a read or write in an instance where
    /// a type variable of the map type stands for a native type goes through this view, and so, by the definitions
    /// declared with it, does every read and write of the map sort at its own sorts: a select is the view's select at
    /// the encoded indexes, decoded, and a store is the view's store of the encoded indexes and value. Declared on
    /// first use, with the encoding's R0, guarded at a native result, and R1.
    /// </summary>
    public MapSort CarrierView(MapSort map) {
      if (carrierViews.TryGetValue(map.Sort, out var known)) { return known; }
      // The view is numbered as its map sort, G.mapN: G.selectUN and G.storeUN.
      var number = int.Parse(map.Sort[(B3Names.Generated("map", 0).Length - 1)..]);
      var view = new MapSort(map.Sort, B3Names.Generated("selectU", number), B3Names.Generated("storeU", number),
        map.Indexes.Select(InCarrier).ToList(), InCarrier(map.Result));
      carrierViews[map.Sort] = view;
      Closed(() => {
        foreach (var sort in map.Indexes.Append(map.Result).Where(IsCastSort)) { DeclareCasts(sort); }
        DeclareSelectStore(view, IsCastSort(map.Result) ? map.Result : null);
        // The definitions of the map's own select and store by the view, as the encoding reads and writes the map at
        // its own sorts.
        var m = NewBound();
        var v = NewBound();
        var i = map.Indexes.Select(_ => NewBound()).ToList();
        var keys = string.Join(", ", map.Indexes.Select((k, n) => $"{i[n]}: {k}"));
        var encoded = string.Join(", ", i.Select((index, n) => Cast(index, map.Indexes[n], view.Indexes[n])!));
        var read = $"{map.Select}({m}, {string.Join(", ", i)})";
        typeDeclarations.Add($"axiom (forall {m}: {map.Sort}, {keys} pattern {read} " +
                             $"({read} == {Cast($"{view.Select}({m}, {encoded})", view.Result, map.Result)!}))");
        var written = $"{map.Store}({m}, {string.Join(", ", i)}, {v})";
        typeDeclarations.Add($"axiom (forall {m}: {map.Sort}, {keys}, {v}: {map.Result} pattern {written} " +
                             $"({written} == {view.Store}({m}, {encoded}, {Cast(v, map.Result, view.Result)!})))");
        return true;
      });
      return view;
    }

    /// <summary>The sort of a map component in the carrier view: the carrier for a native sort, the sort itself otherwise.</summary>
    private static string InCarrier(string sort) => IsCastSort(sort) ? CarrierSort : sort;

    /// <summary>A type with its synonyms expanded and its resolved proxies followed, at the top.</summary>
    internal static Microsoft.Boogie.Type Expand(Microsoft.Boogie.Type type) => type switch {
      TypeSynonymAnnotation synonym => Expand(synonym.ExpandedType),
      TypeProxy { ProxyFor: { } resolved } => Expand(resolved),
      _ => type
    };

    public string? Constant(Constant constant) {
      if (names.TryGetValue(constant, out var known)) { return known; }
      var type = Sort(constant.TypedIdent.Type, out var why);
      if (type != null && B3Attributes.Rejection(constant.Attributes) is { } rejected) {
        type = null;
        why = $"it carries {rejected}";
      }
      if (type == null) { unmodeled[constant] = $"the constant {constant.Name}: {why}"; }
      string? name = null;
      if (type != null) {
        name = B3Names.Constant(constant.Name);
        declarations.Add($"function {name}(): {type}");
        if (constant.Unique) { Distinguish(name, type); }
      }
      names[constant] = name;
      if (name != null) { used.Add(constant); }
      return name;
    }

    /// <summary>
    /// Boogie's meaning of <c>unique</c>: the unique constants of one type are pairwise distinct. Each sort with a
    /// unique constant in use gets a function <c>G.uniqueN</c> from the sort to <c>int</c>, and each unique constant
    /// of the sort in use is mapped to a number of its own, so any two of them differ. Only constants in use are
    /// numbered, a subset of those Boogie makes distinct, and a function into <c>int</c> adds no fact about the
    /// program's own symbols: given a model of the Boogie program, map each of these constants to its number and
    /// everything else to 0. A sort is one Boogie type (see "Sorts"), so constants of different types are never
    /// made distinct.
    /// </summary>
    private void Distinguish(string constant, string sort) {
      if (!uniques.TryGetValue(sort, out var tag)) {
        tag = (B3Names.Generated("unique", uniques.Count), 0);
        declarations.Add($"function {tag.Function}({B3Names.Generated("p", 0)}: {sort}): int");
      }
      declarations.Add($"axiom ({tag.Function}({constant}()) == {tag.Count})");
      uniques[sort] = (tag.Function, tag.Count + 1);
    }

    private readonly Dictionary<string, (string Function, int Count)> uniques = new();

    /// <summary>
    /// The B3 name of a function at the given (ground) type arguments, declared on first use, or null with the
    /// reason. A monomorphic function keeps its own name; each instance of a polymorphic one is a function of
    /// its own (<see cref="B3Names.Instance"/>), its formals, result and body specialized at the type arguments.
    /// That only reads the Boogie function at those types: in the arguments encoding a type argument is an
    /// ordinary argument, a type code, so an instance is the Boogie function with that argument fixed.
    /// </summary>
    public string? Function(Function function, IReadOnlyList<Microsoft.Boogie.Type> typeArguments, out string? why) {
      why = null;
      var typeSorts = new List<string>();
      foreach (var argument in typeArguments) {
        if (Sort(argument, out var argumentWhy) is not { } sort) {
          why = $"the function {function.Name} at the type argument {argument}: {argumentWhy}";
          return null;
        }
        typeSorts.Add(sort);
      }
      var key = (function, string.Join(",", typeSorts));
      if (instanceNames.TryGetValue(key, out var known)) {
        why = known.Why;
        return known.Name;
      }
      if (typeArguments.Count != 0) {
        if (!registered.Contains(key)) { CheckInstanceBounds(function, typeArguments); }
        if (Overflow != null) {
          why = Overflow;
          return null;
        }
      }
      var types = new Dictionary<TypeVariable, Microsoft.Boogie.Type>();
      for (var i = 0; i < function.TypeParameters.Count; i++) { types[function.TypeParameters[i]] = typeArguments[i]; }
      string? failure = null;
      var formalTypes = function.InParams.Select(p => CarriedSort(p.TypedIdent.Type, types, out var w) ?? Fail(w)).ToList();
      var result = CarriedSort(function.OutParams[0].TypedIdent.Type, types, out var resultWhy) ?? Fail(resultWhy);
      // A builtin interpretation, or any other rejected attribute, leaves the function out: as uninterpreted
      // it would lose its meaning silently.
      failure ??= B3Attributes.Rejection(function.Attributes) is { } rejected ? $"it carries {rejected}" : null;
      if (failure != null || result == null || formalTypes.Any(t => t == null)) {
        why = $"the function {function.Name}: {failure}";
        instanceNames[key] = (null, why);
        return null;
      }
      var name = typeArguments.Count == 0 ? B3Names.Function(function.Name) : B3Names.Instance(function.Name, typeSorts);
      instanceNames[key] = (name, null);
      used.Add(function);
      RegisterInstance(key, typeArguments);
      var environment = new Dictionary<Variable, string>();
      var formals = new List<string>();
      for (var i = 0; i < function.InParams.Count; i++) {
        var formal = B3Names.Generated("p", i);
        environment[function.InParams[i]] = formal;
        formals.Add($"{formal}: {formalTypes[i]}");
      }
      var header = $"function {name}({string.Join(", ", formals)}): {result}";
      // A definition the fragment cannot express is dropped: the function is then uninterpreted, which
      // only weakens what the solver may use.
      string? body = null;
      if (function.Body != null) {
        var lowering = new ExprLowering(this, environment, types);
        body = Closed(() => lowering.Lower(function.Body));
        if (body == null) { Lose($"the definition of {function.Name}", function.tok, lowering.Failure ?? "an expression outside the fragment"); }
      }
      declarations.Add(body == null ? header : $"{header} {{ {body} }}");
      return name;

      string? Fail(string? reason) {
        failure ??= reason;
        return null;
      }
    }

    private void CheckInstanceBounds(Function function, IReadOnlyList<Microsoft.Boogie.Type> typeArguments) {
      if (typeArguments.Max(Depth) > MaxTypeDepth) {
        Overflow ??= $"specializing {function.Name} needs a type argument nested deeper than {MaxTypeDepth}";
      }
      if (instances.Values.Sum(list => list.Count) >= MaxInstances) {
        Overflow ??= $"specialization needs more than {MaxInstances} instances of polymorphic functions";
      }
    }

    /// <summary>Records an instance of a polymorphic function, declared or expanded, for the axioms over types.</summary>
    private void RegisterInstance((Function Function, string) key, IReadOnlyList<Microsoft.Boogie.Type> typeArguments) {
      if (typeArguments.Count == 0 || !registered.Add(key)) { return; }
      if (!instances.TryGetValue(key.Function, out var list)) { instances[key.Function] = list = []; }
      list.Add(typeArguments);
    }

    private readonly HashSet<(Function, string)> registered = [];

    /// <summary>
    /// Records the use of a function whose call is expanded, exactly as <see cref="Function"/> records a call: the
    /// native pruner sees the program before Boogie expands it, so the axioms reached through the function, and those
    /// over the types of its instance, stay relevant. False if the instance is outside the bounds or not modeled.
    /// </summary>
    public bool UseInline(Function function, IReadOnlyList<Microsoft.Boogie.Type> typeArguments) {
      var typeSorts = typeArguments.Select(argument => Sort(argument)).ToList();
      if (typeSorts.Any(sort => sort == null)) { return false; }
      var instance = (function, string.Join(",", typeSorts));
      if (typeArguments.Count != 0 && !registered.Contains(instance)) {
        CheckInstanceBounds(function, typeArguments);
        if (Overflow != null) { return false; }
      }
      used.Add(function);
      RegisterInstance(instance, typeArguments);
      return true;
    }

    /// <summary>The most nodes the fully expanded body of an inline function may have for its calls to be expanded.</summary>
    public const int MaxInlinedNodes = 1000;

    private readonly Dictionary<Function, InlineBody?> inlineBodies = new();

    /// <summary>
    /// The measured body of a function whose calls are expanded, or null. Boogie gives a function a body exactly when
    /// it is <c>{:inline}</c>, and expands every call of it, in a trigger too, when it translates to the solver's
    /// language. A function that can reach itself through such bodies (which Boogie rejects), or whose expansion is too
    /// large, keeps its calls and its definition as an axiom.
    /// </summary>
    public InlineBody? Inline(Function function) {
      if (function.Body == null) { return null; }
      if (!inlineBodies.TryGetValue(function, out var known)) {
        inlineBodies[function] = known =
          B3Attributes.Rejection(function.Attributes) == null && !ReachesItself(function) ? Measure(function) : null;
      }
      return known;
    }

    private static bool ReachesItself(Function function) {
      var seen = new HashSet<Function>();
      var pending = new Stack<Function>([function]);
      while (pending.TryPop(out var next)) {
        foreach (var callee in SymbolCollector.Collect(next.Body).OfType<Function>().Where(callee => callee.Body != null)) {
          if (callee == function) { return true; }
          if (seen.Add(callee)) { pending.Push(callee); }
        }
      }
      return false;
    }

    /// <summary>
    /// The size of a body with the calls inside it expanded, and how often each formal then occurs. Both are
    /// computed without expanding, so a chain of functions that each call the previous one twice is measured in
    /// linear time. Null past <see cref="MaxInlinedNodes"/>.
    /// </summary>
    private InlineBody? Measure(Function function) {
      long nodes = 0;
      var uses = new long[function.InParams.Count];
      return Walk(function.Body, 1) ? new InlineBody(uses) { Nodes = nodes } : null;

      bool Walk(Expr expr, long times) {
        nodes += times;
        if (nodes > MaxInlinedNodes || !RuntimeHelpers.TryEnsureSufficientExecutionStack()) { return false; }
        switch (expr) {
          case IdentifierExpr identifier:
            var formal = function.InParams.IndexOf(identifier.Decl);
            if (formal >= 0) { uses[formal] += times; }
            return true;
          case NAryExpr nary:
            var callee = nary.Fun is FunctionCall { Func: { } called } ? Inline(called) : null;
            nodes += times * (callee?.Nodes ?? 0);
            // An argument the callee does not use is lowered all the same.
            return nary.Args.Select((arg, i) => Walk(arg, times * Math.Max(1, callee?.Uses[i] ?? 1))).All(small => small);
          case BvExtractExpr extract:
            return Walk(extract.Bitvector, times);
          case BvConcatExpr concat:
            return Walk(concat.E0, times) && Walk(concat.E1, times);
          case OldExpr old:
            return Walk(old.Expr, times);
          case BinderExpr binder:
            for (var trigger = (binder as QuantifierExpr)?.Triggers; trigger != null; trigger = trigger.Next) {
              if (!trigger.Tr.All(term => Walk(term, times))) { return false; }
            }
            return Walk(binder.Body, times);
          case LetExpr let:
            return let.Rhss.All(rhs => Walk(rhs, times)) && Walk(let.Body, times);
          default:
            return true;
        }
      }
    }

    /// <summary>A type with the type variables of <paramref name="types"/> replaced by their values.</summary>
    public static Microsoft.Boogie.Type Ground(Microsoft.Boogie.Type type, IReadOnlyDictionary<TypeVariable, Microsoft.Boogie.Type> types) =>
      types.Count == 0 ? type : Expand(type).Substitute(types.ToDictionary(pair => pair.Key, pair => pair.Value));

    private static int Depth(Microsoft.Boogie.Type type) => Expand(type) switch {
      CtorType ctor => 1 + ctor.Arguments.Select(Depth).DefaultIfEmpty(0).Max(),
      MapType map => 1 + map.Arguments.Append(map.Result).Select(Depth).Max(),
      _ => 1
    };

    /// <summary>
    /// Lowers eligible axioms whole as their symbols and type instances come into use. Reachability
    /// in Boogie's declaration graph bounds this fixpoint when native declaration pruning is enabled.
    /// An axiom the fragment cannot express is dropped.
    /// </summary>
    public List<string> IncludeAxioms(IReadOnlyList<Axiom> candidates, B3AxiomDependencies? dependencies,
      IReadOnlySet<Axiom>? available, IReadOnlySet<Axiom>? reachable) {
      var included = new List<string>();
      var done = new HashSet<Axiom>();
      var polymorphic = new HashSet<Axiom>();
      bool changed;
      do {
        changed = false;
        foreach (var axiom in candidates) {
          if (Overflow != null) { return included; }
          if (done.Contains(axiom) || reachable != null && !reachable.Contains(axiom)) { continue; }
          var relevant = axiom.CanHide && dependencies != null
            ? available?.Contains(axiom) ?? dependencies.AvailableWithoutHiding(axiom, used)
            : Relevant(axiom);
          if (!relevant) { continue; }
          if (B3Attributes.Rejection(axiom.Attributes) is { } rejected) {
            done.Add(axiom);
            Lose("an axiom", axiom.tok, $"it carries {rejected}");
            continue;
          }
          if (axiom.Expr is ForallExpr { TypeParameters.Count: > 0 } overTypes) {
            // Instantiated again whenever new instances come into use, at the types they determine.
            polymorphic.Add(axiom);
            foreach (var (key, types) in Instantiations(overTypes)) {
              if (!instantiated.Add((axiom, key))) { continue; }
              if (instantiated.Count > MaxInstances) {
                Overflow ??= $"specialization needs more than {MaxInstances} instances of axioms over types";
                return included;
              }
              var instance = new ExprLowering(this, new Dictionary<Variable, string>(), types, typeBinder: overTypes);
              var loweredInstance = Closed(() => instance.Lower(overTypes));
              if (loweredInstance == null) {
                Lose($"an axiom at the types {key}", axiom.tok, instance.Failure ?? "an expression outside the fragment");
                continue;
              }
              included.Add($"axiom {loweredInstance}");
              changed = true;
            }
            continue;
          }
          done.Add(axiom);
          var lowering = new ExprLowering(this, new Dictionary<Variable, string>());
          var lowered = Closed(() => lowering.Lower(axiom.Expr));
          if (lowered == null) {
            Lose("an axiom", axiom.tok, lowering.Failure ?? "an expression outside the fragment");
            continue;
          }
          included.Add($"axiom {lowered}");
          changed = true;
        }
      } while (changed);
      foreach (var axiom in polymorphic.Where(axiom => !instantiated.Any(pair => pair.Item1 == axiom))) {
        Lose("an axiom over types", axiom.tok, "no instance in use determines its type variables");
      }
      return included;
    }

    /// <summary>
    /// The ground instantiations of an axiom's type variables that the instances in use determine: each call of
    /// a polymorphic function in the axiom is matched against each instance of that function in use, and each
    /// type variable takes every type a match gives it. A variable no match determines leaves the axiom without
    /// an instance. The key is the instantiation's sorts, in the order of the type variables.
    /// </summary>
    private List<(string Key, Dictionary<TypeVariable, Microsoft.Boogie.Type> Types)> Instantiations(QuantifierExpr overTypes) {
      var variables = overTypes.TypeParameters;
      var candidates = variables.ToDictionary(variable => variable, _ => new List<Microsoft.Boogie.Type>());
      foreach (var call in PolymorphicCalls.Collect(overTypes)) {
        var function = ((FunctionCall)call.Fun).Func;
        if (!instances.TryGetValue(function, out var inUse)) { continue; }
        var pattern = function.TypeParameters.Select(parameter => call.TypeParameters[parameter]).ToList();
        foreach (var instance in inUse.ToList()) {
          var binding = new Dictionary<TypeVariable, Microsoft.Boogie.Type>();
          if (!pattern.Zip(instance).All(pair => Match(pair.First, pair.Second, binding, variables))) { continue; }
          foreach (var (variable, type) in binding) {
            if (!candidates[variable].Any(known => known.Equals(type))) { candidates[variable].Add(type); }
          }
        }
      }
      var result = new List<(string, Dictionary<TypeVariable, Microsoft.Boogie.Type>)>();
      if (candidates.Values.Any(list => list.Count == 0)) { return result; }
      IEnumerable<Dictionary<TypeVariable, Microsoft.Boogie.Type>> product = [new()];
      foreach (var variable in variables) {
        product = product.SelectMany(partial => candidates[variable].Select(type =>
          new Dictionary<TypeVariable, Microsoft.Boogie.Type>(partial) { [variable] = type }));
      }
      foreach (var types in product) {
        var sorts = variables.Select(variable => Sort(types[variable])).ToList();
        if (sorts.Any(sort => sort == null)) { continue; }
        result.Add((string.Join(",", sorts), types));
      }
      return result;
    }

    /// <summary>Matches a type over <paramref name="variables"/> against a ground type, extending the binding.</summary>
    private static bool Match(Microsoft.Boogie.Type pattern, Microsoft.Boogie.Type actual,
      Dictionary<TypeVariable, Microsoft.Boogie.Type> binding, List<TypeVariable> variables) {
      pattern = Expand(pattern);
      actual = Expand(actual);
      if (pattern is TypeVariable variable && variables.Contains(variable)) {
        if (binding.TryGetValue(variable, out var bound)) { return bound.Equals(actual); }
        binding[variable] = actual;
        return true;
      }
      return pattern switch {
        CtorType ctor => actual is CtorType other && other.Decl == ctor.Decl &&
                         other.Arguments.Count == ctor.Arguments.Count &&
                         ctor.Arguments.Zip(other.Arguments).All(pair => Match(pair.First, pair.Second, binding, variables)),
        MapType map => actual is MapType other && map.TypeParameters.Count == 0 && other.TypeParameters.Count == 0 &&
                       other.Arguments.Count == map.Arguments.Count &&
                       map.Arguments.Append(map.Result).Zip(other.Arguments.Append(other.Result))
                         .All(pair => Match(pair.First, pair.Second, binding, variables)),
        _ => pattern.Equals(actual)
      };
    }

    private bool Relevant(Axiom axiom) {
      if (used.Any(symbol => symbol is Function { DefinitionAxioms: var definitions } && definitions.Contains(axiom) ||
                             symbol is Constant { DefinitionAxioms: var constantDefinitions } &&
                             constantDefinitions.Contains(axiom))) {
        return true;
      }
      // This is B3's demand rule. The separate graph filter accounts for Boogie's dependency edges.
      var triggers = SymbolCollector.Triggers(axiom.Expr).Where(symbols => symbols.Count != 0).ToList();
      if (triggers.Count != 0 && !axiom.Attributes.FindBoolAttribute("include_dep")) {
        return triggers.Any(symbols => symbols.All(used.Contains));
      }
      return SymbolCollector.Collect(axiom.Expr).Any(used.Contains);
    }
  }

  /// <summary>
  /// One value a lambda captures: a variable free in its body, read in the current state, or a global variable
  /// read inside <c>old</c> in its body, read in the old state (<see cref="Old"/>).
  /// </summary>
  private sealed record Capture(Variable Variable, bool Old);

  /// <summary>The values a lambda captures.</summary>
  private static class Captures {
    /// <summary>
    /// What the lambda captures, in the order it first occurs: each variable free in its body, globals included,
    /// other than constants; and each global variable that occurs free inside an <c>old</c> in its body, as a
    /// capture of its old value, as the pinned Boogie's lambda lifting reads it (LambdaHelper.LiftLambdaMaxHoles
    /// replaces such a global <c>g</c> by <c>old(g)</c>, a hole evaluated where the lambda is). A global read both
    /// in and out of <c>old</c> is two captures. Inside <c>old</c> any other variable keeps its current value, so it
    /// is an ordinary capture.
    /// </summary>
    public static List<Capture> Of(LambdaExpr lambda) {
      var result = new List<Capture>();
      Walk(lambda.Body, [.. lambda.Dummies], false, result);
      return result;
    }

    private static void Walk(Expr? expr, HashSet<Variable> bound, bool inOld, List<Capture> result) {
      if (!RuntimeHelpers.TryEnsureSufficientExecutionStack()) { return; }
      switch (expr) {
        case IdentifierExpr { Decl: Variable variable and not Constant }:
          if (!bound.Contains(variable)) {
            var capture = new Capture(variable, inOld && variable is GlobalVariable);
            if (!result.Contains(capture)) { result.Add(capture); }
          }
          break;
        case NAryExpr nary:
          foreach (var arg in nary.Args) { Walk(arg, bound, inOld, result); }
          break;
        case BvExtractExpr extract:
          Walk(extract.Bitvector, bound, inOld, result);
          break;
        case BvConcatExpr concat:
          Walk(concat.E0, bound, inOld, result);
          Walk(concat.E1, bound, inOld, result);
          break;
        case OldExpr old:
          Walk(old.Expr, bound, true, result);
          break;
        case BinderExpr binder:
          var inner = new HashSet<Variable>(bound);
          inner.UnionWith(binder.Dummies);
          if (binder is QuantifierExpr quantifier) {
            for (var trigger = quantifier.Triggers; trigger != null; trigger = trigger.Next) {
              foreach (var term in trigger.Tr) { Walk(term, inner, inOld, result); }
            }
          }
          Walk(binder.Body, inner, inOld, result);
          break;
        case LetExpr let:
          foreach (var rhs in let.Rhss) { Walk(rhs, bound, inOld, result); }
          var letBound = new HashSet<Variable>(bound);
          letBound.UnionWith(let.Dummies);
          Walk(let.Body, letBound, inOld, result);
          break;
      }
    }
  }

  /// <summary>The calls of polymorphic functions in an expression, triggers included.</summary>
  private static class PolymorphicCalls {
    public static List<NAryExpr> Collect(Expr expr) {
      var calls = new List<NAryExpr>();
      Walk(expr, calls);
      return calls;
    }

    private static void Walk(Expr? expr, List<NAryExpr> calls) {
      if (!RuntimeHelpers.TryEnsureSufficientExecutionStack()) { return; }
      switch (expr) {
        case NAryExpr nary:
          if (nary.Fun is FunctionCall { Func.TypeParameters.Count: > 0 }) { calls.Add(nary); }
          foreach (var arg in nary.Args) { Walk(arg, calls); }
          break;
        case BvExtractExpr extract:
          Walk(extract.Bitvector, calls);
          break;
        case BvConcatExpr concat:
          Walk(concat.E0, calls);
          Walk(concat.E1, calls);
          break;
        case OldExpr old:
          Walk(old.Expr, calls);
          break;
        case QuantifierExpr quantifier:
          for (var trigger = quantifier.Triggers; trigger != null; trigger = trigger.Next) {
            foreach (var term in trigger.Tr) { Walk(term, calls); }
          }
          Walk(quantifier.Body, calls);
          break;
        case LambdaExpr lambda:
          Walk(lambda.Body, calls);
          break;
        case LetExpr let:
          foreach (var rhs in let.Rhss) { Walk(rhs, calls); }
          Walk(let.Body, calls);
          break;
      }
    }
  }

  /// <summary>The B3 sort of a map type, and its select and store functions.</summary>
  internal sealed record MapSort(string Sort, string Select, string Store, IReadOnlyList<string> Indexes, string Result);

  /// <summary>An inline function's fully expanded body: its nodes, and how often each formal occurs in it.</summary>
  internal sealed record InlineBody(long[] Uses) {
    public long Nodes { get; init; }
  }

  /// <summary>The functions and constants an expression mentions, in the expression forms the fragment lowers.</summary>
  private static class SymbolCollector {
    public static HashSet<Declaration> Collect(Expr expr) {
      var symbols = new HashSet<Declaration>();
      Walk(expr, symbols);
      return symbols;
    }

    /// <summary>The functions and constants of each trigger of each quantifier in an expression, nested ones included.</summary>
    public static List<HashSet<Declaration>> Triggers(Expr expr) {
      var result = new List<HashSet<Declaration>>();
      WalkTriggers(expr, result);
      return result;
    }

    private static void WalkTriggers(Expr? expr, List<HashSet<Declaration>> result) {
      if (!RuntimeHelpers.TryEnsureSufficientExecutionStack()) { return; }
      switch (expr) {
        case NAryExpr nary:
          foreach (var arg in nary.Args) { WalkTriggers(arg, result); }
          break;
        case BvExtractExpr extract:
          WalkTriggers(extract.Bitvector, result);
          break;
        case BvConcatExpr concat:
          WalkTriggers(concat.E0, result);
          WalkTriggers(concat.E1, result);
          break;
        case OldExpr old:
          WalkTriggers(old.Expr, result);
          break;
        case QuantifierExpr quantifier:
          for (var trigger = quantifier.Triggers; trigger != null; trigger = trigger.Next) {
            var symbols = new HashSet<Declaration>();
            foreach (var term in trigger.Tr) { Walk(term, symbols); }
            result.Add(symbols);
          }
          WalkTriggers(quantifier.Body, result);
          break;
        case LambdaExpr lambda:
          WalkTriggers(lambda.Body, result);
          break;
        case LetExpr let:
          foreach (var rhs in let.Rhss) { WalkTriggers(rhs, result); }
          WalkTriggers(let.Body, result);
          break;
      }
    }

    private static void Walk(Expr? expr, HashSet<Declaration> symbols) {
      // Too deep to walk: the symbols found so far decide relevance, which only steers what is included.
      if (!RuntimeHelpers.TryEnsureSufficientExecutionStack()) { return; }
      switch (expr) {
        case IdentifierExpr { Decl: Constant constant }:
          symbols.Add(constant);
          break;
        case NAryExpr nary:
          if (nary.Fun is FunctionCall { Func: { } function }) { symbols.Add(function); }
          foreach (var arg in nary.Args) { Walk(arg, symbols); }
          break;
        case BvExtractExpr extract:
          Walk(extract.Bitvector, symbols);
          break;
        case BvConcatExpr concat:
          Walk(concat.E0, symbols);
          Walk(concat.E1, symbols);
          break;
        case OldExpr old:
          Walk(old.Expr, symbols);
          break;
        case QuantifierExpr quantifier:
          Walk(quantifier.Body, symbols);
          for (var trigger = quantifier.Triggers; trigger != null; trigger = trigger.Next) {
            foreach (var term in trigger.Tr) { Walk(term, symbols); }
          }
          break;
        case LambdaExpr lambda:
          Walk(lambda.Body, symbols);
          break;
        case LetExpr let:
          foreach (var rhs in let.Rhss) { Walk(rhs, symbols); }
          Walk(let.Body, symbols);
          break;
      }
    }
  }

  /// <summary>
  /// The right-hand sides of the lets in one expression, in order. The vendored B3 drops the incarnations of the
  /// variables bound inside a let's right-hand side (<c>Incarnations.CreateForBoundVariables</c> extends the
  /// incarnations from before the right-hand side), so its substitution halts on them. No right-hand side here
  /// binds a variable: a let inside one floats out ahead of it, which only reorders definitions, since every
  /// bound name is fresh and every term is total; and a right-hand side that contains a quantifier is not bound
  /// but substituted for its variable. A later right-hand side that reads such a variable then contains the
  /// quantifier too, and is substituted in its turn (https://github.com/erniecohen/dafny/issues/747).
  /// </summary>
  internal sealed class LetSink {
    /// <summary>
    /// The longest right-hand side that is substituted. Each use copies it, so a chain of lets that each read the
    /// previous one twice would grow exponentially; past this length the expression is outside the fragment.
    /// </summary>
    public const int MaxSubstitutedChars = 1024 * 1024;
    public readonly List<(string Name, string Sort, string Rhs)> Bindings = [];
    /// <summary>Whether the right-hand side being lowered contains a quantifier, its own or a substituted one.</summary>
    public bool Binder;
  }

  /// <summary>
  /// Lowers expressions over an environment of lowered variables. A null result means the expression is
  /// outside the fragment; <see cref="Failure"/> then says why, for the first part that could not be
  /// lowered. Nested binders share their root's <see cref="Failure"/>.
  ///
  /// <paramref name="old"/> is the state <c>old(e)</c> reads (P5): the lowered name of each global variable's
  /// old value, which is its value on entry to the implementation, or before a call in the callee's
  /// postconditions. As in Boogie, <c>old</c> changes only global variables; every other variable keeps its
  /// meaning inside it. Null where no state is in scope (an axiom, a function body): no global variable is in
  /// the environment there, so whatever reads one cannot be lowered, inside <c>old</c> or not.
  /// </summary>
  internal sealed class ExprLowering(Symbols symbols, Dictionary<Variable, string> environment,
    IReadOnlyDictionary<TypeVariable, Microsoft.Boogie.Type>? types = null, ExprLowering? root = null,
    QuantifierExpr? typeBinder = null, IReadOnlyDictionary<Variable, string>? old = null, LetSink? sink = null) {
    private string? failure;
    private ExprLowering Root => root ?? this;
    private readonly IReadOnlyDictionary<TypeVariable, Microsoft.Boogie.Type> types =
      types ?? new Dictionary<TypeVariable, Microsoft.Boogie.Type>();

    /// <summary>The B3 sort of a type under this lowering's type arguments.</summary>
    private string? SortOf(Microsoft.Boogie.Type? type, out string? why) {
      why = null;
      return type == null ? symbols.Sort(type, out why) : symbols.CarriedSort(type, this.types, out why);
    }

    private string? SortOf(Microsoft.Boogie.Type? type) => SortOf(type, out _);

    /// <summary>Why the last expression that could not be lowered is outside the fragment.</summary>
    public string? Failure => Root.failure;

    private string? Fail(string reason) {
      Root.failure ??= reason;
      return null;
    }

    public string? Lower(Expr expr) {
      // An expression too deep to lower on this thread's stack is outside the fragment.
      if (!RuntimeHelpers.TryEnsureSufficientExecutionStack()) { return Fail("an expression too deeply nested"); }
      switch (expr) {
        case LiteralExpr { isBool: true } literal:
          return literal.asBool ? "true" : "false";
        case LiteralExpr { isBigNum: true } literal:
          var digits = literal.asBigNum.ToString();
          return digits.StartsWith('-') ? $"(- {digits[1..]})" : digits;
        case LiteralExpr { isBigDec: true } literal:
          // Boogie's SMT linearizer uses the exact decimal expansion of the BigDec's magnitude.
          var decimalValue = literal.asBigDec;
          var magnitude = decimalValue.Abs.ToDecimalString();
          return decimalValue.IsNegative ? $"(- {magnitude})" : magnitude;
        case LiteralExpr { isBvConst: true } literal:
          return B3BitVectors.Literal(literal.asBvConst, literal.Type) ??
                 Fail($"the bitvector literal {literal} of type {literal.Type}");
        case LiteralExpr literal:
          return Fail($"the literal {literal} of type {literal.Type}");
        case IdentifierExpr { Decl: Constant constant }:
          return symbols.Constant(constant) is { } c ? $"{c}()" : Fail(symbols.WhyUnmodeled(constant));
        case IdentifierExpr { Decl: GlobalVariable global }:
          // A global variable is in the environment only where a state is in scope, and only if it is modeled.
          return Read(global) ?? Fail(
            symbols.Sort(global.TypedIdent.Type, out var globalWhy) == null ? $"the global variable {global.Name}: {globalWhy}"
            : B3Attributes.Rejection(global.Attributes) is { } globalRejected ? $"the global variable {global.Name}: it carries {globalRejected}"
            : $"the global variable {global.Name}, which is not in scope here");
        case IdentifierExpr { Decl: { } variable }:
          return Read(variable) ?? Fail(
            SortOf(variable.TypedIdent.Type, out var why) == null ? $"the variable {variable.Name}: {why}"
            : B3Attributes.Rejection(variable.Attributes) is { } rejected ? $"the variable {variable.Name}: it carries {rejected}"
            : $"the variable {variable.Name}, which is not modeled here");
        case OldExpr oldExpr:
          return LowerOld(oldExpr);
        case BvExtractExpr extract:
          return Lower(extract.Bitvector) is { } operand
            ? B3BitVectors.Extract(extract.End - 1, extract.Start, B3BitVectors.Width(extract.Bitvector.Type),
                B3BitVectors.Width(extract.Type), operand) ?? Fail("an invalid bitvector extract")
            : null;
        case BvConcatExpr concat:
          return Lower(concat.E0) is { } high && Lower(concat.E1) is { } low
            ? B3BitVectors.Concat(B3BitVectors.Width(concat.E0.Type), B3BitVectors.Width(concat.E1.Type),
                B3BitVectors.Width(concat.Type), high, low) ?? Fail("an invalid bitvector concat")
            : null;
        case NAryExpr nary:
          return LowerNAry(nary);
        case QuantifierExpr quantifier:
          return LowerQuantifier(quantifier);
        case LetExpr let:
          return LowerLet(let);
        case LambdaExpr lambda:
          return LowerLambda(lambda);
        default:
          return Fail($"an expression of the unsupported kind {expr.GetType().Name}");
      }
    }

    /// <summary>
    /// The term for a variable in scope, or null. It is a name, except for a let variable whose right-hand side
    /// contains a quantifier (<see cref="Bind"/>), and for a formal of an expanded inline function
    /// (<see cref="Expand"/>): each stands for its value, so a right-hand side that reads one whose value contains a
    /// quantifier contains the quantifier too.
    /// </summary>
    private string? Read(Variable variable) {
      var value = environment.GetValueOrDefault(variable);
      if (sink != null && value != null && ContainsQuantifier(value)) { sink.Binder = true; }
      return value;
    }

    private static bool ContainsQuantifier(string term) =>
      term.Contains("(forall ", StringComparison.Ordinal) || term.Contains("(exists ", StringComparison.Ordinal);

    /// <summary>The top of the pattern term being lowered, or null.</summary>
    private Expr? PatternTerm { get; init; }

    /// <summary>
    /// The most characters the arguments of one call may take in its expansion. A formal that occurs twice copies its
    /// argument twice, so nested calls would grow exponentially; past this length a call stays a call.
    /// </summary>
    public const int MaxInlinedChars = 64 * 1024;

    /// <summary>
    /// A call of an inline function as the function's body, with each formal replaced by its lowered argument, as
    /// Boogie expands it, in a term and in a trigger alike. The body is lowered with the formals alone in scope, at the
    /// types of the instance, and its binders get fresh names, so no variable is captured. Null if the call has to
    /// stay a call of the declared function: the expansion is too large, or the body is outside the fragment.
    /// </summary>
    private string? Expand(NAryExpr call, Function function, InlineBody inline,
      IReadOnlyList<Microsoft.Boogie.Type> typeArguments, IReadOnlyList<string?> args, LetSink target) {
      if (args.Select((arg, i) => inline.Uses[i] * arg!.Length).Sum() > MaxInlinedChars) { return null; }
      var instanceTypes = new Dictionary<TypeVariable, Microsoft.Boogie.Type>();
      for (var i = 0; i < typeArguments.Count; i++) { instanceTypes[function.TypeParameters[i]] = typeArguments[i]; }
      var formals = new Dictionary<Variable, string>();
      for (var i = 0; i < args.Count; i++) {
        if (symbols.CarriedSort(function.InParams[i].TypedIdent.Type, instanceTypes, out _) is not { } formal ||
            SortOf(call.Args[i].Type) is not { } actual || symbols.Cast(args[i]!, actual, formal) is not { } cast) {
          return null;
        }
        formals[function.InParams[i]] = cast;
      }
      if (symbols.CarriedSort(function.OutParams[0].TypedIdent.Type, instanceTypes, out _) is not { } returned ||
          SortOf(call.Type) is not { } expected || !symbols.UseInline(function, typeArguments)) {
        return null;
      }
      var bindings = target.Bindings.Count;
      var binder = target.Binder;
      var lowering = new ExprLowering(symbols, formals, instanceTypes, sink: target) {
        PatternTerm = ReferenceEquals(call, PatternTerm) ? Bare(function.Body) : null
      };
      if (lowering.Lower(function.Body) is { } body && symbols.Cast(body, returned, expected) is { } value) { return value; }
      target.Bindings.RemoveRange(bindings, target.Bindings.Count - bindings);
      target.Binder = binder;
      return null;
    }

    /// <summary>
    /// Whether the terms can be one pattern. Expanding an inline function can leave a term that cannot: a variable or a
    /// literal alone, a Boolean operator other than equality, a conditional, or no occurrence of some bound variable.
    /// The pinned Z3 ignores a native pattern with such a term, with a warning (a lone variable is an error there),
    /// and B3 rejects a program whose pattern misses a bound variable, so the pattern is dropped.
    /// </summary>
    private static bool IsPattern(IReadOnlyList<string> terms, IEnumerable<string> bound) =>
      terms.All(term => term.Contains('(') &&
                        !NotInPatterns.Any(part => term.Contains(part, StringComparison.Ordinal))) &&
      bound.All(name => terms.Any(term => Mentions(term, name)));

    private static readonly string[] NotInPatterns = [" && ", " || ", " ==> ", " != ", "(! ", "(if ("];

    /// <summary>Whether a term contains a generated name, and not only a longer one that starts with it.</summary>
    private static bool Mentions(string term, string name) {
      for (var at = term.IndexOf(name, StringComparison.Ordinal); at >= 0;
           at = term.IndexOf(name, at + 1, StringComparison.Ordinal)) {
        var end = at + name.Length;
        if (end == term.Length || !char.IsAsciiDigit(term[end])) { return true; }
      }
      return false;
    }

    /// <summary>Whether a term is a Boolean, integer or real literal.</summary>
    private static bool IsLiteral(string term) =>
      term is "true" or "false" || (term.StartsWith("(- ") ? term[3..^1] : term).All(c => char.IsAsciiDigit(c) || c == '.');

    /// <summary>
    /// <c>old(e)</c> is <c>e</c> with each global variable read in the old state (<paramref name="old"/>), as
    /// Boogie's substitution of old expressions reads it; a nested <c>old</c> reads the same state. Without a
    /// state in scope no global variable can be lowered, so <c>old</c> is the identity there.
    /// </summary>
    private string? LowerOld(OldExpr oldExpr) {
      if (old == null) { return Lower(oldExpr.Expr); }
      var inner = new Dictionary<Variable, string>(environment);
      foreach (var (global, name) in old) { inner[global] = name; }
      return new ExprLowering(symbols, inner, types, Root, typeBinder, old, sink).Lower(oldExpr.Expr);
    }

    private string? LowerNAry(NAryExpr nary) {
      // An operator outside the table below fails explicitly, before its arguments are looked at.
      if (nary.Fun is not (BinaryOperator or UnaryOperator or FunctionCall or IfThenElse or TypeCoercion
          or ArithmeticCoercion or MapSelect or MapStore)) {
        return Fail($"the operator {nary.Fun.FunctionName}");
      }
      // A bitvector builtin may bind its operands (B3BitVectors.Rotate), so they are lowered as right-hand sides.
      // So are the arguments of an inline function, which its body may read in a right-hand side.
      var inline = nary.Fun is FunctionCall { Func: { } inlined } && !IsIdentity(inlined, nary) ? symbols.Inline(inlined) : null;
      var target = inline != null || nary.Fun is FunctionCall { Func: { } bound } && BitVectorAttribute(bound) != null
        ? sink ?? new LetSink() : null;
      var binder = false;
      var args = nary.Args.Select(arg => {
        if (target == null) { return Lower(arg); }
        var value = LowerRhs(target, arg, out var argBinder, inline == null);
        binder |= argBinder;
        return value;
      }).ToList();
      if (args.Any(a => a == null)) { return null; }
      switch (nary.Fun) {
        case BinaryOperator { Op: BinaryOperator.Opcode.RealDiv }:
          // Boogie embeds each integer operand of real division independently.
          var left = RealOperand(nary.Args[0], args[0]!);
          var right = RealOperand(nary.Args[1], args[1]!);
          return left != null && right != null ? $"({left} / {right})" : null;
        case BinaryOperator binary:
          var op = binary.Op switch {
            BinaryOperator.Opcode.Add => "+", BinaryOperator.Opcode.Sub => "-", BinaryOperator.Opcode.Mul => "*",
            BinaryOperator.Opcode.Div => "div", BinaryOperator.Opcode.Mod => "mod",
            BinaryOperator.Opcode.Eq => "==", BinaryOperator.Opcode.Neq => "!=",
            BinaryOperator.Opcode.Lt => "<", BinaryOperator.Opcode.Le => "<=",
            BinaryOperator.Opcode.Gt => ">", BinaryOperator.Opcode.Ge => ">=",
            BinaryOperator.Opcode.And => "&&", BinaryOperator.Opcode.Or => "||",
            BinaryOperator.Opcode.Imp => "==>", BinaryOperator.Opcode.Iff => "<==>",
            _ => null
          };
          if (op == null) { return Fail($"the operator {binary.FunctionName}"); }
          if (op is "+" or "-" or "*" or "div" or "mod" or "<" or "<=" or ">" or ">=") {
            var operandSort = SortOf(nary.Args[0].Type);
            if (operandSort != SortOf(nary.Args[1].Type) ||
                (operandSort != "int" && (operandSort != "real" || op is "div" or "mod"))) {
              return Fail($"the operator {binary.FunctionName} over {nary.Args[0].Type} and {nary.Args[1].Type}");
            }
          }
          if (op is "==" or "<==>" or "!=" && ReferenceEquals(nary, PatternTerm)) {
            // Only an expanded body puts an equality at the top of a pattern. Boogie prints one with a literal as its
            // other side (SMTLibExprLineariser.WriteTriggers).
            if (IsLiteral(args[0]!)) { return args[1]; }
            if (IsLiteral(args[1]!)) { return args[0]; }
          }
          return $"({args[0]} {op} {args[1]})";
        case UnaryOperator unary:
          return unary.Op switch {
            UnaryOperator.Opcode.Not => $"(! {args[0]})",
            UnaryOperator.Opcode.Neg when SortOf(nary.Args[0].Type) is "int" or "real" => $"(- {args[0]})",
            _ => Fail($"the operator {unary.FunctionName} over {nary.Args[0].Type}")
          };
        case ArithmeticCoercion coercion:
          return (coercion.Coercion, SortOf(nary.Args[0].Type), SortOf(nary.Type)) switch {
            (ArithmeticCoercion.CoercionType.ToInt, "real", "int") => $"@to_int({args[0]})",
            (ArithmeticCoercion.CoercionType.ToReal, "int", "real") => $"@to_real({args[0]})",
            _ => Fail($"the arithmetic coercion from {nary.Args[0].Type} to {nary.Type}")
          };
        case FunctionCall { Func: { } function } when BitVectorAttribute(function) is { } attribute:
          var builtin = B3BitVectors.LowerBuiltin(function, attribute, nary, args, SortOf,
            (sort, value) => Bind(target!, binder, sort, value), out var reason);
          if (builtin == null) { return Fail(reason); }
          symbols.UseBuiltin(function);
          return Close(target!, builtin);
        case FunctionCall { Func: { } function } when IsIdentity(function, nary):
          // The program defines the function as the identity (see ProvenIdentities), so a call is its
          // argument; the defining axiom is an assumption of the Boogie program in any case.
          symbols.Erase(function);
          return args[0];
        case FunctionCall { Func: { } function }:
          var typeArguments = function.TypeParameters
            .Select(parameter => Symbols.Ground(nary.TypeParameters[parameter], types)).ToList();
          if (inline != null && Expand(nary, function, inline, typeArguments, args, target!) is { } expansion) {
            return Close(target!, expansion);
          }
          if (symbols.Function(function, typeArguments, out var functionWhy) is not { } name) {
            return Fail(functionWhy ?? $"the function {function.Name}");
          }
          // Each argument and the result cross between the caller's sorts and the instance's, where a value of
          // the function's type variable at int or bool is in the carrier: cast there, as the encoding does.
          var instanceTypes = new Dictionary<TypeVariable, Microsoft.Boogie.Type>();
          for (var i = 0; i < function.TypeParameters.Count; i++) { instanceTypes[function.TypeParameters[i]] = typeArguments[i]; }
          var passed = new List<string>();
          for (var i = 0; i < args.Count; i++) {
            if (symbols.CarriedSort(function.InParams[i].TypedIdent.Type, instanceTypes, out _) is not { } formal ||
                SortOf(nary.Args[i].Type) is not { } actual || symbols.Cast(args[i]!, actual, formal) is not { } cast) {
              return Fail($"an argument of {function.Name} at the types {string.Join(", ", typeArguments)}");
            }
            passed.Add(cast);
          }
          var call = $"{name}({string.Join(", ", passed)})";
          return symbols.CarriedSort(function.OutParams[0].TypedIdent.Type, instanceTypes, out _) is { } returned &&
                 SortOf(nary.Type) is { } expected && symbols.Cast(call, returned, expected) is { } value
            ? target == null ? value : Close(target, value)
            : Fail($"the result of {function.Name} at the types {string.Join(", ", typeArguments)}");
        case MapSelect or MapStore:
          if (nary.Args[0].Type is { } carried && SortOf(carried, out var carriedWhy) == null) { return Fail(carriedWhy!); }
          if (symbols.Map(nary.Args[0].Type is { } mapType ? Symbols.Ground(mapType, types) : null, out var mapWhy) is not { } map) {
            return Fail(mapWhy!);
          }
          if (Components(nary.Args[0].Type) is not { } components) { return Fail($"the map type {nary.Args[0].Type}"); }
          if (!components.Contains(Symbols.CarrierSort)) {
            return $"{(nary.Fun is MapSelect ? map.Select : map.Store)}({string.Join(", ", args)})";
          }
          // A component is a type variable at a native type: its value is in the carrier here, and the access is the
          // encoding's, through the map's carrier view, with each component of a native type cast there.
          var view = symbols.CarrierView(map);
          var inView = new List<string> { args[0]! };
          for (var i = 1; i < args.Count; i++) {
            var component = i <= map.Indexes.Count ? components[i - 1] : components[^1];
            var componentType = i <= map.Indexes.Count ? view.Indexes[i - 1] : view.Result;
            if (symbols.Cast(args[i]!, component, componentType) is not { } cast) { return Fail($"a component of the map type {nary.Args[0].Type}"); }
            inView.Add(cast);
          }
          return nary.Fun is MapStore ? $"{view.Store}({string.Join(", ", inView)})"
            : symbols.Cast($"{view.Select}({string.Join(", ", inView)})", view.Result, components[^1]) ??
              Fail($"the result of the map type {nary.Args[0].Type}");
        case IfThenElse:
          // B3 writes `if guard then-branch else else-branch`, with nothing between the guard and the branch, so a
          // guard that ends in a name before a branch that starts with "(" would read as a call of that name. The
          // guard is parenthesized, so the branch always starts after it.
          return $"(if ({args[0]}) {args[1]} else {args[2]})";
        case TypeCoercion coercion:
          // A coercion only annotates a type; it is the identity where both sides are the same modeled sort.
          return SortOf(coercion.Type) is { } sort && sort == SortOf(nary.Args[0].Type) ? args[0]
            : Fail($"a coercion from {nary.Args[0].Type} to {coercion.Type}");
        default:
          return Fail($"the operator {nary.Fun.FunctionName}");
      }
    }

    /// <summary>
    /// The sorts the indexes and the result of a map type have here, in order: the carrier where a component is a type
    /// variable at a native type. Null if the type is not a map type or a component is not modeled.
    /// </summary>
    private List<string>? Components(Microsoft.Boogie.Type? type) {
      if (type == null || Symbols.Expand(type) is not MapType map) { return null; }
      var sorts = map.Arguments.Append(map.Result).Select(component => SortOf(component)).ToList();
      return sorts.Any(sort => sort == null) ? null : sorts!;
    }

    private static QKeyValue? BitVectorAttribute(Function function) {
      for (var attribute = function.Attributes; attribute != null; attribute = attribute.Next) {
        if (attribute.Key == "bvbuiltin") { return attribute; }
      }
      return null;
    }

    private string? RealOperand(Expr operand, string value) => SortOf(operand.Type) switch {
      "real" => value,
      "int" => $"@to_real({value})",
      _ => Fail($"real division over {operand.Type}")
    };

    /// <summary>
    /// Whether a call is its argument: the program defines the function as the identity, and at this instance
    /// the call and its argument have the same sort.
    /// </summary>
    private bool IsIdentity(Function function, NAryExpr call) {
      return call.Args.Count == 1 && symbols.Identities.Contains(function) &&
             SortOf(call.Type) is { } sort && sort == SortOf(call.Args[0].Type);
    }

    /// <summary>
    /// The weight of a quantifier with these attributes, as B3's syntax puts it after the bindings. It is read as
    /// Boogie reads it: the first <c>{:weight}</c> with one argument, if that is an integer literal, and otherwise
    /// the default 1, which is not written. A weight only steers instantiation, so one the solver would reject
    /// (above 32 bits, where native verification breaks down) counts as the default.
    /// </summary>
    private static string Weight(QKeyValue? attributes) {
      var weight = QKeyValue.FindExprAttribute(attributes, "weight") is LiteralExpr { isBigNum: true } literal &&
                   literal.asBigNum is { InInt32: true, IsNegative: false } number ? number.ToInt : 1;
      return weight == 1 ? "" : $" weight {weight}";
    }

    private string? LowerQuantifier(QuantifierExpr quantifier) {
      if (quantifier is not (ForallExpr or ExistsExpr)) {
        return Fail($"a {quantifier.GetType().Name}");
      }
      // Only an axiom's own top-level quantifier may bind types: the axiom is instantiated at ground types.
      if (quantifier.TypeParameters.Count != 0 && !ReferenceEquals(quantifier, typeBinder)) {
        return Fail("a quantifier over types outside a top-level axiom");
      }
      if (B3Attributes.Rejection(quantifier.Attributes) is { } rejected) { return Fail($"a quantifier with {rejected}"); }
      // A quantifier over no variables is its body, as natively, and B3's syntax has no empty binder. Dafny's axioms
      // for an extreme predicate without parameters have this form, as does an instance of an axiom over types only.
      // The triggers have nothing to instantiate; they still decide the relevance of an axiom (Symbols.Relevant).
      if (quantifier.Dummies.Count == 0) { return Lower(quantifier.Body); }
      var inner = new Dictionary<Variable, string>(environment);
      var bindings = new List<string>();
      foreach (var dummy in quantifier.Dummies) {
        var type = SortOf(dummy.TypedIdent.Type, out var why);
        if (type == null) { return Fail($"the bound variable {dummy.Name}: {why}"); }
        var name = symbols.NewBound();
        inner[dummy] = name;
        bindings.Add($"{name}: {type}");
      }
      var body = new ExprLowering(symbols, inner, types, Root, old: old).Lower(quantifier.Body);
      if (body == null) { return null; }
      var patterns = new StringBuilder();
      for (var trigger = quantifier.Triggers; trigger != null; trigger = trigger.Next) {
        // A negative trigger only forbids patterns, and is dropped.
        if (!trigger.Pos) { continue; }
        // Each trigger is one multi-term pattern, kept whole or dropped whole: a pattern only steers
        // instantiation, so one the fragment cannot express is dropped, and that is no failure. A pattern cannot
        // contain a quantifier, so one that reads a variable that stands for one is dropped too.
        var terms = trigger.Tr.Select(term => {
          var target = new LetSink();
          var value = new ExprLowering(symbols, inner, types, old: old, sink: target) { PatternTerm = Bare(term) }.Lower(term);
          return value == null || target.Binder ? null : Close(target, value);
        }).ToList();
        if (terms.All(t => t != null) &&
            IsPattern(terms!, quantifier.Dummies.Select(dummy => inner[dummy]))) { patterns.Append($" pattern {string.Join(", ", terms)}"); }
      }
      var kind = quantifier is ForallExpr ? "forall" : "exists";
      if (sink != null) { sink.Binder = true; }
      return $"({kind} {string.Join(", ", bindings)}{Weight(quantifier.Attributes)}{patterns} {body})";
    }

    /// <summary>
    /// A lambda is lifted: a fresh function <c>L</c> over the variables it captures, in the order they first occur,
    /// whose value is the map, defined by <c>forall caps, args :: {L(caps)[args]} L(caps)[args] == body</c>, the
    /// axiom Boogie's own lifting gives it. The body is lowered over the axiom's bound variables, never the
    /// enclosing scope's names, so substitution cannot capture. A call of <c>L</c> at the captures' current values
    /// is the lambda's value. A global variable is captured like any other variable, at its value in the current
    /// state, and a global read inside <c>old</c> is captured at its value in the old state (<see cref="Captures"/>),
    /// so both are read where the lambda is evaluated, as the pinned Boogie's lifting reads them.
    ///
    /// That is the route under free-variable lifting, in a declaration specialized over types, and for a lambda whose
    /// template B3 does not reproduce. Otherwise the lambda is lifted as the pinned Boogie lifts it by default, over
    /// its maximal holes (<see cref="B3LambdaTemplates"/>): <c>L</c> is a function of the holes, its axiom states the
    /// template body, and the lambda's value is <c>L</c> applied to its own hole expressions, evaluated here. Every
    /// occurrence whose template is alpha-equivalent to an earlier one uses that one's function, so the two are
    /// equal maps exactly when their holes are equal, as natively.
    /// </summary>
    private string? LowerLambda(LambdaExpr lambda) {
      if (lambda.TypeParameters.Count != 0) { return Fail("a polymorphic lambda"); }
      if (B3Attributes.Rejection(lambda.Attributes) is { } rejected) { return Fail($"a lambda with {rejected}"); }
      // A lambda whose map type has a type variable at int or bool among its components is not modeled.
      if (lambda.Type is { } carried && SortOf(carried, out var carriedWhy) == null) { return Fail(carriedWhy!); }
      if (symbols.Map(lambda.Type is { } lambdaType ? Symbols.Ground(lambdaType, types) : null, out var mapWhy) is not { } map) {
        return Fail(mapWhy!);
      }
      if (types.Count == 0 && symbols.LambdaTemplates?.Get(lambda) is { } template) {
        var holes = template.Arguments.Select(Lower).ToList();
        if (holes.Any(hole => hole == null)) { return null; }
        var parameters = template.Dummies.Take(holes.Count).Select(variable => new Capture(variable, false)).ToList();
        return LowerLiftedLambda(template.Origin, map, parameters, holes.Select(hole => hole!).ToList(),
          template.Dummies.Skip(holes.Count).ToList(), template.Body);
      }
      var captures = Captures.Of(lambda);
      var arguments = new List<string>();
      foreach (var (capture, inOld) in captures) {
        // A capture of an old value is the global's value in the old state, as LowerOld reads it: the old state's
        // value where one is given for it, and otherwise its current one.
        var value = inOld ? old?.GetValueOrDefault(capture) ?? Read(capture) : Read(capture);
        if (value == null) {
          return Fail(capture is GlobalVariable
            ? $"the global variable {capture.Name}, which is not in scope here"
            : $"the variable {capture.Name}, which is not modeled here");
        }
        arguments.Add(value);
      }
      return LowerLiftedLambda(lambda, map, captures, arguments, lambda.Dummies, lambda.Body);
    }

    private string? LowerLiftedLambda(LambdaExpr origin, MapSort map, List<Capture> captures,
      List<string> arguments, List<Variable> dummies, Expr lambdaBody) {
      var captureSorts = new List<string>();
      foreach (var (capture, _) in captures) {
        if (SortOf(capture.TypedIdent.Type, out var why) is not { } sort) { return Fail($"the variable {capture.Name}: {why}"); }
        captureSorts.Add(sort);
      }
      var argumentSorts = new List<string>();
      foreach (var dummy in dummies) {
        if (SortOf(dummy.TypedIdent.Type, out var why) is not { } sort) { return Fail($"the bound variable {dummy.Name}: {why}"); }
        argumentSorts.Add(sort);
      }
      // The ground types bound where the lambda is, by name in a fixed order; their sorts distinguish int from
      // bool, which share the carrier.
      var typeKey = string.Join(",", types.OrderBy(pair => pair.Key.Name, StringComparer.Ordinal)
        .Select(pair => $"{pair.Key.Name}:{symbols.Sort(pair.Value)}"));
      var name = symbols.Lift(origin, typeKey, captureSorts, map, lifted => {
        var inner = new Dictionary<Variable, string>();
        // The old state inside the body: each global captured at its old value. A global read inside old in the
        // body is always one of them.
        var innerOld = new Dictionary<Variable, string>();
        var bindings = new List<string>();
        var capturedNames = new List<string>();
        for (var i = 0; i < captures.Count; i++) {
          var bound = symbols.NewBound();
          (captures[i].Old ? innerOld : inner)[captures[i].Variable] = bound;
          capturedNames.Add(bound);
          bindings.Add($"{bound}: {captureSorts[i]}");
        }
        var argumentNames = new List<string>();
        for (var i = 0; i < dummies.Count; i++) {
          var bound = symbols.NewBound();
          inner[dummies[i]] = bound;
          argumentNames.Add(bound);
          bindings.Add($"{bound}: {argumentSorts[i]}");
        }
        var body = new ExprLowering(symbols, inner, types, Root, old: innerOld).Lower(lambdaBody);
        if (body == null) { return null; }
        // The function's parameters are exactly the captures.
        var parameters = capturedNames;
        var formals = parameters.Select((_, i) => $"{B3Names.Generated("p", i)}: {captureSorts[i]}");
        var read = $"{map.Select}({lifted}({string.Join(", ", parameters)}), {string.Join(", ", argumentNames)})";
        var value = read;
        if (Components(origin.Type) is { } components && components.Contains(Symbols.CarrierSort)) {
          // A component is a type variable at a native type: the axiom reads the map's carrier view, as the encoding
          // reads the lifted map, and its value is the body's, cast where the body has a native type.
          var view = symbols.CarrierView(map);
          var indexes = argumentNames.Select((argument, i) => symbols.Cast(argument, components[i], view.Indexes[i])).ToList();
          if (indexes.Any(index => index == null)) {
            Fail($"a component of the map type {origin.Type}");
            return null;
          }
          read = $"{view.Select}({lifted}({string.Join(", ", parameters)}), {string.Join(", ", indexes)})";
          if (symbols.Cast(read, view.Result, components[^1]) is not { } cast) {
            Fail($"the result of the map type {origin.Type}");
            return null;
          }
          value = cast;
        }
        // Boogie gives the axiom the lambda's attributes. Its default lifting, over maximal holes, makes the literal of
        // a weight a parameter, like any other literal, so only lifting over free variables keeps the weight.
        var weight = symbols.LambdaTemplates == null ? Weight(origin.Attributes) : "";
        return [
          $"function {lifted}({string.Join(", ", formals)}): {map.Sort}",
          $"axiom (forall {string.Join(", ", bindings)}{weight} pattern {read} ({value} == {body}))"
        ];
      });
      return name == null ? null : $"{name}({string.Join(", ", arguments)})";
    }

    private string? LowerLet(LetExpr let) {
      if (B3Attributes.Rejection(let.Attributes) is { } rejected) { return Fail($"a let with {rejected}"); }
      var target = sink ?? new LetSink();
      var inner = new Dictionary<Variable, string>(environment);
      for (var i = 0; i < let.Dummies.Count; i++) {
        var type = SortOf(let.Dummies[i].TypedIdent.Type, out var why);
        if (type == null) { return Fail($"the bound variable {let.Dummies[i].Name}: {why}"); }
        var rhs = LowerRhs(target, let.Rhss[i], out var binder);
        if (rhs == null) { return null; }
        inner[let.Dummies[i]] = Bind(target, binder, type, rhs);
      }
      var body = new ExprLowering(symbols, inner, types, Root, old: old, sink: sink).Lower(let.Body);
      return body == null ? null : Close(target, body);
    }

    /// <summary>Lowers <paramref name="expr"/> as a right-hand side whose lets float into <paramref name="target"/>.</summary>
    private string? LowerRhs(LetSink target, Expr expr, out bool binder, bool substituted = true) {
      var enclosing = target.Binder;
      target.Binder = false;
      var lowering = ReferenceEquals(target, sink) ? this : new ExprLowering(symbols, environment, types, Root, typeBinder, old, target);
      var value = lowering.Lower(expr);
      binder = target.Binder;
      target.Binder = enclosing || binder;
      return substituted && binder && value?.Length > LetSink.MaxSubstitutedChars
        ? Fail("a let right-hand side with a quantifier, too large to substitute for its variable")
        : value;
    }

    /// <summary>The term for a bound value: a fresh name bound in <paramref name="target"/>, or the value itself.</summary>
    private string Bind(LetSink target, bool binder, string sort, string value) {
      if (binder) { return $"({value})"; }
      var name = symbols.NewBound();
      target.Bindings.Add((name, sort, value));
      return name;
    }

    /// <summary>
    /// Wraps <paramref name="body"/> in the bindings of <paramref name="target"/>, unless they belong to an enclosing
    /// right-hand side, which wraps them itself.
    /// </summary>
    private string Close(LetSink target, string body) => ReferenceEquals(target, sink) ? body
      : target.Bindings.AsEnumerable().Reverse()
        // The right-hand side is parenthesized: B3 would read an identifier followed by the parenthesized
        // body as a function application.
        .Aggregate(body, (acc, b) => $"(val {b.Name}: {b.Sort} := ({b.Rhs}) {acc})");
  }

  /// <summary>
  /// One traversal of the implementation. With a negative target it only collects the obligations; with
  /// target k it emits the body of the program that checks obligation k. Both use the same order.
  /// </summary>
  private sealed class Emitter(B3Lowering owner, int target, bool includeReturnPaths = true,
    IReadOnlySet<Function>? erased = null) {
    public readonly Symbols Symbols = new(erased ?? owner.identities, owner.lambdaTemplates);
    public readonly List<B3Obligation> Collected = [];
    public readonly List<B3Availability> Masks = [];

    /// <summary>For each site, whether it is alone in its split, with only the paths to it, under split-on-every-assert.</summary>
    public readonly List<bool> Isolated = [];

    /// <summary>The state at each return, where a path goes on to the exit block.</summary>
    public readonly List<B3Availability> PathEnds = [];

    /// <summary>
    /// The state at the end of each path that a literal false ends: a block that holds one, a cut back edge, and an arm
    /// whose guard assumption is one. The pinned Boogie makes each a return before it makes the exit block, and, unless
    /// it removes empty blocks, the path goes on to the exit block.
    /// </summary>
    public readonly List<B3Availability> CutEnds = [];

    /// <summary>Whether every state recorded is the pinned analysis's own: no join met differing states, and no site or path end is missing or extra.</summary>
    public bool MasksExact { get; private set; } = true;

    /// <summary>Set while the first block of an arm that the infeasible-edge pass cuts is due.</summary>
    private bool cutArmEntry;
    public string? TargetUnsupported { get; private set; }
    public bool TargetEmitted { get; private set; }
    public readonly List<string> Body = [];
    /// <summary>The line of <see cref="Body"/> that opens each arm whose guard is a constant that excludes it.</summary>
    public readonly HashSet<int> InfeasibleArms = [];
    private readonly Dictionary<Variable, string> variables = new();
    private readonly Dictionary<Variable, string> procedureEnvironment = new();

    /// <summary>Each modeled global variable, and its name in the current state.</summary>
    private readonly Dictionary<Variable, string> globals = new();

    /// <summary>Each modeled global variable, and the name of its value on entry, which <c>old</c> reads.</summary>
    private readonly Dictionary<Variable, string> entryOld = new();
    private int site;
    private int temporaries;
    private int indent = 1;
    private ImmutableStack<B3Availability> revealScopes = ImmutableStack.Create(B3Availability.AllRevealed);
    private ImmutableHashSet<Declaration> visibilityRoots = [];
    public IReadOnlySet<Declaration> TargetRoots { get; private set; } = ImmutableHashSet<Declaration>.Empty;
    private bool TracksVisibility => target < 0 && (owner.usesVisibilityCommands || owner.checksVisibilityScopes);

    /// <summary>The enclosing loops, innermost on top: each one's B3 label, and whether a break out of it was emitted.</summary>
    private readonly Stack<LoopFrame> loops = new();
    private int loopLabels;

    /// <summary>The regions open around the current statement, by the Boogie label of the block each one ends before.</summary>
    private readonly Dictionary<string, Region> open = new();
    private int jumpLabels;

    private sealed class Region(string label) {
      public string Label { get; } = label;
      public bool Exited { get; set; }

      /// <summary>The visibility state of each jump that leaves the region.</summary>
      public List<(ImmutableStack<B3Availability> Scopes, ImmutableHashSet<Declaration> Roots)> Exits { get; } = [];
    }

    private sealed class LoopFrame(string label, bool ends) {
      public string Label { get; } = label;
      public bool Exited { get; set; }
      /// <summary>Whether control that leaves the loop falls off the end of the implementation.</summary>
      public bool Ends { get; } = ends;

      /// <summary>The visibility state of each break out of the loop.</summary>
      public List<(ImmutableStack<B3Availability> Scopes, ImmutableHashSet<Declaration> Roots)> Exits { get; } = [];
    }

    /// <summary>
    /// Where each path that falls off the end of the implementation leaves, in order: the token Boogie's structured
    /// translation gives the return it synthesizes there (BigBlocksResolutionContext.GotoSuccessor). That is the
    /// closing token of the statement list whose last simple block falls off, the loop whose exit does, the if
    /// without an else whose skipped branch does, or the break that leaves a last loop.
    /// </summary>
    private readonly List<IToken> fallOffs = [];

    private Implementation Implementation => owner.implementation;

    public bool TracksReturnPaths => includeReturnPaths && target >= 0 && owner.implicitReturnPaths.Count != 0 &&
                                     ReferenceEquals(owner.Obligations[target].Site, owner.fallOffReturn);

    private void Line(string text) => Body.Add(new string(' ', 2 * indent) + text);

    /// <summary>Opens an arm of a conditional, entered where <paramref name="guard"/> is <paramref name="taken"/>.</summary>
    private void Arm(string text, Expr? guard, bool taken) {
      if (Constant(guard) == !taken) { InfeasibleArms.Add(Body.Count); }
      Line(text);
    }

    /// <summary>The value of a condition that its connectives and literals decide, or null.</summary>
    private bool? Constant(Expr? condition) {
      switch (Bare(condition)) {
        case LiteralExpr { IsTrue: true }:
          return true;
        case LiteralExpr { IsFalse: true }:
          return false;
        case NAryExpr { Fun: FunctionCall { Func: { } function } } call when owner.identities.Contains(function):
          return Constant(call.Args[0]);
        case NAryExpr { Fun: UnaryOperator { Op: UnaryOperator.Opcode.Not } } negation:
          return !Constant(negation.Args[0]);
        case NAryExpr { Fun: BinaryOperator { Op: BinaryOperator.Opcode.And } } and:
          return Constant(and.Args[0]) & Constant(and.Args[1]);
        case NAryExpr { Fun: BinaryOperator { Op: BinaryOperator.Opcode.Or } } or:
          return Constant(or.Args[0]) | Constant(or.Args[1]);
        case NAryExpr { Fun: BinaryOperator { Op: BinaryOperator.Opcode.Imp } } implication:
          return !Constant(implication.Args[0]) | Constant(implication.Args[1]);
        default:
          return null;
      }
    }

    // These are the sources given to Boogie's GotoSuccessor. The marker records which original
    // ReturnCmd this path reaches. It leaves both the shared check and its solver context intact.
    private void MarkReturnPath(IToken source) {
      if (TracksReturnPaths && owner.implicitReturnPaths.TryGetValue(source, out var index)) {
        Line($"{Protocol.ReturnPathLabelPrefix}{index}: {{}}");
      }
    }

    private string? Lower(Expr expr, Dictionary<Variable, string>? environment = null) =>
      Lower(expr, environment, out _);

    /// <summary>
    /// Lowers an expression in the implementation's current state. <c>old</c> reads the state on entry, unless
    /// <paramref name="old"/> gives another one (a callee's postconditions read the state before the call).
    /// </summary>
    private string? Lower(Expr expr, Dictionary<Variable, string>? environment, out string? why,
      IReadOnlyDictionary<Variable, string>? old = null) {
      var lowering = new ExprLowering(Symbols, environment ?? variables, old: old ?? entryOld);
      var lowered = lowering.Lower(expr);
      if (owner.usesVisibilityCommands && target >= 0 && !TargetEmitted && lowered != null) {
        visibilityRoots = visibilityRoots.Union(SymbolCollector.Collect(expr));
      }
      why = lowering.Failure;
      return lowered;
    }

    /// <summary>A command, a call or an assignment whose attributes are rejected makes the implementation unsupported.</summary>
    private static void Admit(Absy command, QKeyValue? attributes) {
      if (B3Attributes.Rejection(attributes) is { } rejected) {
        throw new UnsupportedException($"the {command.GetType().Name} at line {command.tok.line} carries {rejected}");
      }
    }

    public void Procedure() {
      var implementation = Implementation;
      var procedure = implementation.Proc;
      // Each modeled global variable is a variable of the program, arbitrary on entry, as in Boogie, where an
      // implementation may start in any state. A global that is not modeled is left out, so nothing that reads it
      // can be lowered.
      foreach (var global in owner.globals) {
        if (Symbols.Sort(global.TypedIdent.Type) is { } type && B3Attributes.Rejection(global.Attributes) == null) {
          var name = B3Names.Global(global.Name);
          globals[global] = name;
          variables[global] = name;
          procedureEnvironment[global] = name;
          Line($"var {name}: {type}");
        }
      }
      foreach (var variable in implementation.InParams.Concat(implementation.OutParams).Concat(implementation.LocVars)) {
        // A variable whose attributes are rejected (such as an assumption variable) is not modeled.
        if (Symbols.Sort(variable.TypedIdent.Type) is { } type && B3Attributes.Rejection(variable.Attributes) == null) {
          var name = B3Names.Variable(variable.Name);
          if (variables.ContainsValue(name)) {
            throw new UnsupportedException($"the implementation has two variables named {variable.Name}");
          }
          variables[variable] = name;
          Line($"var {name}: {type}");
        }
      }
      // The state on entry, which old reads in the body and in the postconditions. Nothing has changed a global
      // variable yet, so its value here is its value on entry.
      foreach (var (global, name) in globals) {
        var entry = B3Names.EntryOld(global.Name);
        Line($"val {entry}: {Symbols.Sort(global.TypedIdent.Type)} := {name}");
        entryOld[global] = entry;
      }
      for (var i = 0; i < procedure.InParams.Count; i++) {
        if (variables.TryGetValue(implementation.InParams[i], out var name)) { procedureEnvironment[procedure.InParams[i]] = name; }
      }
      for (var i = 0; i < procedure.OutParams.Count; i++) {
        if (variables.TryGetValue(implementation.OutParams[i], out var name)) { procedureEnvironment[procedure.OutParams[i]] = name; }
      }
      // As Boogie assumes them on entry: the where clauses of the global variables, of the parameters and of the
      // locals, then every requires, free or not. A local Boogie removes as unused (see DeadLocals) is still a
      // variable here, arbitrary as the removed one's raw name is natively, but its where clause is not assumed.
      foreach (var (variable, _) in variables.ToList()) {
        if (!owner.deadLocals.Contains(variable)) { AssumeWhere(variable); }
      }
      foreach (var formal in procedure.InParams.Concat(procedure.OutParams)) {
        if (formal.TypedIdent.WhereExpr is { } where) { Assume(where, procedureEnvironment, formal.Attributes); }
      }
      foreach (var requires in procedure.Requires) { Assume(requires.Condition, procedureEnvironment, requires.Attributes); }
      if (Statements(implementation.StructuredStmts, true)) {
        // Native Boogie reports a postcondition at the return of the failing path. Paths that fall off at different
        // tokens share this one site. The worker reports which path failed (MarkReturnPath); without that, the
        // site is at the first of them (backend.md, "Verdicts and reports").
        owner.fallOffReturn ??= new ReturnCmd(fallOffs.FirstOrDefault() ?? owner.fallOffToken);
        Return(owner.fallOffReturn);
      }
    }

    private void AssumeWhere(Variable variable) {
      if (variable.TypedIdent.WhereExpr is { } where) { Assume(where, variables, variable.Attributes); }
    }

    /// <summary>
    /// Assumes what can be lowered of a condition: its conjuncts, each whole or not at all. Each conjunct left
    /// out is recorded, and so is the whole condition when what carries it has rejected attributes.
    /// </summary>
    private void Assume(Expr condition, Dictionary<Variable, string> environment, QKeyValue? attributes,
      IReadOnlyDictionary<Variable, string>? old = null) {
      if (B3Attributes.Rejection(attributes) is { } rejected) {
        Symbols.Lose("an assumption", condition.tok, $"it carries {rejected}");
        return;
      }
      foreach (var conjunct in Conjuncts(condition)) {
        if (Lower(conjunct, environment, out var why, old) is { } lowered) {
          Line($"assume {lowered}");
        } else {
          Symbols.Lose("an assumption", conjunct.tok, why ?? "an expression outside the fragment");
        }
      }
    }

    private static IEnumerable<Expr> Conjuncts(Expr expr) {
      var pending = new Stack<Expr>([expr]);
      while (pending.TryPop(out var next)) {
        if (next is NAryExpr { Fun: BinaryOperator { Op: BinaryOperator.Opcode.And } } and) {
          pending.Push(and.Args[1]);
          pending.Push(and.Args[0]);
        } else {
          yield return next;
        }
      }
    }

    /// <summary>A checked site: checked if it is the target, otherwise assumed if it can be lowered.</summary>
    private void Site(B3ObligationKind kind, Absy command, Absy? clause, Expr condition,
      Dictionary<Variable, string> environment, bool assumeAfter, QKeyValue? attributes, bool isolated = true) {
      var index = site++;
      if (target < 0) {
        Collected.Add(new B3Obligation(index, kind, command, clause));
        Masks.Add(revealScopes.Peek());
        Isolated.Add(isolated);
      }
      var why = B3Attributes.Rejection(attributes) is { } rejected ? $"it carries {rejected}" : null;
      var lowered = why == null ? Lower(condition, environment, out why) : null;
      if (index == target) {
        TargetRoots = visibilityRoots;
        TargetEmitted = true;
        if (lowered == null) {
          TargetUnsupported = $"its condition is outside the supported fragment: {why}";
        } else {
          Line($"check {lowered}");
        }
      } else if (assumeAfter && lowered != null) {
        Line($"assume {lowered}");
      }
    }

    /// <summary>
    /// Emits a statement list; returns whether control can fall off its end. A <c>goto</c> jumps forward to a block of
    /// this list or of an enclosing one, as Boogie's blocks jump (B3LoopCuts has checked that no jump makes a back
    /// edge of its own). Each block that a <c>goto</c> names, other than the first, closes a B3 labeled block that
    /// opens at the start of the list, so the jump is an <c>exit</c> of it, and control continues with the named block.
    /// A block that control can reach neither by falling through nor by a jump that was emitted is not emitted:
    /// Boogie removes it as unreachable.
    /// </summary>
    private bool Statements(StmtList list, bool ends = false) {
      var blocks = list.BigBlocks;
      var regions = new List<(int Index, Region Region)>();
      for (var i = 1; i < blocks.Count; i++) {
        if (blocks[i].LabelName is { } label && owner.jumpTargets.Contains(label)) {
          regions.Add((i, new Region(B3Names.Generated("label", jumpLabels++))));
        }
      }
      for (var k = regions.Count - 1; k >= 0; k--) {
        Line($"{regions[k].Region.Label}: {{");
        indent++;
        open[blocks[regions[k].Index].LabelName] = regions[k].Region;
      }
      var falls = true;
      var next = 0;
      for (var i = 0; i < blocks.Count; i++) {
        if (next < regions.Count && regions[next].Index == i) {
          indent--;
          Line("}");
          open.Remove(blocks[i].LabelName);
          // The block is entered by falling through and by each jump to it, each with its own visibility.
          var arriving = regions[next].Region.Exits.ToList();
          if (falls) { arriving.Add(Visibility); }
          if (arriving.Count != 0) { JoinVisibility(arriving); }
          falls = falls || regions[next].Region.Exited;
          next++;
        }
        if (falls) { falls = Block(blocks[i], ends && i == blocks.Count - 1, list.EndCurly); }
      }
      return falls;
    }

    /// <summary>
    /// Emits one block of a statement list; returns whether control can fall through to the next. With
    /// <paramref name="ends"/>, falling through falls off the end of the implementation, at the list's
    /// <paramref name="endCurly"/> when the block is simple.
    /// </summary>
    private bool Block(BigBlock block, bool ends, IToken endCurly) {
      var armEntry = cutArmEntry;
      cutArmEntry = false;
      foreach (var command in block.simpleCmds) { Command(command); }
      // Boogie's structured translation can put the assumption that a cut arm starts with into this block.
      if (armEntry) { PathEnd(cut: true); }
      // As Boogie prunes (PruneUnreachableBlocks): a block holding a literal assume false or assert false reaches
      // no successor, so nothing after it is checked natively. B3 would explore each path on past it, so the path
      // ends here. Natively the block then returns, so its state reaches the exit block.
      if (B3LoopCuts.HoldsLiteralFalse(block)) {
        PathEnd(cut: true);
        Line("return");
        return false;
      }
      switch (block.ec) {
        case null:
          break;
        case IfCmd ifCmd:
          return If(ifCmd, ends);
        case WhileCmd loop:
          return While(loop, ends);
        case BreakCmd { Label: null } breakCmd when loops.TryPeek(out var innermost):
          // As Boogie: an unlabeled break leaves the innermost enclosing loop.
          innermost.Exited = true;
          if (innermost.Ends) { fallOffs.Add(breakCmd.tok); }
          innermost.Exits.Add(Visibility);
          MarkReturnPath(breakCmd.tok);
          Line($"exit {innermost.Label}");
          return false;
        case BreakCmd { Label: not null }:
          throw new UnsupportedException("the implementation contains a labeled break");
        default:
          throw new UnsupportedException($"the implementation contains a {block.ec.GetType().Name}");
      }
      switch (block.tc) {
        case null:
          if (ends) {
            fallOffs.Add(endCurly);
            MarkReturnPath(endCurly);
          }
          return true;
        case ReturnCmd returnCmd:
          Return(returnCmd);
          Line("return");
          return false;
        case GotoCmd jump:
          Goto(jump);
          return false;
        default:
          throw new UnsupportedException($"the implementation contains a {block.tc.GetType().Name}");
      }
    }

    /// <summary>
    /// A goto: an exit of the region its label closes, or with several labels a choice among them. A label that
    /// closes no open region is earlier in an enclosing list, or inside a nested statement, and is not lowered.
    /// </summary>
    private void Goto(GotoCmd jump) {
      var exits = new List<string>();
      foreach (var label in jump.LabelNames) {
        if (!open.TryGetValue(label, out var region)) {
          throw new UnsupportedException(
            $"the goto at line {jump.tok.line} jumps to {label}, which is not later in an enclosing statement list");
        }
        region.Exited = true;
        region.Exits.Add(Visibility);
        exits.Add($"exit {region.Label}");
      }
      if (exits.Count == 1) {
        Line(exits[0]);
        return;
      }
      Line("choose {");
      for (var i = 0; i < exits.Count; i++) {
        indent++;
        Line(exits[i]);
        indent--;
        Line(i + 1 < exits.Count ? "} or {" : "}");
      }
    }

    /// <summary>
    /// The scopes where paths join: what every incoming path reveals (<see cref="B3Availability.MeetScopes"/>). Only
    /// the traversal that collects the masks tracks them.
    /// </summary>
    private ImmutableStack<B3Availability> Join(ImmutableStack<B3Availability> first,
      ImmutableStack<B3Availability> second) {
      if (!TracksVisibility) { return first; }
      // The meet of differing states is below the pinned merge, so the state recorded after it is only a bound.
      if (!B3Availability.SameScopes(first, second)) { MasksExact = false; }
      return B3Availability.MeetScopes(first, second) ??
             throw new UnsupportedException("the implementation joins paths with different hide/reveal scope depths");
    }

    /// <summary>The visibility state of a path at a jump or a loop exit: its scopes and its roots.</summary>
    private (ImmutableStack<B3Availability> Scopes, ImmutableHashSet<Declaration> Roots) Visibility =>
      (revealScopes, visibilityRoots);

    /// <summary>Records the current state as the end of a path: at a return, or where a literal false ends it.</summary>
    private void PathEnd(bool cut = false) {
      if (target < 0) { (cut ? CutEnds : PathEnds).Add(revealScopes.Peek()); }
    }

    /// <summary>
    /// An arm that starts with an assumption that the infeasible-edge pass makes a return, before or after the arm's
    /// first block. B3 still emits the arm, so its checks are recorded, though Boogie has none of them.
    /// </summary>
    private void CutArm() {
      if (!TracksVisibility) { return; }
      PathEnd(cut: true);
      MasksExact = false;
      cutArmEntry = true;
    }

    /// <summary>Continues after a join of the paths in <paramref name="incoming"/>, of which there is at least one.</summary>
    private void JoinVisibility(IReadOnlyList<(ImmutableStack<B3Availability> Scopes, ImmutableHashSet<Declaration> Roots)> incoming) {
      revealScopes = incoming.Skip(1).Aggregate(incoming[0].Scopes, (scopes, path) => Join(scopes, path.Scopes));
      visibilityRoots = incoming.Skip(1).Aggregate(incoming[0].Roots, (roots, path) => roots.Union(path.Roots));
    }

    private bool If(IfCmd ifCmd, bool ends) {
      // Dafny's well-formedness checks leave many ifs whose branches hold nothing but comments. Such an if changes
      // nothing (assume guard, or assume its negation), and B3 would explore the rest of the program once per
      // branch, so it is left out.
      if (!TracksVisibility && ifCmd.ElseIf == null && IsEmpty(ifCmd.Thn) &&
          (ifCmd.ElseBlock == null || IsEmpty(ifCmd.ElseBlock))) {
        if (ends) {
          fallOffs.Add(ifCmd.Thn.EndCurly);
          fallOffs.Add(ifCmd.ElseBlock?.EndCurly ?? ifCmd.tok);
          // An elided conditional has no solver goal per arm. Both arms leave the same state.
          MarkReturnPath(ifCmd.Guard is LiteralExpr { IsFalse: true }
            ? ifCmd.ElseBlock?.EndCurly ?? ifCmd.tok : ifCmd.Thn.EndCurly);
        }
        return true;
      }
      var guard = ifCmd.Guard == null ? null : Lower(ifCmd.Guard);
      // An unknown or unlowerable guard is a nondeterministic choice: both branches stay possible.
      Arm(guard == null ? "choose {" : $"if {guard} {{", ifCmd.Guard, true);
      indent++;
      var incomingScopes = revealScopes;
      var incomingRoots = visibilityRoots;
      var thenStart = fallOffs.Count;
      // Each arm starts with an assumption of the guard or its negation (Expr.Not, as Boogie builds it); a literal
      // false one ends the arm's path natively.
      var cutsArms = owner.pruneInfeasibleEdges && ifCmd.Guard != null;
      if (cutsArms && ifCmd.Guard is LiteralExpr { IsFalse: true }) { CutArm(); }
      var thenFalls = Statements(ifCmd.Thn, ends);
      cutArmEntry = false;
      var thenEnd = fallOffs.Count;
      var thenScopes = revealScopes;
      var thenRoots = visibilityRoots;
      revealScopes = incomingScopes;
      visibilityRoots = incomingRoots;
      indent--;
      Arm(guard == null ? "} or {" : "} else {", ifCmd.Guard, false);
      indent++;
      if (cutsArms && Expr.Not(ifCmd.Guard) is LiteralExpr { IsFalse: true }) { CutArm(); }
      if (ends && ifCmd.ElseIf == null && ifCmd.ElseBlock == null) {
        fallOffs.Add(ifCmd.tok);
        MarkReturnPath(ifCmd.tok);
      }
      var elseFalls = ifCmd.ElseIf != null ? If(ifCmd.ElseIf, ends)
        : ifCmd.ElseBlock == null || Statements(ifCmd.ElseBlock, ends);
      cutArmEntry = false;
      if ((owner.usesVisibilityCommands || TracksVisibility) && owner.pruneInfeasibleEdges && ifCmd.Guard is { } sourceGuard) {
        // Boogie's structured translation prefixes each arm with an assume. Its infeasible-edge pass
        // cuts the outgoing edges of a block with a literal false predicate.
        thenFalls = thenFalls && sourceGuard is not LiteralExpr { IsFalse: true };
        elseFalls = elseFalls && Expr.Not(sourceGuard) is not LiteralExpr { IsFalse: true };
        // Nor does a path through a cut arm fall off the end.
        if (Expr.Not(sourceGuard) is LiteralExpr { IsFalse: true }) { fallOffs.RemoveRange(thenEnd, fallOffs.Count - thenEnd); }
        if (sourceGuard is LiteralExpr { IsFalse: true }) { fallOffs.RemoveRange(thenStart, thenEnd - thenStart); }
      }
      if (thenFalls) { revealScopes = elseFalls ? Join(thenScopes, revealScopes) : thenScopes; }
      if (thenFalls) { visibilityRoots = elseFalls ? thenRoots.Union(visibilityRoots) : thenRoots; }
      indent--;
      Line("}");
      return thenFalls || elseFalls;
    }

    /// <summary>
    /// A while loop, as the pinned Boogie verifies it (<see cref="B3LoopCuts"/>). Its head holds the invariants. When a
    /// back edge to the head survives Boogie's pruning, Boogie cuts it: each checked invariant is checked on entry (and
    /// then assumed, as any checked assertion); the head havocs the variables assigned in the natural loop and assumes
    /// their where clauses; it assumes every invariant, checked or free, in order; an iteration that falls off the end
    /// of the body checks each checked invariant again and ends, as under Boogie's <c>assume false</c>. A free invariant is never
    /// checked. Without a surviving back edge, the head is ordinary straight-line code: a checked invariant is an
    /// assertion, a free one an assumption, and nothing is havocked. From the head, control either enters the body
    /// under <c>assume guard</c> or leaves under <c>assume !guard</c>; a guard that cannot be lowered leaves both
    /// choices open. A break leaves through the loop's label. Returns whether control can continue after the loop.
    /// </summary>
    private bool While(WhileCmd loop, bool ends) {
      if (owner.nonstandardLoops is { } why) {
        throw new UnsupportedException($"the implementation contains a loop, and {why}");
      }
      if (loop.Yields.Count != 0) {
        throw new UnsupportedException($"the loop at line {loop.tok.line} yields");
      }
      var cut = owner.loopCuts![loop];
      var frame = new LoopFrame(B3Names.Generated("loop", loopLabels++), ends);
      Line($"{frame.Label}: {{");
      indent++;
      foreach (var invariant in loop.Invariants) {
        if (!cut.HasBackEdge) {
          Command(invariant);
        } else if (invariant is AssertCmd assert) {
          Site(B3ObligationKind.InvariantEntry, assert, null, assert.Expr, variables, true, assert.Attributes);
        }
      }
      if (cut.HasBackEdge) {
        var havocked = cut.Targets.Where(variables.ContainsKey).ToList();
        foreach (var target in havocked) { Line($"reinit {variables[target]}"); }
        foreach (var target in havocked) { AssumeWhere(target); }
        // Boogie replaces each checked invariant at the head by a plain assume of its condition, without its
        // attributes; a free invariant stays as it is.
        foreach (var invariant in loop.Invariants) {
          Assume(invariant.Expr, variables, invariant is AssertCmd ? null : invariant.Attributes);
        }
      }
      var loopGuard = loop.Guard == null ? null : Lower(loop.Guard);
      // Boogie's graph after the cut, on which its reveal-state analysis runs: the head is entered only from before the
      // loop, so the body starts, and the exit under the negated guard leaves, with the state on entry.
      var head = Visibility;
      Arm(loopGuard == null ? "choose {" : $"if {loopGuard} {{", loop.Guard, true);
      indent++;
      // As at an if, the body starts with an assumption of the guard and the exit with one of its negation.
      if (owner.pruneInfeasibleEdges && loop.Guard is LiteralExpr { IsFalse: true }) { CutArm(); }
      loops.Push(frame);
      var bodyFalls = Statements(loop.Body);
      loops.Pop();
      cutArmEntry = false;
      if (bodyFalls) {
        if (cut.HasBackEdge) {
          foreach (var assert in loop.Invariants.OfType<AssertCmd>()) {
            Site(B3ObligationKind.InvariantMaintained, assert, null, assert.Expr, variables, true, assert.Attributes);
          }
        } else if (TracksVisibility) {
          // Boogie has pruned the end of the body, which B3 still records.
          MasksExact = false;
        }
        // Natively the cut back edge assumes false and becomes a return.
        PathEnd(cut: true);
        // The back edge is cut; without one, Boogie prunes this path. Either way the path ends here, as under Boogie's
        // assume false. B3 explores each branch with the whole rest of the program as its continuation, so ending the
        // path with return, rather than assume false, keeps every path through the body out of what follows the loop.
        Line("return");
      }
      indent--;
      Arm(loopGuard == null ? "} or {" : "} else {", loop.Guard, false);
      indent++;
      if (ends) { MarkReturnPath(loop.tok); }
      indent--;
      Line("}");
      indent--;
      Line("}");
      if (owner.pruneInfeasibleEdges && loop.Guard != null && Expr.Not(loop.Guard) is LiteralExpr { IsFalse: true }) {
        // Natively the exit under the negated guard becomes a return, with the state on entry.
        if (target < 0) { CutEnds.Add(head.Scopes.Peek()); }
      } else if (TracksVisibility && loop.Guard is LiteralExpr { IsTrue: true }) {
        // A literal true that is not Boogie's own constant: Boogie keeps the exit, which B3 leaves out.
        MasksExact = false;
      }
      // A loop whose guard is the literal true is left only by a break.
      var exits = frame.Exits.ToList();
      var guardExits = loop.Guard is not LiteralExpr { IsTrue: true };
      if (guardExits) { exits.Add(head); }
      if (ends && guardExits) { fallOffs.Add(loop.tok); }
      if (exits.Count != 0) { JoinVisibility(exits); }
      return exits.Count != 0;
    }

    /// <summary>Whether a statement list does nothing: comments and solver-scope hints at most, and no jump.</summary>
    private static bool IsEmpty(StmtList list) =>
      list.BigBlocks.All(block => block.ec == null && block.tc == null &&
                                  block.simpleCmds.All(command => command is CommentCmd or ChangeScope));

    /// <summary>As Boogie's return: in order, each checked ensures is checked, each always-assumed free one assumed.</summary>
    private void Return(ReturnCmd returnCmd) {
      PathEnd();
      // Under split-on-every-assert the pinned Boogie isolates the jump from a source return, or one marked
      // {:isolate}, to the exit block (IsolateAttributeOnJumpsHandler). The implicit return at the end of the body is
      // not from the source, and its ensures share a split with every other path that is not isolated.
      var isolated = returnCmd != owner.fallOffReturn &&
                     (returnCmd.tok.IsSourceToken || QKeyValue.FindAttribute(returnCmd.Attributes, a => a.Key == "isolate") != null);
      foreach (var ensures in Implementation.Proc.Ensures) {
        if (!ensures.Free) {
          Site(B3ObligationKind.Postcondition, returnCmd, ensures, ensures.Condition, procedureEnvironment, true,
            ensures.Attributes, isolated);
        } else if (ensures.CanAlwaysAssume()) {
          Assume(ensures.Condition, procedureEnvironment, ensures.Attributes);
        }
      }
    }

    private void Command(Cmd command) {
      switch (command) {
        case CommentCmd:
          break;
        case ChangeScope scope when TracksVisibility:
          if (scope.Mode == ChangeScope.Modes.Push) {
            revealScopes = revealScopes.Push(revealScopes.Peek());
          } else {
            if (revealScopes.Pop().IsEmpty) {
              throw new UnsupportedException("the implementation pops the root hide/reveal scope");
            }
            revealScopes = revealScopes.Pop();
          }
          break;
        case HideRevealCmd visibility when TracksVisibility:
          revealScopes = revealScopes.Pop().Push(revealScopes.Peek().Apply(visibility));
          break;
        case ChangeScope or HideRevealCmd:
          // Scope and visibility affect axiom availability at checks, so they emit no B3 statement.
          break;
        case AssertCmd assert:
          Site(B3ObligationKind.Assertion, assert, null, assert.Expr, variables, true, assert.Attributes);
          break;
        case AssumeCmd assume:
          Assume(assume.Expr, variables, assume.Attributes);
          break;
        case AssignCmd assign:
          Admit(assign, assign.Attributes);
          Assign(assign);
          break;
        case HavocCmd havoc:
          foreach (var variable in havoc.Vars.Select(v => v.Decl).Where(variables.ContainsKey)) {
            Line($"reinit {variables[variable]}");
          }
          foreach (var variable in havoc.Vars.Select(v => v.Decl).Where(variables.ContainsKey)) { AssumeWhere(variable); }
          break;
        case CallCmd call:
          Call(call);
          break;
        default:
          throw new UnsupportedException($"the implementation contains a {command.GetType().Name}");
      }
    }

    private void Assign(AssignCmd assign) {
      // A map or field location is assigned as Boogie's passification assigns it: its variable gets the whole
      // updated value (m[i] := v is m := m[i := v]). AsSimpleAssignCmd is Boogie's own rewriting.
      assign = assign.AsSimpleAssignCmd;
      // Every right-hand side is evaluated before any target is assigned.
      var pending = new List<(string Target, string? Value)>();
      for (var i = 0; i < assign.Lhss.Count; i++) {
        if (assign.Lhss[i] is not SimpleAssignLhs { AssignedVariable.Decl: { } variable } ||
            !variables.TryGetValue(variable, out var target)) {
          continue; // a target that is not modeled
        }
        var value = Lower(assign.Rhss[i]);
        if (value != null && assign.Lhss.Count > 1) {
          var temporary = B3Names.Generated("t", temporaries++);
          Line($"val {temporary}: {Symbols.Sort(variable.TypedIdent.Type)} := {value}");
          value = temporary;
        }
        pending.Add((target, value));
      }
      foreach (var (target, value) in pending) {
        // A value the fragment cannot express leaves the target arbitrary.
        Line(value == null ? $"reinit {target}" : $"{target} := {value}");
      }
    }

    /// <summary>
    /// A call, by the callee's specification, as Boogie's own desugaring of a call
    /// (<c>CallCmd.ComputeDesugaring</c> in the pinned Boogie):
    /// the arguments are evaluated into temporaries; each checked requires is checked and each free
    /// <c>{:always_assume}</c> one assumed (a <c>free call</c> checks none); the values of the callee's modified
    /// globals are kept for its <c>old</c>; those globals and the outputs, which are fresh temporaries, are
    /// havocked together, and then every where clause of what was havocked is assumed: the callee's output
    /// formals' and the globals' own, never the caller's targets'; every ensures, free or not, is assumed, with
    /// <c>old</c> reading the state before the call; and only then are the targets assigned, in order. A wildcard
    /// argument (<c>call P(*)</c>) is an arbitrary temporary; with one, the checked requires are checked together, as
    /// one existential over the wildcards (<see cref="WildcardPrecondition"/>), and then every requires that is not
    /// free is assumed over the temporaries.
    /// </summary>
    private void Call(CallCmd call) {
      var callee = call.Proc;
      Admit(call, call.Attributes);
      foreach (var formal in callee.InParams.Concat(callee.OutParams)) { Admit(call, formal.Attributes); }
      if (callee.TypeParameters.Count != 0 || callee.Attributes?.FindBoolAttribute("inline") == true ||
          QKeyValue.FindExprAttribute(callee.Attributes, "inline") != null) {
        throw new UnsupportedException("the implementation calls a polymorphic or inlined procedure");
      }
      if (call.IsAsync) { throw new UnsupportedException("the implementation makes an asynchronous call"); }
      // The callee's clauses read the callee's formals and the global variables, in the current state.
      var environment = new Dictionary<Variable, string>(globals);
      // A wildcard argument (call P(*)) is a fresh temporary that Boogie havocs, with no where clause; in the checked
      // requires it is instead the existential's bound variable (below), so it is left out of that environment.
      var wildcards = new List<Variable>();
      var wildcardTemporaries = new Dictionary<Variable, string>();
      for (var i = 0; i < callee.InParams.Count; i++) {
        var type = Symbols.Sort(callee.InParams[i].TypedIdent.Type);
        if (call.Ins[i] == null) {
          wildcards.Add(callee.InParams[i]);
          if (type == null) { continue; }
          var arbitrary = B3Names.Generated("t", temporaries++);
          Line($"var {arbitrary}: {type}");
          wildcardTemporaries[callee.InParams[i]] = arbitrary;
          continue;
        }
        if (type == null || Lower(call.Ins[i]) is not { } argument) { continue; }
        var temporary = B3Names.Generated("t", temporaries++);
        Line($"val {temporary}: {type} := {argument}");
        environment[callee.InParams[i]] = temporary;
      }
      // As Boogie's call: in order, each checked requires is checked, each always-assumed free one assumed. A free
      // call checks none, and assumes only the always-assumed free ones. With a wildcard, the checked requires are
      // not checked one by one but together, below; an always-assumed free one is assumed here over the environment
      // without the wildcards, so one that reads a wildcard is dropped (Boogie substitutes the existential's bound
      // variable there, outside its binder).
      var checkedTogether = new List<Expr>();
      foreach (var requires in callee.Requires) {
        if (!requires.Free && !call.IsFree) {
          if (wildcards.Count != 0) {
            checkedTogether.Add(requires.Condition);
          } else {
            Site(B3ObligationKind.Precondition, call, requires, requires.Condition, environment, true,
              requires.Attributes);
          }
        } else if (requires.CanAlwaysAssume()) {
          Assume(requires.Condition, environment, requires.Attributes);
        }
      }
      if (wildcards.Count != 0) {
        WildcardPrecondition(call, wildcards, checkedTogether, environment);
        // Then Boogie assumes every requires that is not free, a free call's too, over the arguments and the
        // wildcards' arbitrary values.
        foreach (var (formal, arbitrary) in wildcardTemporaries) { environment[formal] = arbitrary; }
        foreach (var requires in callee.Requires.Where(requires => !requires.Free)) {
          Assume(requires.Condition, environment, null);
        }
      }
      // The frame: the modeled globals the callee may modify, each with its value before the call, which old reads
      // in the callee's ensures. A global outside the frame is not changed by the call, so there old reads its
      // current value.
      var frame = new List<Variable>();
      var callOld = new Dictionary<Variable, string>();
      foreach (var modified in callee.Modifies) {
        if (modified.Decl is not { } global || !globals.TryGetValue(global, out var name) || callOld.ContainsKey(global)) {
          continue;
        }
        var temporary = B3Names.Generated("t", temporaries++);
        Line($"val {temporary}: {Symbols.Sort(global.TypedIdent.Type)} := {name}");
        callOld[global] = temporary;
        frame.Add(global);
      }
      // The outputs go to fresh temporaries, arbitrary when declared, so the ensures speak of the callee's outputs
      // even where a target is also in the frame, or an argument.
      var outputs = new List<string?>();
      foreach (var formal in callee.OutParams) {
        if (Symbols.Sort(formal.TypedIdent.Type) is not { } type) {
          outputs.Add(null);
          continue;
        }
        var temporary = B3Names.Generated("t", temporaries++);
        Line($"var {temporary}: {type}");
        environment[formal] = temporary;
        outputs.Add(temporary);
      }
      foreach (var global in frame) { Line($"reinit {globals[global]}"); }
      // Every where clause of what was havocked, after the whole havoc, so one may read another.
      foreach (var formal in callee.OutParams) {
        if (formal.TypedIdent.WhereExpr is { } where) { Assume(where, environment, formal.Attributes); }
      }
      foreach (var global in frame) { AssumeWhere(global); }
      foreach (var ensures in callee.Ensures) { Assume(ensures.Condition, environment, ensures.Attributes, callOld); }
      // The targets, in order, as Boogie assigns them after the call.
      for (var i = 0; i < callee.OutParams.Count; i++) {
        if (call.Outs[i]?.Decl is { } variable && variables.TryGetValue(variable, out var name)) {
          Line(outputs[i] is { } output ? $"{name} := {output}" : $"reinit {name}");
        }
      }
    }

    /// <summary>
    /// The one check of a call with wildcard arguments, as Boogie makes it: not one check per requires, but one
    /// assertion, at the call and with the call's attributes, that some values of the wildcards satisfy every
    /// checked requires together, <c>exists w :: Pre1 &amp;&amp; ... &amp;&amp; Prek</c>, with the other formals
    /// the arguments' values (<c>true</c> when none is checked, as in a free call). Like any checked site, it is
    /// assumed afterwards where it is not the target.
    /// </summary>
    private void WildcardPrecondition(CallCmd call, List<Variable> wildcards, List<Expr> checkedTogether,
      Dictionary<Variable, string> environment) {
      var bound = new Dictionary<Variable, Expr>();
      var dummies = new List<Variable>();
      foreach (var formal in wildcards) {
        var dummy = new BoundVariable(formal.tok, new TypedIdent(formal.tok, formal.Name, formal.TypedIdent.Type));
        dummies.Add(dummy);
        bound[formal] = new IdentifierExpr(dummy.tok, dummy);
      }
      var substitution = Substituter.SubstitutionFromDictionary(bound);
      Expr? conjunction = null;
      foreach (var condition in checkedTogether) {
        var substituted = Substituter.Apply(substitution, condition);
        conjunction = conjunction == null ? substituted : Expr.And(conjunction, substituted);
      }
      var exists = new ExistsExpr(call.tok, dummies, conjunction ?? Expr.True) { Type = Microsoft.Boogie.Type.Bool };
      var assertion = new AssertCmd(call.tok, exists) {
        Attributes = (QKeyValue?)call.Attributes?.Clone()
      };
      Site(B3ObligationKind.Assertion, assertion, null, exists, environment, true, assertion.Attributes);
    }
  }
}
