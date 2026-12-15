#nullable enable
using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using System.Text;
using Microsoft.Boogie;

namespace DafnyB3.Backend;

/// <summary>What a checked site is, for reporting a failure as the native backend does.</summary>
public enum B3ObligationKind { Assertion, Precondition, Postcondition }

/// <summary>
/// One checked site of an implementation, in a fixed traversal order. <see cref="Site"/> is the Boogie
/// command that checks it (an assert, a call or a return), and <see cref="Clause"/> the callee's
/// requires or the procedure's ensures that it checks, if any.
/// </summary>
public sealed record B3Obligation(int Index, B3ObligationKind Kind, Absy Site, Absy? Clause) {
  public IToken Token => Site.tok;
}

/// <summary>
/// Lowers one Boogie implementation of the shared pre-VC translation, and the declarations and axioms
/// it depends on, to B3: one B3 program per checked site. The program for site k checks site k and
/// treats every other site as an assumption, as Boogie's own per-assertion splitting does.
///
/// The fragment is deliberately small: variables, functions and constants of the modeled sorts (int,
/// bool, and each zero-arity type constructor as a sort of its own, see <see cref="Symbols.Sort"/>);
/// arithmetic, comparisons, equality, connectives, conditionals, lets and quantifiers over them;
/// assignments, havoc, assume, assert, if (deterministic or not), return, and calls by their
/// specifications. Symbols get canonical names (<see cref="B3Names"/>). No global variable is
/// modeled. Everything else is handled so that no result rests on it:
/// - an assumption, precondition, where clause or axiom that cannot be lowered is dropped, which
///   only weakens what the solver may use (a conjunction keeps the conjuncts it can lower);
/// - an assignment whose right-hand side cannot be lowered makes its target arbitrary;
/// - a variable of any other type is not modeled, so nothing that mentions it can be lowered;
/// - a check that cannot be lowered is reported unsupported, and never proved;
/// - any other statement (loops, breaks, gotos, hide/reveal, and the rest) makes the whole
///   implementation unsupported.
/// </summary>
public sealed class B3Lowering {
  public const string UnitName = "Obligation";

  private readonly Implementation implementation;
  private readonly IReadOnlyList<Axiom> axioms;
  private readonly HashSet<Function> identities;
  private readonly ReturnCmd fallOffReturn;

  /// <summary>Why the whole implementation is outside the fragment, or null.</summary>
  public string? Unsupported { get; }
  public IReadOnlyList<B3Obligation> Obligations { get; } = [];

  public B3Lowering(Program program, Implementation implementation) {
    this.implementation = implementation;
    axioms = program.TopLevelDeclarations.OfType<Axiom>().ToList();
    identities = ProvenIdentities(program, axioms);
    fallOffReturn = new ReturnCmd(implementation.StructuredStmts?.EndCurly ?? implementation.tok);
    if (implementation.StructuredStmts == null) {
      Unsupported = "the implementation has no structured body";
      return;
    }
    if (implementation.TypeParameters.Count != 0 || implementation.Proc.TypeParameters.Count != 0) {
      Unsupported = "the implementation is polymorphic";
      return;
    }
    try {
      var emitter = new Emitter(this, -1);
      emitter.Procedure();
      Obligations = emitter.Collected;
    } catch (UnsupportedException unsupported) {
      Unsupported = unsupported.Message;
    }
  }

  /// <summary>
  /// The B3 program that checks obligation <paramref name="index"/>, or null with the reason when that
  /// obligation's own condition cannot be lowered.
  /// </summary>
  public (string? Program, string? Unsupported) Lower(int index) {
    if (Unsupported != null) { return (null, Unsupported); }
    var emitter = new Emitter(this, index);
    emitter.Procedure();
    if (emitter.TargetUnsupported != null) { return (null, emitter.TargetUnsupported); }
    if (!emitter.TargetEmitted) {
      throw new InvalidOperationException($"Obligation {index} was not emitted");
    }
    var text = new StringBuilder();
    var included = emitter.Symbols.IncludeAxioms(axioms);
    foreach (var declaration in emitter.Symbols.TypeDeclarations) { text.AppendLine(declaration); }
    foreach (var declaration in emitter.Symbols.Declarations) { text.AppendLine(declaration); }
    foreach (var axiom in included) { text.AppendLine(axiom); }
    text.AppendLine($"procedure {UnitName}() {{");
    text.Append(emitter.Body);
    text.AppendLine("}");
    return (text.ToString(), null);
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
      if (function.InParams.Count != 1 || !function.CheckBooleanAttribute("identity", ref claimed) || !claimed) {
        continue;
      }
      if (Bare(function.Body) is IdentifierExpr { Decl: { } formal } && formal == function.InParams[0] ||
          axioms.Any(axiom => StatesIdentity(axiom.Expr, function))) {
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
  internal sealed class Symbols(IReadOnlySet<Function> identities) {
    public IReadOnlySet<Function> Identities => identities;
    private readonly Dictionary<Declaration, string?> names = new();
    private readonly List<string> typeDeclarations = [];
    private readonly HashSet<string> sorts = [];
    private readonly List<string> declarations = [];
    private readonly HashSet<Declaration> used = [];
    private int bound;
    public IReadOnlyList<string> TypeDeclarations => typeDeclarations;
    public IReadOnlyList<string> Declarations => declarations;

    public string NewBound() => B3Names.Generated("q", bound++);

    /// <summary>
    /// The B3 type of a Boogie type, or null when the type is not modeled. <c>int</c> and <c>bool</c> are
    /// B3's own. Every other modeled type is a type constructor of arity zero, after the expansion of type
    /// synonyms, and becomes a B3 <c>type</c> of its own, declared on first use: an uninterpreted, nonempty
    /// sort, as the Boogie type is. Distinct constructors are distinct sorts. Not modeled: a constructor
    /// with arguments, a constructor with a <c>{:builtin}</c> interpretation or a Boogie datatype, a map
    /// type, a type variable, and <c>real</c> and bitvectors.
    /// </summary>
    public string? Sort(Microsoft.Boogie.Type? type) {
      if (type == null) { return null; }
      var expanded = Expand(type);
      if (expanded.IsInt) { return "int"; }
      if (expanded.IsBool) { return "bool"; }
      if (expanded is not CtorType { Arguments.Count: 0, Decl: { } decl } || decl is DatatypeTypeCtorDecl ||
          decl.FindStringAttribute("builtin") != null) {
        return null;
      }
      var name = B3Names.Type(decl.Name);
      if (sorts.Add(name)) { typeDeclarations.Add($"type {name}"); }
      return name;
    }

    /// <summary>A type with its synonyms expanded and its resolved proxies followed, at the top.</summary>
    private static Microsoft.Boogie.Type Expand(Microsoft.Boogie.Type type) => type switch {
      TypeSynonymAnnotation synonym => Expand(synonym.ExpandedType),
      TypeProxy { ProxyFor: { } resolved } => Expand(resolved),
      _ => type
    };

    public string? Constant(Constant constant) {
      if (names.TryGetValue(constant, out var known)) { return known; }
      var type = Sort(constant.TypedIdent.Type);
      string? name = null;
      if (type != null) {
        name = B3Names.Constant(constant.Name);
        // Uniqueness of a unique constant is an assumption, and is dropped.
        declarations.Add($"function {name}(): {type}");
      }
      names[constant] = name;
      if (name != null) { used.Add(constant); }
      return name;
    }

    public string? Function(Function function) {
      if (names.TryGetValue(function, out var known)) { return known; }
      var types = function.InParams.Select(p => Sort(p.TypedIdent.Type)).ToList();
      var result = Sort(function.OutParams[0].TypedIdent.Type);
      if (function.TypeParameters.Count != 0 || result == null || types.Any(t => t == null)) {
        names[function] = null;
        return null;
      }
      var name = B3Names.Function(function.Name);
      names[function] = name;
      used.Add(function);
      var environment = new Dictionary<Variable, string>();
      var formals = new List<string>();
      for (var i = 0; i < function.InParams.Count; i++) {
        var formal = B3Names.Generated("p", i);
        environment[function.InParams[i]] = formal;
        formals.Add($"{formal}: {types[i]}");
      }
      var header = $"function {name}({string.Join(", ", formals)}): {result}";
      // A definition the fragment cannot express is dropped: the function is then uninterpreted, which
      // only weakens what the solver may use. Builtin interpretations are dropped the same way.
      var body = function.Body == null ? null : new ExprLowering(this, environment).Lower(function.Body);
      declarations.Add(body == null ? header : $"{header} {{ {body} }}");
      return name;
    }

    /// <summary>
    /// The axioms that mention a symbol in use, to a fixpoint, each lowered whole: an axiom the fragment
    /// cannot express is dropped, which only weakens what the solver may use.
    /// </summary>
    public List<string> IncludeAxioms(IReadOnlyList<Axiom> candidates) {
      var included = new List<string>();
      var done = new HashSet<Axiom>();
      bool changed;
      do {
        changed = false;
        foreach (var axiom in candidates) {
          if (done.Contains(axiom)) { continue; }
          var mentioned = SymbolCollector.Collect(axiom.Expr);
          if (!mentioned.Any(used.Contains)) { continue; }
          done.Add(axiom);
          var lowered = new ExprLowering(this, new Dictionary<Variable, string>()).Lower(axiom.Expr);
          if (lowered == null) { continue; }
          included.Add($"axiom {lowered}");
          changed = true;
        }
      } while (changed);
      return included;
    }
  }

  /// <summary>The functions and constants an expression mentions, in the expression forms the fragment lowers.</summary>
  private static class SymbolCollector {
    public static HashSet<Declaration> Collect(Expr expr) {
      var symbols = new HashSet<Declaration>();
      Walk(expr, symbols);
      return symbols;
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
        case OldExpr old:
          Walk(old.Expr, symbols);
          break;
        case QuantifierExpr quantifier:
          Walk(quantifier.Body, symbols);
          for (var trigger = quantifier.Triggers; trigger != null; trigger = trigger.Next) {
            foreach (var term in trigger.Tr) { Walk(term, symbols); }
          }
          break;
        case LetExpr let:
          foreach (var rhs in let.Rhss) { Walk(rhs, symbols); }
          Walk(let.Body, symbols);
          break;
      }
    }
  }

  internal sealed class ExprLowering(Symbols symbols, Dictionary<Variable, string> environment) {
    public string? Lower(Expr expr) {
      // An expression too deep to lower on this thread's stack is outside the fragment.
      if (!RuntimeHelpers.TryEnsureSufficientExecutionStack()) { return null; }
      switch (expr) {
        case LiteralExpr { isBool: true } literal:
          return literal.asBool ? "true" : "false";
        case LiteralExpr { isBigNum: true } literal:
          var digits = literal.asBigNum.ToString();
          return digits.StartsWith('-') ? $"(- {digits[1..]})" : digits;
        case IdentifierExpr { Decl: Constant constant }:
          return symbols.Constant(constant) is { } c ? $"{c}()" : null;
        case IdentifierExpr { Decl: GlobalVariable }:
          // No global variable is modeled. That keeps old(e) equal to e (below).
          return null;
        case IdentifierExpr { Decl: { } variable }:
          return environment.GetValueOrDefault(variable);
        case OldExpr old:
          // No global variable is modeled, and old has no effect on anything else.
          return Lower(old.Expr);
        case NAryExpr nary:
          return LowerNAry(nary);
        case QuantifierExpr quantifier:
          return LowerQuantifier(quantifier);
        case LetExpr let:
          return LowerLet(let);
        default:
          return null;
      }
    }

    private string? LowerNAry(NAryExpr nary) {
      var args = nary.Args.Select(Lower).ToList();
      if (args.Any(a => a == null)) { return null; }
      switch (nary.Fun) {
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
          if (op is "div" or "mod" && symbols.Sort(nary.Args[0].Type) != "int") { return null; }
          return op == null ? null : $"({args[0]} {op} {args[1]})";
        case UnaryOperator unary:
          return unary.Op switch {
            UnaryOperator.Opcode.Not => $"(! {args[0]})",
            UnaryOperator.Opcode.Neg when symbols.Sort(nary.Args[0].Type) == "int" => $"(- {args[0]})",
            _ => null
          };
        case FunctionCall { Func: { } function } when IsIdentity(function, nary):
          // The program defines the function as the identity (see ProvenIdentities), so a call is its
          // argument; the defining axiom is an assumption of the Boogie program in any case.
          return args[0];
        case FunctionCall { Func: { } function }:
          return symbols.Function(function) is { } name ? $"{name}({string.Join(", ", args)})" : null;
        case IfThenElse:
          return $"(if {args[0]} {args[1]} else {args[2]})";
        case TypeCoercion coercion:
          // A coercion only annotates a type; it is the identity where both sides are the same modeled sort.
          return symbols.Sort(coercion.Type) is { } sort && sort == symbols.Sort(nary.Args[0].Type) ? args[0] : null;
        default:
          return null;
      }
    }

    private bool IsIdentity(Function function, NAryExpr call) {
      return call.Args.Count == 1 && symbols.Identities.Contains(function) &&
             call.Type != null && call.Args[0].Type != null && call.Type.Equals(call.Args[0].Type);
    }

    private string? LowerQuantifier(QuantifierExpr quantifier) {
      if (quantifier is not (ForallExpr or ExistsExpr) || quantifier.TypeParameters.Count != 0) { return null; }
      var inner = new Dictionary<Variable, string>(environment);
      var bindings = new List<string>();
      foreach (var dummy in quantifier.Dummies) {
        var type = symbols.Sort(dummy.TypedIdent.Type);
        if (type == null) { return null; }
        var name = symbols.NewBound();
        inner[dummy] = name;
        bindings.Add($"{name}: {type}");
      }
      var lowering = new ExprLowering(symbols, inner);
      var body = lowering.Lower(quantifier.Body);
      if (body == null) { return null; }
      var patterns = new StringBuilder();
      for (var trigger = quantifier.Triggers; trigger != null; trigger = trigger.Next) {
        if (!trigger.Pos) { continue; }
        var terms = trigger.Tr.Select(lowering.Lower).ToList();
        // A pattern only steers instantiation; one the fragment cannot express is dropped.
        if (terms.All(t => t != null)) { patterns.Append($" pattern {string.Join(", ", terms)}"); }
      }
      var kind = quantifier is ForallExpr ? "forall" : "exists";
      return $"({kind} {string.Join(", ", bindings)}{patterns} {body})";
    }

    private string? LowerLet(LetExpr let) {
      var inner = new Dictionary<Variable, string>(environment);
      var bindings = new List<(string Name, string Type, string Rhs)>();
      for (var i = 0; i < let.Dummies.Count; i++) {
        var type = symbols.Sort(let.Dummies[i].TypedIdent.Type);
        var rhs = Lower(let.Rhss[i]);
        if (type == null || rhs == null) { return null; }
        var name = symbols.NewBound();
        inner[let.Dummies[i]] = name;
        bindings.Add((name, type, rhs));
      }
      var body = new ExprLowering(symbols, inner).Lower(let.Body);
      if (body == null) { return null; }
      return bindings.AsEnumerable().Reverse()
        .Aggregate(body, (acc, b) => $"(val {b.Name}: {b.Type} := {b.Rhs} {acc})");
    }
  }

  /// <summary>
  /// One traversal of the implementation. With a negative target it only collects the obligations; with
  /// target k it emits the body of the program that checks obligation k. Both use the same order.
  /// </summary>
  private sealed class Emitter(B3Lowering owner, int target) {
    public readonly Symbols Symbols = new(owner.identities);
    public readonly List<B3Obligation> Collected = [];
    public string? TargetUnsupported { get; private set; }
    public bool TargetEmitted { get; private set; }
    public readonly StringBuilder Body = new();
    private readonly Dictionary<Variable, string> variables = new();
    private readonly Dictionary<Variable, string> procedureEnvironment = new();
    private int site;
    private int temporaries;
    private int indent = 1;

    private Implementation Implementation => owner.implementation;

    private void Line(string text) => Body.Append(new string(' ', 2 * indent)).AppendLine(text);

    private string? Lower(Expr expr, Dictionary<Variable, string>? environment = null) =>
      new ExprLowering(Symbols, environment ?? variables).Lower(expr);

    public void Procedure() {
      var implementation = Implementation;
      var procedure = implementation.Proc;
      foreach (var variable in implementation.InParams.Concat(implementation.OutParams).Concat(implementation.LocVars)) {
        if (Symbols.Sort(variable.TypedIdent.Type) is { } type) {
          var name = B3Names.Variable(variable.Name);
          if (variables.ContainsValue(name)) {
            throw new UnsupportedException($"the implementation has two variables named {variable.Name}");
          }
          variables[variable] = name;
          Line($"var {name}: {type}");
        }
      }
      for (var i = 0; i < procedure.InParams.Count; i++) {
        if (variables.TryGetValue(implementation.InParams[i], out var name)) { procedureEnvironment[procedure.InParams[i]] = name; }
      }
      for (var i = 0; i < procedure.OutParams.Count; i++) {
        if (variables.TryGetValue(implementation.OutParams[i], out var name)) { procedureEnvironment[procedure.OutParams[i]] = name; }
      }
      foreach (var (variable, _) in variables.ToList()) { AssumeWhere(variable); }
      foreach (var formal in procedure.InParams.Concat(procedure.OutParams)) {
        if (formal.TypedIdent.WhereExpr is { } where) { Assume(where, procedureEnvironment); }
      }
      foreach (var requires in procedure.Requires) { Assume(requires.Condition, procedureEnvironment); }
      if (Statements(implementation.StructuredStmts)) {
        Return(owner.fallOffReturn);
      }
    }

    private void AssumeWhere(Variable variable) {
      if (variable.TypedIdent.WhereExpr is { } where) { Assume(where, variables); }
    }

    /// <summary>Assumes what can be lowered of a condition: its conjuncts, each whole or not at all.</summary>
    private void Assume(Expr condition, Dictionary<Variable, string> environment) {
      foreach (var conjunct in Conjuncts(condition)) {
        if (Lower(conjunct, environment) is { } lowered) { Line($"assume {lowered}"); }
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
      Dictionary<Variable, string> environment, bool assumeAfter) {
      var index = site++;
      if (target < 0) { Collected.Add(new B3Obligation(index, kind, command, clause)); }
      var lowered = Lower(condition, environment);
      if (index == target) {
        TargetEmitted = true;
        if (lowered == null) {
          TargetUnsupported = "its condition is outside the supported fragment";
        } else {
          Line($"check {lowered}");
        }
      } else if (assumeAfter && lowered != null) {
        Line($"assume {lowered}");
      }
    }

    /// <summary>Emits a statement list; returns whether control can fall off its end.</summary>
    private bool Statements(StmtList list) {
      foreach (var block in list.BigBlocks) {
        foreach (var command in block.simpleCmds) { Command(command); }
        switch (block.ec) {
          case null:
            break;
          case IfCmd ifCmd:
            if (!If(ifCmd)) { return false; }
            break;
          default:
            throw new UnsupportedException($"the implementation contains a {block.ec.GetType().Name}");
        }
        switch (block.tc) {
          case null:
            break;
          case ReturnCmd returnCmd:
            // The rest of this list can be reached only by a jump, and jumps are outside the fragment.
            Return(returnCmd);
            Line("return");
            return false;
          default:
            throw new UnsupportedException($"the implementation contains a {block.tc.GetType().Name}");
        }
      }
      return true;
    }

    private bool If(IfCmd ifCmd) {
      var guard = ifCmd.Guard == null ? null : Lower(ifCmd.Guard);
      // An unknown or unlowerable guard is a nondeterministic choice: both branches stay possible.
      Line(guard == null ? "choose {" : $"if {guard} {{");
      indent++;
      var thenFalls = Statements(ifCmd.Thn);
      indent--;
      Line(guard == null ? "} or {" : "} else {");
      indent++;
      var elseFalls = ifCmd.ElseIf != null ? If(ifCmd.ElseIf)
        : ifCmd.ElseBlock == null || Statements(ifCmd.ElseBlock);
      indent--;
      Line("}");
      return thenFalls || elseFalls;
    }

    /// <summary>As Boogie's return: in order, each checked ensures is checked, each always-assumed free one assumed.</summary>
    private void Return(ReturnCmd returnCmd) {
      foreach (var ensures in Implementation.Proc.Ensures) {
        if (!ensures.Free) {
          Site(B3ObligationKind.Postcondition, returnCmd, ensures, ensures.Condition, procedureEnvironment, true);
        } else if (ensures.CanAlwaysAssume()) {
          Assume(ensures.Condition, procedureEnvironment);
        }
      }
    }

    private void Command(Cmd command) {
      switch (command) {
        case CommentCmd:
        case ChangeScope:
          // A comment, or a hint that opens or closes a solver scope: neither changes the state.
          break;
        case AssertCmd assert:
          Site(B3ObligationKind.Assertion, assert, null, assert.Expr, variables, true);
          break;
        case AssumeCmd assume:
          Assume(assume.Expr, variables);
          break;
        case AssignCmd assign:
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

    private void Call(CallCmd call) {
      var callee = call.Proc;
      if (callee.TypeParameters.Count != 0 || callee.Attributes?.FindBoolAttribute("inline") == true ||
          QKeyValue.FindExprAttribute(callee.Attributes, "inline") != null) {
        throw new UnsupportedException("the implementation calls a polymorphic or inlined procedure");
      }
      var environment = new Dictionary<Variable, string>();
      for (var i = 0; i < callee.InParams.Count; i++) {
        var type = Symbols.Sort(callee.InParams[i].TypedIdent.Type);
        if (type == null || call.Ins[i] == null || Lower(call.Ins[i]) is not { } argument) { continue; }
        var temporary = B3Names.Generated("t", temporaries++);
        Line($"val {temporary}: {type} := {argument}");
        environment[callee.InParams[i]] = temporary;
      }
      // As Boogie's call: in order, each checked requires is checked, each always-assumed free one assumed.
      foreach (var requires in callee.Requires) {
        if (!requires.Free) {
          Site(B3ObligationKind.Precondition, call, requires, requires.Condition, environment, true);
        } else if (requires.CanAlwaysAssume()) {
          Assume(requires.Condition, environment);
        }
      }
      // As Boogie's call: the outputs are havocked and constrained by the *callee's* formals (their
      // where clauses and the ensures), never by the where clauses of the caller's targets.
      for (var i = 0; i < callee.OutParams.Count; i++) {
        if (call.Outs[i]?.Decl is { } variable && variables.TryGetValue(variable, out var name)) {
          Line($"reinit {name}");
          environment[callee.OutParams[i]] = name;
        }
      }
      foreach (var formal in callee.OutParams) {
        if (formal.TypedIdent.WhereExpr is { } where) { Assume(where, environment); }
      }
      foreach (var ensures in callee.Ensures) { Assume(ensures.Condition, environment); }
    }
  }
}
