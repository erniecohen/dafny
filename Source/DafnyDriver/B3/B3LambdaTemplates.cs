#nullable enable
using System.Collections.Generic;
using System.Linq;
using Microsoft.Boogie;

namespace DafnyB3.Backend;

/// <summary>
/// Shares lambdas by the pinned Boogie's maximal-hole templates (Core/MaxHolesLambdaLifter.cs and
/// Core/LambdaLiftingMaxHolesFiller.cs, memoized by Core/AlphaEquality.cs in LambdaHelper.LiftedLambdas).
/// Each occurrence still evaluates its own hole expressions, in its own state.
/// </summary>
internal sealed class B3LambdaTemplates {
  internal sealed record Lift(LambdaExpr Origin, IList<Expr> Arguments, List<Variable> Dummies, Expr Body);

  private readonly Dictionary<LambdaExpr, Lift?> occurrences = new(ReferenceEqualityComparer.Instance);
  private readonly List<Lift> templates = [];

  public Lift? Get(LambdaExpr lambda) {
    if (!occurrences.TryGetValue(lambda, out var lift)) {
      occurrences[lambda] = lift = Compute(lambda);
    }
    return lift;
  }

  /// <summary>
  /// The template of a lambda, or null where B3 keeps the occurrence's own function: a lambda with attributes or
  /// over types, and a body whose template B3 does not reproduce exactly (see <see cref="Holes"/>).
  /// </summary>
  private Lift? Compute(LambdaExpr lambda) {
    if (lambda.Attributes != null || lambda.TypeParameters.Count != 0) {
      return null;
    }
    var holes = new Holes(lambda);
    if (!holes.Supported) {
      return null;
    }
    var body = holes.Replace(lambda.Body, false);
    var dummies = new List<Variable>(holes.Dummies);
    dummies.AddRange(lambda.Dummies);
    var lift = new Lift(lambda, holes.Arguments, dummies, body);
    foreach (var template in templates) {
      if (template.Origin.Type.Equals(lambda.Type) && SameTemplate(template, lift)) {
        return lift with { Origin = template.Origin };
      }
    }
    templates.Add(lift);
    return lift;
  }

  /// <summary>
  /// The maximal holes of a lambda's body: the maximal subexpressions free of the variables the lambda binds,
  /// its own and those of the binders inside it. This is the first phase of MaxHolesLambdaLifter; the second,
  /// <see cref="Replace"/>, replaces each hole by a fresh variable, in the order the holes occur.
  ///
  /// Before lifting, LambdaHelper.LiftLambdaMaxHoles replaces each global <c>g</c> free inside an <c>old</c> by
  /// <c>old(g)</c> and drops the <c>old</c>, and a lambda inside the body has already been lifted to a call of its
  /// function. Here an <c>old</c> around a hole stays with the hole, <c>old(e)</c> being <c>e</c> with each global
  /// read in the old state; and an <c>old</c> around an expression that reads a bound variable is dropped, each hole
  /// inside it then evaluated under <c>old</c>. A lambda inside the body that reads none of the bound variables is a
  /// hole, as its lifted call is.
  ///
  /// A lambda inside the body that does read a bound variable stays in the template, with this template's holes
  /// replaced in its body; it is lowered as any lambda is, so it gets its own template.
  ///
  /// The template is not reproduced, and the occurrence keeps its own function, when the body reads a bound
  /// variable in an expression of a kind the lowering does not template, in a binder over types, or in a lambda
  /// with attributes; and when a binder inside it carries an attribute with an
  /// expression argument, where the pinned filler visits the attribute's argument and the holes are not
  /// replaced in the order the lifter found them.
  /// </summary>
  private sealed class Holes {
    private readonly HashSet<Variable> bound = new(ReferenceEqualityComparer.Instance);
    private readonly HashSet<Expr> dependent = new(ReferenceEqualityComparer.Instance);
    public readonly List<Expr> Arguments = [];
    public readonly List<Variable> Dummies = [];
    public bool Supported { get; private set; } = true;

    public Holes(LambdaExpr lambda) {
      bound.UnionWith(lambda.Dummies);
      Mark(lambda.Body);
    }

    /// <summary>Whether an expression reads a bound variable; marks each one that does.</summary>
    private bool Mark(Expr expression) {
      bool reads;
      switch (expression) {
        case IdentifierExpr identifier:
          reads = identifier.Decl != null && bound.Contains(identifier.Decl);
          break;
        case LiteralExpr:
          reads = false;
          break;
        case NAryExpr application:
          reads = false;
          foreach (var argument in application.Args) { reads |= Mark(argument); }
          break;
        case OldExpr old:
          reads = Mark(old.Expr);
          break;
        case ForallExpr or ExistsExpr: {
          var quantifier = (QuantifierExpr)expression;
          if (quantifier.TypeParameters.Count != 0 || ExpressionAttribute(quantifier.Attributes)) { Supported = false; }
          bound.UnionWith(quantifier.Dummies);
          reads = Mark(quantifier.Body);
          for (var trigger = quantifier.Triggers; trigger != null; trigger = trigger.Next) {
            foreach (var term in trigger.Tr) { reads |= Mark(term); }
          }
          break;
        }
        case LetExpr let:
          if (ExpressionAttribute(let.Attributes)) { Supported = false; }
          reads = false;
          foreach (var rhs in let.Rhss) { reads |= Mark(rhs); }
          bound.UnionWith(let.Dummies);
          reads |= Mark(let.Body);
          break;
        case LambdaExpr lambda:
          // Lifted before this one, so a hole when it reads none of the variables bound here. Otherwise its lifted
          // call is part of the template: the lambda's own template, applied to its holes, which this template
          // splits into its own. That is the lambda itself, with this template's holes replaced in its body.
          reads = ReadsBound(lambda);
          if (reads) {
            if (lambda.Attributes != null || lambda.TypeParameters.Count != 0) { Supported = false; }
            bound.UnionWith(lambda.Dummies);
            Mark(lambda.Body);
          }
          break;
        default:
          // A kind the lowering does not template: a hole when it reads no bound variable.
          reads = ReadsBound(expression);
          if (reads) { Supported = false; }
          break;
      }
      if (reads) { dependent.Add(expression); }
      return reads;
    }

    private bool ReadsBound(Expr expression) {
      var free = new GSet<object>();
      expression.ComputeFreeVariables(free);
      return free.OfType<Variable>().Any(bound.Contains);
    }

    private static bool ExpressionAttribute(QKeyValue? attributes) {
      for (var kv = attributes; kv != null; kv = kv.Next) {
        if (kv.Params.Any(parameter => parameter is Expr)) { return true; }
      }
      return false;
    }

    /// <summary>The body with each hole replaced by a fresh variable; <paramref name="inOld"/> inside a dropped <c>old</c>.</summary>
    public Expr Replace(Expr expression, bool inOld) {
      if (!dependent.Contains(expression)) {
        var type = expression.Type ?? expression.ShallowType;
        var hole = new BoundVariable(expression.tok, new TypedIdent(expression.tok, $"hole{Arguments.Count}", type));
        Arguments.Add(inOld ? new OldExpr(expression.tok, expression) { Type = type } : expression);
        Dummies.Add(hole);
        return new IdentifierExpr(expression.tok, hole);
      }
      switch (expression) {
        case NAryExpr application:
          return new NAryExpr(application.tok, application.Fun, application.Args.Select(a => Replace(a, inOld)).ToList()) {
            Type = application.Type, TypeParameters = application.TypeParameters
          };
        case OldExpr old:
          return Replace(old.Expr, true);
        case QuantifierExpr quantifier: {
          var body = Replace(quantifier.Body, inOld);
          var triggers = ReplaceTriggers(quantifier.Triggers, inOld);
          return quantifier is ForallExpr
            ? new ForallExpr(quantifier.tok, quantifier.TypeParameters, quantifier.Dummies, quantifier.Attributes, triggers, body) { Type = quantifier.Type }
            : new ExistsExpr(quantifier.tok, quantifier.TypeParameters, quantifier.Dummies, quantifier.Attributes, triggers, body) { Type = quantifier.Type };
        }
        case LambdaExpr lambda:
          return new LambdaExpr(lambda.tok, lambda.TypeParameters, lambda.Dummies, null, Replace(lambda.Body, inOld)) {
            Type = lambda.Type
          };
        case LetExpr let: {
          var rhss = let.Rhss.Select(rhs => Replace(rhs, inOld)).ToList();
          var body = Replace(let.Body, inOld);
          return new LetExpr(let.tok, let.Dummies, rhss, let.Attributes, body) { Type = let.Type };
        }
        default:
          // A bound variable.
          return expression;
      }
    }

    private Trigger? ReplaceTriggers(Trigger? trigger, bool inOld) {
      if (trigger == null) { return null; }
      var terms = trigger.Tr.Select(term => Replace(term, inOld)).ToList();
      return new Trigger(trigger.tok, trigger.Pos, terms, ReplaceTriggers(trigger.Next, inOld));
    }
  }

  // Compare the typed templates before any B3 rewriting. Boogie's alpha equality alone does not
  // compare all actual type arguments. A template may mention a different instance even at the same result type.
  private static bool SameTemplate(Lift left, Lift right) {
    if (left.Arguments.Count != right.Arguments.Count || left.Dummies.Count != right.Dummies.Count ||
        !SameTypes(left.Dummies, right.Dummies)) {
      return false;
    }
    var renaming = new Dictionary<Variable, Variable>(ReferenceEqualityComparer.Instance);
    Rename(renaming, left.Dummies, right.Dummies);
    return SameBody(left.Body, right.Body, renaming);
  }

  private static bool SameTypes(List<Variable> left, List<Variable> right) =>
    left.Count == right.Count && left.Zip(right).All(pair => pair.First.TypedIdent.Type.Equals(pair.Second.TypedIdent.Type));

  private static void Rename(Dictionary<Variable, Variable> renaming, List<Variable> left, List<Variable> right) {
    foreach (var (x, y) in left.Zip(right)) { renaming[x] = y; }
  }

  private static bool SameBody(Expr left, Expr right, Dictionary<Variable, Variable> renaming) {
    if (!Equals(left.Type, right.Type)) {
      return false;
    }
    return (left, right) switch {
      (IdentifierExpr x, IdentifierExpr y) => renaming.GetValueOrDefault(x.Decl, x.Decl) == y.Decl,
      (LiteralExpr x, LiteralExpr y) => x.Equals(y),
      (NAryExpr x, NAryExpr y) => x.Fun.Equals(y.Fun) &&
                                 (x.Fun is not FunctionCall f || y.Fun is FunctionCall g && f.Func == g.Func) &&
                                 x.TypeParameters.FormalTypeParams
                                   .SequenceEqual(y.TypeParameters.FormalTypeParams) &&
                                 x.TypeParameters.FormalTypeParams
                                   .All(type => x.TypeParameters[type].Equals(y.TypeParameters[type])) &&
                                 x.Args.Count == y.Args.Count &&
                                 x.Args.Zip(y.Args).All(pair => SameBody(pair.First, pair.Second, renaming)),
      (QuantifierExpr x, QuantifierExpr y) => x.GetType() == y.GetType() && SameTypes(x.Dummies, y.Dummies) &&
                                             SameAttributes(x.Attributes, y.Attributes) &&
                                             SameBinder(x, y, renaming),
      (LambdaExpr x, LambdaExpr y) => SameTypes(x.Dummies, y.Dummies) && x.Attributes == null && y.Attributes == null &&
                                     x.TypeParameters.Count == 0 && y.TypeParameters.Count == 0 &&
                                     SameLambdaBody(x, y, renaming),
      (LetExpr x, LetExpr y) => SameTypes(x.Dummies, y.Dummies) && SameAttributes(x.Attributes, y.Attributes) &&
                                x.Rhss.Count == y.Rhss.Count &&
                                x.Rhss.Zip(y.Rhss).All(pair => SameBody(pair.First, pair.Second, renaming)) &&
                                SameLetBody(x, y, renaming),
      _ => false
    };
  }

  private static bool SameBinder(QuantifierExpr x, QuantifierExpr y, Dictionary<Variable, Variable> renaming) {
    Rename(renaming, x.Dummies, y.Dummies);
    if (!SameBody(x.Body, y.Body, renaming)) { return false; }
    Trigger? s = x.Triggers, t = y.Triggers;
    for (; s != null && t != null; s = s.Next, t = t.Next) {
      if (s.Pos != t.Pos || s.Tr.Count != t.Tr.Count ||
          !s.Tr.Zip(t.Tr).All(pair => SameBody(pair.First, pair.Second, renaming))) {
        return false;
      }
    }
    return s == null && t == null;
  }

  private static bool SameLambdaBody(LambdaExpr x, LambdaExpr y, Dictionary<Variable, Variable> renaming) {
    Rename(renaming, x.Dummies, y.Dummies);
    return SameBody(x.Body, y.Body, renaming);
  }

  private static bool SameLetBody(LetExpr x, LetExpr y, Dictionary<Variable, Variable> renaming) {
    Rename(renaming, x.Dummies, y.Dummies);
    return SameBody(x.Body, y.Body, renaming);
  }

  /// <summary>Attributes whose arguments are all strings, equal key by key; others never reach here.</summary>
  private static bool SameAttributes(QKeyValue? left, QKeyValue? right) {
    for (; left != null && right != null; left = left.Next, right = right.Next) {
      if (left.Key != right.Key || left.Params.Count != right.Params.Count ||
          !left.Params.Zip(right.Params).All(pair => pair.First is string s && pair.Second is string t && s == t)) {
        return false;
      }
    }
    return left == null && right == null;
  }
}
