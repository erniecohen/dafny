#nullable enable
using System.Collections.Generic;
using System.Linq;
using Microsoft.Boogie;

namespace DafnyB3.Backend;

/// <summary>
/// Shares first-order predicate lambdas by the pinned Boogie's maximal-hole templates.
/// Each occurrence still evaluates its own hole expressions.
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

  private Lift? Compute(LambdaExpr lambda) {
    if (lambda.Attributes != null || lambda.TypeParameters.Count != 0 || lambda.Dummies.Count != 1 ||
        lambda.Body.Type is not { IsBool: true } || !FirstOrder(lambda.Body)) {
      return null;
    }

    // MaxHolesLambdaLifter and LambdaLiftingMaxHolesFiller first find the subexpressions
    // that depend on a binder, then replace each maximal hole in argument order.
    var parameter = lambda.Dummies[0];
    var dependent = new HashSet<Expr>(ReferenceEqualityComparer.Instance);
    MarkDependent(lambda.Body);
    var arguments = new List<Expr>();
    var dummies = new List<Variable>();
    var body = ReplaceHoles(lambda.Body);
    dummies.Add(parameter);
    var lift = new Lift(lambda, arguments, dummies, body);
    foreach (var template in templates) {
      if (template.Origin.Type.Equals(lambda.Type) && SameTemplate(template, lift)) {
        return lift with { Origin = template.Origin };
      }
    }
    templates.Add(lift);
    return lift;

    bool MarkDependent(Expr expression) {
      var usesParameter = expression is IdentifierExpr identifier && identifier.Decl == parameter;
      if (expression is NAryExpr application) {
        foreach (var argument in application.Args) {
          usesParameter |= MarkDependent(argument);
        }
      }
      if (usesParameter) { dependent.Add(expression); }
      return usesParameter;
    }

    Expr ReplaceHoles(Expr expression) {
      if (!dependent.Contains(expression)) {
        var hole = new BoundVariable(expression.tok,
          new TypedIdent(expression.tok, $"hole{arguments.Count}", expression.Type));
        arguments.Add(expression);
        dummies.Add(hole);
        return new IdentifierExpr(expression.tok, hole);
      }
      return expression is NAryExpr application
        ? new NAryExpr(application.tok, application.Fun, application.Args.Select(ReplaceHoles).ToList()) {
          Type = application.Type, TypeParameters = application.TypeParameters
        }
        : expression;
    }
  }

  private static bool FirstOrder(Expr expression) => expression switch {
    IdentifierExpr or LiteralExpr => true,
    NAryExpr application => application.Args.All(FirstOrder),
    _ => false
  };

  // Compare the typed templates before any B3 rewriting. Boogie's alpha equality alone does not
  // compare all actual type arguments. A template may mention a different instance even at the same result type.
  private static bool SameTemplate(Lift left, Lift right) {
    if (left.Arguments.Count != right.Arguments.Count || left.Dummies.Count != right.Dummies.Count ||
        !left.Dummies.Zip(right.Dummies).All(pair => pair.First.TypedIdent.Type.Equals(pair.Second.TypedIdent.Type))) {
      return false;
    }
    var renaming = left.Dummies.Zip(right.Dummies).ToDictionary(pair => pair.First, pair => pair.Second);
    return SameBody(left.Body, right.Body, renaming);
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
      _ => false
    };
  }
}
