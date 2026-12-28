#nullable enable

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Diagnostics.Contracts;
using System.Linq;

namespace Microsoft.Dafny;

/// <summary>
/// What a quantifier that trigger selection made says about the quantifier in the program, over the same bound
/// variables: its range and its term as they were written, whose well-formedness is what the verifier checks.
/// "Definitions" is the conjunction of the equations that define the additional bound variables, or null if there
/// are none.  "Reordered" says that parts of a split quantifier were merged in another order than the program's, so
/// that a conjunct (or disjunct) may have lost one that guards it; "Term" then has all of them, in order.
/// </summary>
public record QuantifierSource(Expression? Definitions, Expression? Range, Expression Term, bool Reordered) {
  public QuantifierSource Map(Func<Expression, Expression> f) {
    var definitions = Definitions == null ? null : f(Definitions);
    var range = Range == null ? null : f(Range);
    var term = f(Term);
    return definitions == Definitions && range == Range && term == Term
      ? this
      : new QuantifierSource(definitions, range, term, Reordered);
  }
}

public abstract class QuantifierExpr : ComprehensionExpr, TypeParameter.ParentType {
  public override string WhatKind => "quantifier";

  private int UniqueId;
  private static int currentQuantId = -1;

  protected virtual BinaryExpr.ResolvedOpcode SplitResolvedOp => BinaryExpr.ResolvedOpcode.Or;

  private Expression SplitQuantifierToExpression() {
    Contract.Requires(SplitQuantifier != null && SplitQuantifier.Any());
    Expression accumulator = SplitQuantifier![0];
    for (int tid = 1; tid < SplitQuantifier.Count; tid++) {
      accumulator = new BinaryExpr(Term.Origin, SplitResolvedOp, accumulator, SplitQuantifier[tid]);
    }
    return accumulator;
  }

  private List<Expression>? _SplitQuantifier;
  public List<Expression>? SplitQuantifier {
    get {
      return _SplitQuantifier;
    }
    set {
      Contract.Assert(value != null);
      Contract.Assert(!value.Contains(this)); // don't let it put into its own split quantifiers.
      _SplitQuantifier = value;
      SplitQuantifierExpression = SplitQuantifierToExpression();
    }
  }

  internal Expression? SplitQuantifierExpression { get; private set; }

  /// <summary>
  /// Non-null if trigger selection made this quantifier from another one by naming subexpressions or by merging
  /// split parts.  Used for the can-call assumptions, which are justified only for the quantifier in the program.
  /// Not among the subexpressions: Range and Term have everything that a visitor needs to see.
  /// </summary>
  internal QuantifierSource? Source { get; set; }

  static int FreshQuantId() {
    return System.Threading.Interlocked.Increment(ref currentQuantId);
  }

  public string FullName {
    get {
      return ModuleNamingScope.Current is { } scope
        ? scope.Name(this, () => "q$" + scope.Prefix + scope.Next("quantifier"))
        : "q$" + UniqueId;
    }
  }

  public String Refresh(string prefix, FreshIdGenerator idGen) {
    return idGen.FreshId(prefix);
  }

  [SyntaxConstructor]
  protected QuantifierExpr(
    IOrigin origin, List<BoundVar> boundVars, Expression? range, Expression term, Attributes? attributes = null)
    : base(origin, boundVars, range, term, attributes) {
    this.UniqueId = FreshQuantId();
  }

  protected QuantifierExpr(Cloner cloner, QuantifierExpr original) : base(cloner, original) {
    if (cloner.CloneResolvedFields) {
      if (original.SplitQuantifier != null) {
        SplitQuantifier = original.SplitQuantifier.Select(cloner.CloneExpr).ToList();
      }
      Source = original.Source?.Map(cloner.CloneExpr);
    }
    this.UniqueId = FreshQuantId();
  }

  public virtual Expression LogicalBody(bool bypassSplitQuantifier = false) {
    // Don't call this on a quantifier with a Split clause: it's not a real quantifier. The only exception is the Compiler.
    Contract.Requires(bypassSplitQuantifier || SplitQuantifier == null);
    throw new Cce.UnreachableException(); // This body is just here for the "Requires" clause
  }

  public override IEnumerable<INode> PreResolveChildren => base.SubExpressions;
  public IEnumerable<Expression> PreResolveSubExpressions => base.SubExpressions;

  public override IEnumerable<Expression> SubExpressions {
    get {
      foreach (var e in base.SubExpressions) {
        yield return e;
      }
      foreach (var e in Attributes.SubExpressions(Attributes)) {
        yield return e;
      }

      if (SplitQuantifier != null) {
        foreach (var e in SplitQuantifier) {
          yield return e;
        }
      }
    }
  }

  public IEnumerable<Expression> SplitOrSubExpressions {
    get {
      foreach (var e in Attributes.SubExpressions(Attributes)) {
        yield return e;
      }
      if (SplitQuantifier == null) {
        foreach (var e in base.SubExpressions) {
          yield return e;
        }
      } else {
        foreach (var e in SplitQuantifier) {
          yield return e;
        }
      }
    }
  }
}
