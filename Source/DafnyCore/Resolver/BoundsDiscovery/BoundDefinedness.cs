//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------

using System;
using System.Collections.Generic;
using System.Linq;

namespace Microsoft.Dafny;

/// <summary>
/// The context in which the bound of a variable is defined, for compiled code.
///
/// The verifier checks each conjunct of a range only where the conjuncts to its left hold, for given values of all of the
/// variables. Compiled code takes the bound of a variable from a conjunct and evaluates it before the later variables have
/// values. In "set i: nat, j: Odd | j &lt; k &amp;&amp; i &lt; 100 / (k - 1)" the bound of "i" is defined only if some "j" satisfies
/// "j &lt; k". So where evaluating a bound can fail, the compiled code first evaluates the condition
/// "exists j: Odd :: j &lt; k". If that is false, then no values satisfy the range, and the variable gets no values.
/// </summary>
class BoundDefinedness {
  /// <summary>
  /// The conjuncts to the left of the one that has the bound, without those that are known to hold because of the values that
  /// the variables before this one can have
  /// </summary>
  private readonly List<Expression> before;
  /// <summary>
  /// Conjuncts to the right whose evaluation cannot fail. They can give bounds for the variables in "before".
  /// </summary>
  private readonly List<Expression> after;

  private BoundDefinedness(List<Expression> before, List<Expression> after) {
    this.before = before;
    this.after = after;
  }

  public BoundDefinedness Map(Func<Expression, Expression> f) => new(before.ConvertAll(e => f(e)), after.ConvertAll(e => f(e)));

  /// <summary>
  /// Records the contexts in "pools", which are the best pools of "variables" for the normalized "conjuncts", of which the
  /// first "typeConjuncts" come from the types of the variables. Compiled code checks those for each value of a variable
  /// before it gives a value to the next one.
  /// </summary>
  public static void Record(List<IVariable> variables, List<Expression> conjuncts, int typeConjuncts, List<BoundedPool> pools) {
    for (var i = 0; i < variables.Count; i++) {
      var source = FallibleSource(pools[i]);
      if (source <= typeConjuncts) {
        continue;
      }
      bool IsKnown(int position) => LiteralExpr.IsTrue(conjuncts[position]) ||
        Enumerable.Range(0, i).Any(j => Implies(pools[j], variables[j], position, conjuncts[position]));
      var before = Enumerable.Range(typeConjuncts, source - typeConjuncts).Where(position => !IsKnown(position))
        .Select(position => conjuncts[position]).ToList();
      if (before.Count != 0) {
        pools[i].Definedness = new BoundDefinedness(before, conjuncts.Skip(source + 1).Where(CompiledIntegerRange.CannotFail).ToList());
      }
    }
  }

  /// <summary>
  /// Returns the position of the last conjunct that contributes to a bound of "pool" whose evaluation can fail, or -1.
  /// </summary>
  private static int FallibleSource(BoundedPool pool) {
    int Position(Expression bound, int position) => bound == null || CompiledIntegerRange.CannotFail(bound) ? -1 : position;
    return pool switch {
      IntBoundedPool b => Math.Max(
        LowerCanFail(b) ? b.LowerSource.Position : -1,
        UpperCanFail(b) ? b.UpperSource.Position : -1),
      ExactBoundedPool b => Position(b.E, b.Source),
      SetBoundedPool b => Position(b.Set, b.Source),
      MultiSetBoundedPool b => Position(b.MultiSet, b.Source),
      SubSetBoundedPool b => Position(b.UpperBound, b.Source),
      MapBoundedPool b => Position(b.Map, b.Source),
      SeqBoundedPool b => Position(b.Seq, b.Source),
      _ => -1
    };
  }

  // The bounds that "CompiledIntegerRange" computes cannot fail.
  private static bool LowerCanFail(IntBoundedPool pool) => pool.CompiledLowerBound == null && CanFail(pool.LowerBound);
  private static bool UpperCanFail(IntBoundedPool pool) => pool.CompiledUpperBound == null && CanFail(pool.UpperBound);
  private static bool CanFail(Expression bound) =>
    bound != null && !CompiledIntegerRange.CannotFail(CompiledIntegerRange.ExactInInt(bound));

  /// <summary>
  /// Returns whether each value that compiled code enumerates for "variable" from "pool" satisfies "conjunct".
  /// </summary>
  private static bool Implies(BoundedPool pool, IVariable variable, int position, Expression conjunct) {
    if (pool is not IntBoundedPool range) {
      // The subsets of a set include that set, so they need not satisfy "variable < set".
      return pool is { ImpliesSource: true } and not SubSetBoundedPool && pool.Source == position;
    }
    if (range.LowerSource == (position, true) || range.UpperSource == (position, true)) {
      return true;
    }
    // The bounds may be literals that were combined from several conjuncts.
    if (!CompiledIntegerRange.IsIntegerComparison(conjunct, out var comparison)) {
      return false;
    }
    var side = ModuleResolver.IsolateBoundVariable(variable, comparison.ResolvedOp, comparison.E0, comparison.E1, out var thisSide, out var other);
    if (side < 0 || !CompiledIntegerRange.IsVariable(thisSide, variable) ||
        CompiledIntegerRange.AsConstant(CompiledIntegerRange.ExactInInt(other)) is not { } limit) {
      return false;
    }
    var bound = side == 0 ? range.UpperBound : range.LowerBound;
    if (bound == null || CompiledIntegerRange.AsConstant(CompiledIntegerRange.ExactInInt(bound)) is not { } constant) {
      return false;
    }
    var strict = comparison.ResolvedOp == BinaryExpr.ResolvedOpcode.Lt;
    return side == 0 ? constant - 1 <= (strict ? limit - 1 : limit) : (strict ? limit + 1 : limit) <= constant;
  }

  /// <summary>
  /// Returns the condition under which compiled code may evaluate the bound of "variables[index]", when it has values for
  /// the variables before that one, or null if it always may. "conjunctsAreTested" says that the code has already tested all
  /// of the conjuncts that mention only those variables.
  /// </summary>
  public static Expression Guard(BoundedPool pool, IEnumerable<IVariable> variables, int index, bool conjunctsAreTested) {
    return Guard(pool, variables.Skip(index).ToList(), conjunctsAreTested, out _);
  }

  private static Expression Guard(BoundedPool pool, List<IVariable> pending, bool conjunctsAreTested, out bool isExact) {
    isExact = true;
    if (pool.Definedness is not { } definedness) {
      return null;
    }
    var before = conjunctsAreTested ? definedness.before.Where(c => Mentions(c, pending)).ToList() : definedness.before;
    return SomeValuesSatisfy(before, definedness.after, pending, pool.LegacyUncheckedTypeArguments, out isExact);
  }

  /// <summary>
  /// Returns a condition that holds if there are values for the variables "pending" that satisfy all of "conjuncts", each of
  /// which need only be defined where the ones before it hold. If the condition does not hold, then no values satisfy both
  /// "conjuncts" and "others", whose evaluation cannot fail. Returns null if the condition is "true".
  ///
  /// The condition has to enumerate the variables. Those for which there is no finite set of values are left out, together
  /// with the conjuncts that mention them. Then "isExact" is false, and the condition may hold without such values.
  /// </summary>
  public static Expression SomeValuesSatisfy(List<Expression> conjuncts, List<Expression> others, List<IVariable> pending,
    bool legacyUncheckedTypeArguments, out bool isExact) {
    isExact = true;
    while (true) {
      var variables = pending.Where(v => conjuncts.Exists(c => Mentions(c, [v]))).ToList();
      if (variables.Count == 0) {
        return Conjunction(conjuncts);
      }

      var originals = new Dictionary<BoundVar, IVariable>();
      var substitution = new Dictionary<IVariable, Expression>();
      var boundVars = new List<BoundVar>();
      foreach (var variable in variables) {
        var boundVar = new BoundVar(variable.Origin, variable.Name, variable.Type);
        boundVars.Add(boundVar);
        originals.Add(boundVar, variable);
        substitution.Add(variable, new IdentifierExpr(variable.Origin, boundVar));
      }
      var substituter = new Substituter(null, substitution, new Dictionary<TypeParameter, Type>());
      var withoutVariables = conjuncts.TakeWhile(c => !Mentions(c, variables)).ToList();
      var helpful = others.Where(c => Mentions(c, variables) && !Mentions(c, pending.Except(variables).ToList()));
      var body = Conjunction(conjuncts.Skip(withoutVariables.Count).Concat(helpful).Select(substituter.Substitute).ToList());
      var bounds = ModuleResolver.DiscoverBestBounds_MultipleVars_AllowReordering(boundVars, body, true);
      foreach (var bound in bounds.Where(bound => bound != null)) {
        bound.LegacyUncheckedTypeArguments = legacyUncheckedTypeArguments;
      }

      var missing = BoundedPool.MissingBounds(boundVars, bounds, BoundedPool.PoolVirtues.Finite | BoundedPool.PoolVirtues.Enumerable);
      for (var i = 0; i < boundVars.Count; i++) {
        if (!missing.Contains(boundVars[i])) {
          Guard(bounds[i], boundVars.Skip(i).ToList<IVariable>(), false, out var boundIsExact);
          if (!boundIsExact) {
            missing.Add(boundVars[i]);
          }
        }
      }
      if (missing.Count == 0) {
        withoutVariables.Add(new ExistsExpr(body.Origin, boundVars, null, body, null) { Type = Type.Bool, Bounds = bounds });
        return Conjunction(withoutVariables);
      }

      // Later conjuncts may be defined only where the ones that are left out hold.
      isExact = false;
      var leftOut = missing.ConvertAll(v => originals[v]);
      var remaining = new List<Expression>();
      var complete = true;
      foreach (var conjunct in conjuncts) {
        if (Mentions(conjunct, leftOut)) {
          complete = false;
        } else if (complete || CompiledIntegerRange.CannotFail(conjunct)) {
          remaining.Add(conjunct);
        }
      }
      conjuncts = remaining;
    }
  }

  private static bool Mentions(Expression expr, List<IVariable> variables) {
    return variables.Count != 0 && ModuleResolver.FreeVariables(expr).Overlaps(variables);
  }

  private static Expression Conjunction(List<Expression> conjuncts) {
    return conjuncts.Count == 0 ? null : conjuncts.Aggregate((a, b) => Expression.CreateAnd(a, b));
  }

  /// <summary>
  /// Returns "low" and "high", the bounds of "pool" that compiled code uses, as expressions that cannot fail. If "guard" does
  /// not hold, then the range between them is empty, or, if one of them is null, it is a part of the integers.
  /// </summary>
  public static (Expression Low, Expression High) GuardedRange(Expression guard, IntBoundedPool pool, Expression low, Expression high) {
    var origin = guard.Origin;
    var zero = new LiteralExpr(origin, 0) { Type = Type.Int };
    low = low == null ? null : CompiledIntegerRange.ExactInInt(low);
    high = high == null ? null : CompiledIntegerRange.ExactInInt(high);
    var lowCanFail = LowerCanFail(pool);
    var highCanFail = UpperCanFail(pool);
    return (
      lowCanFail ? Expression.CreateITE(guard, low, highCanFail || high == null ? zero : high) : low,
      highCanFail ? Expression.CreateITE(guard, high, lowCanFail || low == null ? zero : low) : high);
  }

  /// <summary>
  /// Returns an expression for "collection" if "guard" holds, and for an empty collection otherwise.
  /// </summary>
  public static Expression GuardedCollection(Expression guard, Expression collection) {
    if (guard == null) {
      return collection;
    }
    var origin = collection.Origin;
    var type = collection.Type.NormalizeToAncestorType();
    Expression empty = type switch {
      SetType setType => new SetDisplayExpr(origin, setType.Finite, []),
      MultiSetType => new MultiSetDisplayExpr(origin, []),
      MapType mapType => new MapDisplayExpr(origin, mapType.Finite, []),
      _ => new SeqDisplayExpr(origin, [])
    };
    empty.Type = type;
    return new ITEExpr(guard.Origin, false, guard, collection, empty) { Type = type };
  }
}
