//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------

using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Numerics;
using JetBrains.Annotations;

namespace Microsoft.Dafny;

public abstract class BoundedPool : ICloneable<BoundedPool> {
  [Flags]
  public enum PoolVirtues {
    None = 0,
    Finite = 1,
    Enumerable = 2,
    IndependentOfAlloc = 4,
    IndependentOfAlloc_or_ExplicitAlloc = 8
  }

  public abstract PoolVirtues Virtues { get; }

  /// <summary>
  /// A higher preference is better.
  /// A preference below 2 is a last-resort bounded pool. Bounds discovery will not consider
  /// such a pool to be final until there are no other choices.
  ///
  /// For easy reference, here is the BoundedPool hierarchy and their preference levels:
  ///
  /// 0: AllocFreeBoundedPool
  /// 0: ExplicitAllocatedBoundedPool
  /// 0: SpecialAllocIndependenceAllocatedBoundedPool
  /// 0: OlderBoundedPool
  ///
  /// 1: WiggleWaggleBound
  ///
  /// 2: SuperSetBoundedPool
  /// 2: DatatypeInclusionBoundedPool
  ///
  /// 3: SubSetBoundedPool
  ///
  /// 4: IntBoundedPool with one bound
  /// 5: IntBoundedPool with both bounds
  /// 5: CharBoundedPool
  ///
  /// 8: DatatypeBoundedPool
  ///
  /// 10: CollectionBoundedPool
  ///     - SetBoundedPool
  ///     - MultiSetBoundedPool
  ///     - MapBoundedPool
  ///     - SeqBoundedPool
  ///
  /// 14: BoolBoundedPool
  ///
  /// 15: ExactBoundedPool
  /// </summary>
  public abstract int Preference(); // higher is better

  /// <summary>
  /// The position, among the conjuncts that bounds discovery looked at, of the conjunct that this pool comes from, or -1 if
  /// it comes from the type of the variable.
  /// </summary>
  internal int Source = -1;

  /// <summary>
  /// Whether every value of this pool satisfies the conjunct at "Source". That is not so if the bound was obtained by
  /// replacing a later variable in the conjunct by a bound of that variable.
  /// </summary>
  internal bool ImpliesSource = true;

  /// <summary>
  /// What has to hold for evaluating the bound of this pool, or null if that cannot fail. Only the compiler uses this.
  /// </summary>
  internal BoundDefinedness Definedness;

  public static BoundedPool GetBest(List<BoundedPool> bounds) {
    Contract.Requires(bounds != null);
    bounds = CombineIntegerBounds(bounds);
    BoundedPool best = null;
    foreach (var bound in bounds) {
      if (best is IntBoundedPool ibp0 && bound is IntBoundedPool ibp1) {
        var combined = new IntBoundedPool(
          ChooseBestIntegerBound(ibp0.LowerBound, ibp1.LowerBound, true),
          ChooseBestIntegerBound(ibp0.UpperBound, ibp1.UpperBound, false));
        // If both bounds are literals, then the source of the result does not matter.
        combined.LowerSource = ibp0.LowerBound != null ? ibp0.LowerSource : ibp1.LowerSource;
        combined.UpperSource = ibp0.UpperBound != null ? ibp0.UpperSource : ibp1.UpperSource;
        best = combined;
      } else if (best == null || bound.Preference() > best.Preference()) {
        best = bound;
      }
    }
    return best;
  }

  [CanBeNull]
  static Expression ChooseBestIntegerBound([CanBeNull] Expression a, [CanBeNull] Expression b, bool pickMax) {
    if (a == null || b == null) {
      return a ?? b;
    }

    if (Expression.IsIntLiteral(a, out var aa) && Expression.IsIntLiteral(b, out var bb)) {
      var x = pickMax ? BigInteger.Max(aa, bb) : BigInteger.Min(aa, bb);
      return new LiteralExpr(a.Origin, x) { Type = a.Type };
    }
    // we don't know how to determine which of "a" or "b" is better, so we'll just return "a"
    // (better would be to return an expression that computes to the minimum of "a" and "b")
    return a;
  }

  public static List<VT> MissingBounds<VT>(List<VT> vars, List<BoundedPool> bounds, PoolVirtues requiredVirtues) where VT : IVariable {
    Contract.Requires(vars != null);
    Contract.Requires(bounds == null || vars.Count == bounds.Count);
    Contract.Ensures(Contract.Result<List<VT>>() != null);
    var missing = new List<VT>();
    for (var i = 0; i < vars.Count; i++) {
      if (bounds == null || bounds[i] == null ||
          (bounds[i].Virtues & requiredVirtues) != requiredVirtues ||
          ((requiredVirtues & PoolVirtues.Enumerable) != 0 && !bounds[i].IsCompilable(vars[i].Type))) {
        missing.Add(vars[i]);
      }
    }
    return missing;
  }

  public static List<bool> HasBounds(List<BoundedPool> bounds, PoolVirtues requiredVirtues = PoolVirtues.None) {
    Contract.Requires(bounds != null);
    Contract.Ensures(Contract.Result<List<bool>>() != null);
    Contract.Ensures(Contract.Result<List<bool>>().Count == bounds.Count);
    return bounds.ConvertAll(bound => bound != null && (bound.Virtues & requiredVirtues) == requiredVirtues);
  }

  static List<BoundedPool> CombineIntegerBounds(List<BoundedPool> bounds) {
    var lowerBounds = new List<IntBoundedPool>();
    var upperBounds = new List<IntBoundedPool>();
    var others = new List<BoundedPool>();
    foreach (var b in bounds) {
      var ib = b as IntBoundedPool;
      if (ib != null && ib.UpperBound == null) {
        lowerBounds.Add(ib);
      } else if (ib != null && ib.LowerBound == null) {
        upperBounds.Add(ib);
      } else {
        others.Add(b);
      }
    }
    // pair up the bounds
    var n = Math.Min(lowerBounds.Count, upperBounds.Count);
    for (var i = 0; i < n; i++) {
      others.Add(new IntBoundedPool(lowerBounds[i].LowerBound, upperBounds[i].UpperBound) {
        LowerSource = lowerBounds[i].LowerSource,
        UpperSource = upperBounds[i].UpperSource
      });
    }
    for (var i = n; i < lowerBounds.Count; i++) {
      others.Add(lowerBounds[i]);
    }
    for (var i = n; i < upperBounds.Count; i++) {
      others.Add(upperBounds[i]);
    }
    return others;
  }

  /// <summary>
  /// Set under --legacy-unchecked-type-arguments. See ExpressionTester.IsTypeTestCompilable.
  /// </summary>
  public bool LegacyUncheckedTypeArguments { get; set; }

  /// <summary>
  /// Returns whether or not it can be checked, at run time, that a value enumerated from this pool has type "boundVariableType".
  /// This default is for pools that enumerate values of the ancestor type of "boundVariableType". A pool that obtains its values
  /// from an expression must also consider the type of that expression, because the values need not have the type arguments of
  /// "boundVariableType".
  /// </summary>
  public virtual bool IsCompilable(Type boundVariableType) =>
    ExpressionTester.IsTypeTestCompilable(boundVariableType.NormalizeToAncestorType(), boundVariableType, LegacyUncheckedTypeArguments);

  /// <summary>
  /// Returns whether or not it can be checked, at run time, that a value of type "sourceType" has type "boundVariableType". This
  /// is so if there is a type test, or if the code generator can test the constraints in the type arguments.
  /// </summary>
  protected bool IsCompilable(Type sourceType, Type boundVariableType) =>
    ExpressionTester.IsTypeTestCompilable(sourceType, boundVariableType, LegacyUncheckedTypeArguments) ||
    NestedConstraintTest.Exists(sourceType, boundVariableType);

  public abstract BoundedPool Clone(Cloner cloner);
}