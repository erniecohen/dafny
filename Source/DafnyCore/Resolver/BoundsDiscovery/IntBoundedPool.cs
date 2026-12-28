//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------

using System.Diagnostics.Contracts;

namespace Microsoft.Dafny;

public class IntBoundedPool : BoundedPool {
  public readonly Expression LowerBound;
  public readonly Expression UpperBound;

  /// <summary>
  /// The bounds of the range that compiled code enumerates, of type "int", or null for a side where these are
  /// "LowerBound" and "UpperBound". Only the compiler uses them. See "CompiledIntegerRange".
  /// </summary>
  public Expression CompiledLowerBound;
  public Expression CompiledUpperBound;

  /// <summary>
  /// Like "Source" and "ImpliesSource", for each of the two bounds
  /// </summary>
  internal (int Position, bool Implied) LowerSource = (-1, true);
  internal (int Position, bool Implied) UpperSource = (-1, true);

  public IntBoundedPool(Expression lowerBound, Expression upperBound) {
    Contract.Requires(lowerBound != null || upperBound != null);
    LowerBound = lowerBound;
    UpperBound = upperBound;
  }
  public override PoolVirtues Virtues {
    get {
      if (LowerBound != null && UpperBound != null) {
        return PoolVirtues.Finite | PoolVirtues.Enumerable | PoolVirtues.IndependentOfAlloc | PoolVirtues.IndependentOfAlloc_or_ExplicitAlloc;
      } else {
        return PoolVirtues.Enumerable | PoolVirtues.IndependentOfAlloc | PoolVirtues.IndependentOfAlloc_or_ExplicitAlloc;
      }
    }
  }
  public override int Preference() => LowerBound != null && UpperBound != null ? 5 : 4;

  public override BoundedPool Clone(Cloner cloner) {
    return new IntBoundedPool(cloner.CloneExpr(LowerBound), cloner.CloneExpr(UpperBound)) {
      CompiledLowerBound = cloner.CloneExpr(CompiledLowerBound),
      CompiledUpperBound = cloner.CloneExpr(CompiledUpperBound),
      Definedness = Definedness?.Map(cloner.CloneExpr)
    };
  }
}
