//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------

using System.Collections.Generic;
using System.Linq;
using System.Numerics;

namespace Microsoft.Dafny;

/// <summary>
/// Computes the ranges that compiled code enumerates for the integer variables of a comprehension, forall statement or
/// assign-such-that, from all of the inequalities of its range.
///
/// "BoundedPool.GetBest" keeps one bound on each side of a variable, the first one found unless both are literals. For a
/// variable of a constrained type that is the constant from the type, so "forall i: u64 | i &lt; n" was compiled into a
/// loop over all 2^64 values. The verifier reads the bounds that "GetBest" keeps, so these stay as they are, and the
/// range computed here is recorded beside them (see "IntBoundedPool.CompiledLowerBound").
///
/// A compiled range may only be tighter than the one it replaces, never miss a value that satisfies the constraint, and
/// never fail to evaluate. The compiled code still checks the whole constraint for each value it enumerates.
/// </summary>
class CompiledIntegerRange {
  /// <summary>
  /// The number of bounds on each side that a range takes into account. Each one costs only a comparison at run time, but
  /// substituting the bounds of one variable into those of another multiplies them.
  /// </summary>
  private const int MaxBounds = 8;

  /// <summary>
  /// The bounds on one side of a variable, of type "int" and exact (see "ExactInInt").
  /// </summary>
  private class Side {
    /// <summary>The tightest constant bound</summary>
    public BigInteger? Constant;
    /// <summary>The other bounds whose evaluation cannot fail</summary>
    public readonly List<Expression> Bounds = [];
    /// <summary>The bounds that are defined where "Guard" holds. If it does not hold, then the range is empty.</summary>
    public readonly List<(Expression Guard, Expression Bound)> GuardedBounds = [];

    public IEnumerable<Expression> Unguarded(IOrigin origin) => Constant is { } c ? Bounds.Append(Literal(origin, c)) : Bounds;
  }

  private readonly List<IVariable> variables;
  private readonly List<BoundedPool> pools;
  /// <summary>For each variable, its lower bounds and its exclusive upper bounds; null if its pool is not a range</summary>
  private readonly (Side Lower, Side Upper)?[] sides;

  private CompiledIntegerRange(List<IVariable> variables, List<BoundedPool> pools) {
    this.variables = variables;
    this.pools = pools;
    sides = new (Side, Side)?[variables.Count];
  }

  /// <summary>
  /// Records the compiled ranges in the integer pools among "pools", which are the best pools of "variables" for the
  /// normalized "conjuncts". The pool of a variable may depend on the variables before it.
  /// </summary>
  public static void Record(List<IVariable> variables, List<Expression> conjuncts, List<BoundedPool> pools) {
    if (!pools.Exists(pool => pool is IntBoundedPool)) {
      return;
    }
    var ranges = new CompiledIntegerRange(variables, pools);
    // Go backwards, since the bounds of a variable can be computed from those of the variables after it.
    for (var i = variables.Count; 0 <= --i;) {
      if (pools[i] is IntBoundedPool pool) {
        ranges.CollectBounds(i, conjuncts);
        var (lower, upper) = ranges.sides[i]!.Value;
        pool.CompiledLowerBound = CompiledBound(pool.LowerBound, lower, upper, true);
        pool.CompiledUpperBound = CompiledBound(pool.UpperBound, upper, lower, false);
      }
    }
  }

  private void CollectBounds(int index, List<Expression> conjuncts) {
    var lower = new Side();
    var upper = new Side();
    var guard = new RangeGuard();
    foreach (var conjunct in conjuncts) {
      if (LiteralExpr.IsTrue(conjunct)) {
        continue;
      }
      // The variables that are not enumerated yet where the range of "variables[index]" is computed
      var free = ModuleResolver.FreeVariables(conjunct);
      var pending = Enumerable.Range(index, variables.Count - index).Where(i => free.Contains(variables[i])).ToList();
      if (pending.Count == 0) {
        guard.Add(conjunct);
        continue;
      }

      // If "variables[index]" occurs, then only its own bounds matter
      var subject = pending.Contains(index) ? index : pending[0];
      if (!IsIntegerComparison(conjunct, out var comparison)) {
        guard.Block();
        continue;
      }
      var position = ModuleResolver.IsolateBoundVariable(variables[subject], comparison.ResolvedOp, comparison.E0, comparison.E1,
        out var thisSide, out var other);
      if (position < 0 || !IsVariable(thisSide, variables[subject])) {
        guard.Block();
        continue;
      }
      var isUpper = position == 0;
      var bound = ExactInInt(other);
      if (isUpper == (comparison.ResolvedOp == BinaryExpr.ResolvedOpcode.Le)) {
        // Upper bounds are exclusive, lower bounds are inclusive.
        bound = Plus(bound, 1);
      }

      if (pending.Count == 1) {
        if (subject == index) {
          Add(isUpper ? upper : lower, bound, isUpper, guard);
        }
        guard.AddBound(variables[subject], bound, isUpper);
      } else {
        if (subject == index) {
          foreach (var substituted in SubstituteLaterVariables(bound, index, isUpper).Where(CannotFail)) {
            Add(isUpper ? upper : lower, substituted, isUpper, null);
          }
        }
        guard.Block();
      }
    }
    sides[index] = (lower, upper);
  }

  private static void Add(Side side, Expression bound, bool isUpper, RangeGuard guard) {
    if (AsConstant(bound) is { } constant) {
      if (side.Constant is not { } previous || (isUpper ? constant < previous : previous < constant)) {
        side.Constant = constant;
      }
    } else if (side.Bounds.Count + side.GuardedBounds.Count < MaxBounds) {
      if (CannotFail(bound)) {
        side.Bounds.Add(bound);
      } else if (guard is { Blocked: false }) {
        side.GuardedBounds.Add((guard.Condition(bound.Origin), bound));
      }
    }
  }

  /// <summary>
  /// Returns bounds on "variables[index]" that follow from "bound" and mention only variables before it. Where "bound"
  /// grows with a later variable, an upper bound of that variable takes its place in an upper bound, and a lower bound of
  /// it in a lower bound; where "bound" shrinks with it, it is the other way around.
  /// </summary>
  private List<Expression> SubstituteLaterVariables(Expression bound, int index, bool isUpper) {
    var results = new List<Expression> { bound };
    for (var i = variables.Count; index < --i;) {
      var variable = variables[i];
      var next = new List<Expression>();
      foreach (var result in results) {
        if (!ModuleResolver.FreeVariables(result).Contains(variable)) {
          next.Add(result);
        } else if (sides[i] is { } later) {
          var useUpper = IsMonotonic(result, variable, isUpper, true);
          if (useUpper || IsMonotonic(result, variable, !isUpper, false)) {
            next.AddRange((useUpper ? later.Upper : later.Lower).Unguarded(bound.Origin)
              .Where(b => !ModuleResolver.FreeVariables(b).Contains(variables[index]))
              .Select(b => ExactInInt(BoogieGenerator.Substitute(result, variable, b))));
          }
        }
      }
      results = next.Take(MaxBounds).ToList();
    }
    return results;
  }

  /// <summary>
  /// Returns the bound that the compiled range uses instead of "original", or null to use "original" itself. That is
  /// done unless "original" is a constant and there is something better, or "original" can fail to evaluate and there is
  /// a condition for that, so that other ranges compile as they always have.
  /// </summary>
  private static Expression CompiledBound(Expression original, Side side, Side opposite, bool isLower) {
    if (original == null) {
      return null;
    }
    var origin = original.Origin;
    if (AsConstant(ExactInInt(original)) is not { } originalConstant) {
      if (CannotFail(ExactInInt(original)) || side.GuardedBounds.All(b => LiteralExpr.IsTrue(b.Guard))) {
        return null;
      }
      return Tightest(side.Unguarded(origin).Concat(Guarded(side.GuardedBounds, opposite, Literal(origin, BigInteger.Zero))).ToList(), isLower);
    }
    var constant = side.Constant is { } c ? (isLower ? BigInteger.Max(c, originalConstant) : BigInteger.Min(c, originalConstant))
      : originalConstant;

    // Leave out the bounds that the constant implies, and the constant if one of the others implies it.
    bool Useful(Expression bound) {
      var (min, max) = ValueRange(bound);
      return isLower ? !(max <= constant) : !(constant <= min);
    }
    bool ImpliesConstant(Expression bound) {
      var (min, max) = ValueRange(bound);
      return isLower ? constant <= min : max <= constant;
    }
    var bounds = side.Bounds.Where(Useful).ToList();
    var guarded = side.GuardedBounds.Where(b => Useful(b.Bound)).ToList();
    if (bounds.Count + guarded.Count == 0 && constant == originalConstant) {
      return null;
    }
    var needsConstant = !bounds.Exists(ImpliesConstant) && !guarded.Exists(b => ImpliesConstant(b.Bound));
    if (needsConstant) {
      bounds.Add(Literal(origin, constant));
    }
    bounds.AddRange(Guarded(guarded, opposite, Literal(origin, constant)));
    return Tightest(bounds, isLower);
  }

  /// <summary>
  /// Returns "bounds" as expressions that cannot fail. Where a guard does not hold, no value satisfies the constraint, so
  /// a bound of the opposite side makes the range empty. If there is none that cannot fail, "other" is used.
  /// </summary>
  private static IEnumerable<Expression> Guarded(List<(Expression Guard, Expression Bound)> bounds, Side opposite, Expression other) {
    var none = opposite.Unguarded(other.Origin).LastOrDefault(other);
    return bounds.Select(b => LiteralExpr.IsTrue(b.Guard) ? b.Bound : Expression.CreateITE(b.Guard, b.Bound, none));
  }

  /// <summary>
  /// Returns the largest ("isLower") or the smallest of "bounds".
  /// </summary>
  private static Expression Tightest(List<Expression> bounds, bool isLower) {
    if (bounds.Count == 1) {
      return bounds[0];
    }
    // Each comparison repeats both of its operands, so give a name to those that are not cheap to evaluate.
    var named = new List<(BoundVar Name, Expression Value)>();
    var operands = bounds.ConvertAll<Expression>(bound => {
      if (IsCheap(bound)) {
        return bound;
      }
      var name = new BoundVar(bound.Origin, $"_bound{named.Count}", Type.Int);
      named.Add((name, bound));
      return new IdentifierExpr(bound.Origin, name);
    });
    Expression Choose(List<Expression> list) {
      if (list.Count == 1) {
        return list[0];
      }
      var a = Choose(list.GetRange(0, list.Count / 2));
      var b = Choose(list.GetRange(list.Count / 2, list.Count - list.Count / 2));
      return Expression.CreateITE(isLower ? Expression.CreateLess(a, b) : Expression.CreateLess(b, a), b, a);
    }
    var result = Choose(operands);
    for (var i = named.Count; 0 <= --i;) {
      var (name, value) = named[i];
      var pattern = new CasePattern<BoundVar>(name.Origin, name);
      pattern.AssembleExpr(null);
      result = new LetExpr(name.Origin, [pattern], [value], result, true) { Type = Type.Int };
    }
    return result;
  }

  /// <summary>
  /// What compiled code has to check before it evaluates a bound that is defined only where the conjuncts before it
  /// hold, like the "100 / k" of "0 &lt;= i &lt; k &amp;&amp; i &lt; 100 / k". These can mention variables that are not enumerated
  /// yet, here "i", so the condition is that there are values for those that satisfy the conjuncts, here "0 &lt; k". That is
  /// known for inequalities that each bound a single variable. Any other conjunct blocks the bounds after it.
  /// </summary>
  private class RangeGuard {
    private readonly List<Expression> conditions = [];
    private readonly Dictionary<IVariable, (List<Expression> Lower, List<Expression> Upper)> bounds = [];

    public bool Blocked { get; private set; }

    public void Block() => Blocked = true;

    public void Add(Expression condition) {
      if (IsIntegerComparison(condition, out var comparison)) {
        // Leave out what the types imply, such as the constraint of the type of a variable enumerated before.
        var max = ValueRange(ExactInInt(comparison.E0)).Max;
        var min = ValueRange(ExactInInt(comparison.E1)).Min;
        if (comparison.ResolvedOp == BinaryExpr.ResolvedOpcode.Lt ? max < min : max <= min) {
          return;
        }
      }
      if (conditions.Count == MaxBounds) {
        Block();
      } else {
        conditions.Add(condition);
      }
    }

    /// <summary>
    /// Adds the condition that some value of "variable" satisfies both the given bound and those added before it.
    /// </summary>
    public void AddBound(IVariable variable, Expression bound, bool isUpper) {
      if (!bounds.TryGetValue(variable, out var sofar)) {
        sofar = ([], []);
        bounds.Add(variable, sofar);
      }
      foreach (var opposite in isUpper ? sofar.Lower : sofar.Upper) {
        Add(isUpper ? Expression.CreateLess(opposite, bound) : Expression.CreateLess(bound, opposite));
      }
      (isUpper ? sofar.Upper : sofar.Lower).Add(bound);
    }

    public Expression Condition(IOrigin origin) =>
      conditions.Aggregate<Expression, Expression>(Expression.CreateBoolLiteral(origin, true), (a, b) => Expression.CreateAnd(a, b));
  }

  /// <summary>
  /// Returns "expr" as an expression of type "int" that computes additions, subtractions and multiplications, and
  /// divisions by constants, in "int". Bounds discovery adds 1 for "x &lt;= e", moves terms across an inequality, and
  /// substitutes bounds for variables, any of which can take the result out of the range of the type of "expr".
  /// </summary>
  public static Expression ExactInInt(Expression expr) {
    expr = expr.Resolved;
    if (expr is ConversionExpr conversion && IsInteger(conversion.E.Type) && IsInteger(expr.Type)) {
      return ExactInInt(conversion.E);
    }
    if (expr is BinaryExpr {
      ResolvedOp: BinaryExpr.ResolvedOpcode.Add or BinaryExpr.ResolvedOpcode.Sub
          or BinaryExpr.ResolvedOpcode.Mul or BinaryExpr.ResolvedOpcode.Div
    } binary && IsInteger(expr.Type)) {
      var e0 = ExactInInt(binary.E0);
      var e1 = ExactInInt(binary.E1);
      if (binary.ResolvedOp != BinaryExpr.ResolvedOpcode.Div || AsConstant(e1) is { IsZero: false }) {
        var exact = new BinaryExpr(expr.Origin, binary.Op, e0, e1) { ResolvedOp = binary.ResolvedOp, Type = Type.Int };
        return AsConstant(e0) != null && AsConstant(e1) != null && ConstantFolder.TryFoldInteger(exact) is { } folded
          ? Literal(expr.Origin, folded) : exact;
      }
    }
    if (ConstantFolder.TryFoldInteger(expr) is { } value) {
      return Literal(expr.Origin, value);
    }
    return expr.Type.IsIntegerType ? expr : new ConversionExpr(expr.Origin, expr, Type.Int) { Type = Type.Int };
  }

  /// <summary>
  /// Returns whether "expr" is "variable", possibly converted, as in "x as int &lt; |s|". A conversion keeps the value.
  /// </summary>
  public static bool IsVariable(Expression expr, IVariable variable) {
    while (expr.Resolved is ConversionExpr conversion) {
      expr = conversion.E;
    }
    return expr.Resolved is IdentifierExpr { Var: var v } && v == variable;
  }

  public static bool IsIntegerComparison(Expression expr, out BinaryExpr comparison) {
    comparison = expr as BinaryExpr;
    return comparison is { ResolvedOp: BinaryExpr.ResolvedOpcode.Lt or BinaryExpr.ResolvedOpcode.Le } &&
           IsInteger(comparison.E0.Type) && IsInteger(comparison.E1.Type);
  }

  private static bool IsInteger(Type type) => type.IsNumericBased(Type.NumericPersuasion.Int);

  /// <summary>
  /// Returns the constant "value" of type "int". A "LiteralExpr" cannot be negative.
  /// </summary>
  private static Expression Literal(IOrigin origin, BigInteger value) =>
    value.Sign < 0
      ? Expression.CreateSubtract(Literal(origin, BigInteger.Zero), Literal(origin, -value))
      : new LiteralExpr(origin, value) { Type = Type.Int };

  /// <summary>
  /// Returns the value of an exact expression that "Literal" made, or null if "exact" is another expression.
  /// </summary>
  public static BigInteger? AsConstant(Expression exact) => exact switch {
    LiteralExpr { Value: BigInteger value } => value,
    BinaryExpr {
      ResolvedOp: BinaryExpr.ResolvedOpcode.Sub, E0: LiteralExpr { Value: BigInteger { IsZero: true } }, E1: LiteralExpr { Value: BigInteger value }
    } => -value,
    _ => null
  };

  private static Expression Plus(Expression exact, int n) =>
    ExactInInt(new BinaryExpr(exact.Origin, BinaryExpr.Opcode.Add, exact, Literal(exact.Origin, n)) {
      ResolvedOp = BinaryExpr.ResolvedOpcode.Add,
      Type = Type.Int
    });

  /// <summary>
  /// Returns whether the exact expression "expr" never shrinks ("grows"), or never grows, when "x" becomes larger
  /// ("larger") or smaller than a value that it has. The product of two factors that are not negative counts only for a
  /// larger "x", since a smaller one, unlike the values of "x", might make them negative.
  /// </summary>
  private static bool IsMonotonic(Expression expr, IVariable x, bool grows, bool larger) {
    if (!ModuleResolver.FreeVariables(expr).Contains(x)) {
      return true;
    }
    bool Is(Expression e, bool direction) => IsMonotonic(e, x, direction, larger);
    return expr switch {
      IdentifierExpr => grows,
      ConversionExpr { E: var e } => e.Resolved is IdentifierExpr && grows,
      BinaryExpr { ResolvedOp: BinaryExpr.ResolvedOpcode.Add } sum => Is(sum.E0, grows) && Is(sum.E1, grows),
      BinaryExpr { ResolvedOp: BinaryExpr.ResolvedOpcode.Sub } difference => Is(difference.E0, grows) && Is(difference.E1, !grows),
      BinaryExpr { ResolvedOp: BinaryExpr.ResolvedOpcode.Mul } product => (AsConstant(product.E0), AsConstant(product.E1)) switch {
        ({ } c, _) => Is(product.E1, c.Sign < 0 ? !grows : grows),
        (_, { } c) => Is(product.E0, c.Sign < 0 ? !grows : grows),
        _ => larger && grows && ValueRange(product.E0).Min >= 0 && ValueRange(product.E1).Min >= 0 && Is(product.E0, true) && Is(product.E1, true)
      },
      BinaryExpr { ResolvedOp: BinaryExpr.ResolvedOpcode.Div } quotient when AsConstant(quotient.E1) is { } c =>
        Is(quotient.E0, c.Sign < 0 ? !grows : grows),
      _ => false
    };
  }

  /// <summary>
  /// Returns the smallest and the largest value that the exact expression "expr" can have where it is defined, as far as
  /// its literals and the types of its operands tell, or null for one that is not known.
  /// </summary>
  private static (BigInteger? Min, BigInteger? Max) ValueRange(Expression expr) {
    switch (expr) {
      case LiteralExpr { Value: BigInteger value }:
        return (value, value);
      case BinaryExpr { ResolvedOp: BinaryExpr.ResolvedOpcode.Add } sum: {
          var (min0, max0) = ValueRange(sum.E0);
          var (min1, max1) = ValueRange(sum.E1);
          return (min0 + min1, max0 + max1);
        }
      case BinaryExpr { ResolvedOp: BinaryExpr.ResolvedOpcode.Sub } difference: {
          var (min0, max0) = ValueRange(difference.E0);
          var (min1, max1) = ValueRange(difference.E1);
          return (min0 - max1, max0 - min1);
        }
      case BinaryExpr { ResolvedOp: BinaryExpr.ResolvedOpcode.Mul } product:
        return ValueRange(product.E0).Min >= 0 && ValueRange(product.E1).Min >= 0 ? (BigInteger.Zero, null) : (null, null);
      case UnaryOpExpr {
        ResolvedOp: UnaryOpExpr.ResolvedOpcode.SeqLength or UnaryOpExpr.ResolvedOpcode.SetCard
          or UnaryOpExpr.ResolvedOpcode.MultiSetCard or UnaryOpExpr.ResolvedOpcode.MapCard
      }:
        return (BigInteger.Zero, null);
      case ConversionExpr conversion:
        return TypeRange(conversion.E.Type);
      case IdentifierExpr or MemberSelectExpr or FunctionCallExpr or SeqSelectExpr:
        return TypeRange(expr.Type);
      default:
        return (null, null);
    }
  }

  private static (BigInteger? Min, BigInteger? Max) TypeRange(Type type) {
    BigInteger? min = null, max = null;
    if (!IsInteger(type)) {
      return (null, null);
    }
    var value = new BoundVar(Token.NoToken, "_value", type);
    foreach (var bound in ModuleResolver.DiscoverAllBounds_SingleVar(value, Expression.CreateBoolLiteral(Token.NoToken, true), out _)) {
      if (bound is IntBoundedPool pool) {
        if (pool.LowerBound != null && AsConstant(ExactInInt(pool.LowerBound)) is { } lower && !(lower <= min)) {
          min = lower;
        }
        if (pool.UpperBound != null && AsConstant(ExactInInt(pool.UpperBound)) is { } upper && !(max <= upper - 1)) {
          max = upper - 1;
        }
      }
    }
    return (min, max);
  }

  /// <summary>
  /// Returns whether evaluating "expr" can be moved to where the conjuncts before it need not hold. That is not so for a
  /// division by a variable, an index, a call of a function with a precondition or a constrained parameter, or arithmetic
  /// that can leave the range of its type. The answer is "false" for any other expression that is not known here.
  /// </summary>
  public static bool CannotFail(Expression expr) {
    expr = expr.Resolved;
    return expr switch {
      LiteralExpr or IdentifierExpr or ThisExpr => true,
      MemberSelectExpr { Member: DatatypeDestructor destructor } select =>
        destructor.EnclosingClass is IndDatatypeDecl datatype && destructor.EnclosingCtors.Count == datatype.Ctors.Count &&
        CannotFail(select.Obj),
      MemberSelectExpr { Member: DatatypeDiscriminator } select => CannotFail(select.Obj),
      MemberSelectExpr { Member: SpecialField { SpecialId: SpecialField.ID.Keys or SpecialField.ID.Values or SpecialField.ID.Items or SpecialField.ID.Floor } }
        select => CannotFail(select.Obj),
      MemberSelectExpr { Member: SpecialField } select => select.Obj.Type.IsArrayType && IsDefinedReceiver(select.Obj),
      MemberSelectExpr { Member: Field { IsStatic: true } } => true,
      MemberSelectExpr { Member: Field } select => IsDefinedReceiver(select.Obj),
      UnaryOpExpr {
        ResolvedOp: UnaryOpExpr.ResolvedOpcode.SeqLength or UnaryOpExpr.ResolvedOpcode.SetCard
          or UnaryOpExpr.ResolvedOpcode.MultiSetCard or UnaryOpExpr.ResolvedOpcode.MapCard or UnaryOpExpr.ResolvedOpcode.BoolNot
      } unary => CannotFail(unary.E),
      ConversionExpr conversion => conversion.Type.IsIntegerType &&
        (IsInteger(conversion.E.Type) || conversion.E.Type.IsBitVectorType) && CannotFail(conversion.E),
      BinaryExpr { ResolvedOp: BinaryExpr.ResolvedOpcode.Add or BinaryExpr.ResolvedOpcode.Sub or BinaryExpr.ResolvedOpcode.Mul } binary =>
        (binary.Type.IsIntegerType || binary.Type.IsRealType || binary.Type.IsBitVectorType) && CannotFail(binary.E0) && CannotFail(binary.E1),
      BinaryExpr { ResolvedOp: BinaryExpr.ResolvedOpcode.Div or BinaryExpr.ResolvedOpcode.Mod } binary =>
        IsInteger(binary.Type) && AsConstant(ExactInInt(binary.E1)) is { Sign: > 0 } && CannotFail(binary.E0),
      BinaryExpr binary => IsTotal(binary.ResolvedOp) && CannotFail(binary.E0) && CannotFail(binary.E1),
      SetDisplayExpr or MultiSetDisplayExpr or SeqDisplayExpr => expr.SubExpressions.All(CannotFail),
      MultiSetFormingExpr forming => CannotFail(forming.E),
      DatatypeValue value => value.Arguments.All(CannotFail),
      ApplyExpr apply => apply.Function.Type.NormalizeExpandKeepConstraints() is UserDefinedType arrow &&
        ArrowType.IsTotalArrowTypeName(arrow.Name) && CannotFail(apply.Function) &&
        arrow.AsArrowType.Args.Zip(apply.Args).All(pair => CannotFail(pair.Second) && pair.Second.Type.Equals(pair.First, true)),
      FunctionCallExpr call => IsTotal(call.Function) && (call.Function.IsStatic || IsDefinedReceiver(call.Receiver)) &&
        call.Function.Ins.Zip(call.Args).All(pair => CannotFail(pair.Second) &&
          pair.Second.Type.Equals(pair.First.Type.Subst(call.GetTypeArgumentSubstitutions()), true)),
      _ => false
    };
  }

  private static bool IsTotal(BinaryExpr.ResolvedOpcode op) => op is
    BinaryExpr.ResolvedOpcode.Iff or BinaryExpr.ResolvedOpcode.Imp or BinaryExpr.ResolvedOpcode.And or BinaryExpr.ResolvedOpcode.Or
    or BinaryExpr.ResolvedOpcode.EqCommon or BinaryExpr.ResolvedOpcode.NeqCommon
    or BinaryExpr.ResolvedOpcode.Lt or BinaryExpr.ResolvedOpcode.Le or BinaryExpr.ResolvedOpcode.Ge or BinaryExpr.ResolvedOpcode.Gt
    or BinaryExpr.ResolvedOpcode.BitwiseAnd or BinaryExpr.ResolvedOpcode.BitwiseOr or BinaryExpr.ResolvedOpcode.BitwiseXor
    or (>= BinaryExpr.ResolvedOpcode.LtChar and <= BinaryExpr.ResolvedOpcode.MapSubtraction);

  private static bool IsDefinedReceiver(Expression receiver) =>
    CannotFail(receiver) && (!receiver.Type.IsRefType || receiver.Type.IsNonNullRefType || receiver.Resolved is ThisExpr);

  private static bool IsTotal(Function function) =>
    function.Req.Count == 0 && function.Body != null && function.ByMethodBody == null;

  private static bool IsCheap(Expression expr) {
    expr = expr.Resolved;
    return expr switch {
      LiteralExpr or IdentifierExpr or ThisExpr => true,
      MemberSelectExpr { Member: Field and not ConstantField } select => IsCheap(select.Obj),
      ConversionExpr conversion => IsCheap(conversion.E),
      UnaryOpExpr { ResolvedOp: UnaryOpExpr.ResolvedOpcode.SeqLength or UnaryOpExpr.ResolvedOpcode.SetCard } unary => IsCheap(unary.E),
      BinaryExpr { ResolvedOp: BinaryExpr.ResolvedOpcode.Add or BinaryExpr.ResolvedOpcode.Sub } binary =>
        IsCheap(binary.E0) && IsCheap(binary.E1),
      _ => false
    };
  }
}
