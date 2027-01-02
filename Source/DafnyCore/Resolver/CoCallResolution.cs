using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;

namespace Microsoft.Dafny;

class CoCallResolution {
  readonly Function currentFunction;
  readonly bool dealsWithCodatatypes;
  readonly bool extendedNewtypeBases;
  // Accept a recursive call in the contexts that were not recognized as destructive, for migration only.
  readonly bool legacy;
  private bool inAbstemiousArgument;
  public bool HasIntraClusterCallsInDestructiveContexts = false;
  public readonly List<CoCallInfo> FinalCandidates = [];

  public CoCallResolution(Function currentFunction, bool dealsWithCodatatypes, bool extendedNewtypeBases = false, bool legacy = false) {
    Contract.Requires(currentFunction != null);
    this.currentFunction = currentFunction;
    this.dealsWithCodatatypes = dealsWithCodatatypes;
    this.extendedNewtypeBases = extendedNewtypeBases;
    this.legacy = legacy;
  }

  /// <summary>
  /// Determines which calls in "expr" can be considered to be co-calls, which co-constructor
  /// invocations host such co-calls, and which destructor operations are not allowed.
  /// Also records whether or not there are any intra-cluster calls in a destructive context.
  /// Assumes "expr" to have been successfully resolved.
  /// </summary>
  public void CheckCoCalls(Expression expr) {
    Contract.Requires(expr != null);
    CheckCoCalls(expr, 0, null, FinalCandidates);
  }

  public struct CoCallInfo {
    public readonly FunctionCallExpr CandidateCall;
    public readonly DatatypeValue EnclosingCoConstructor;
    public CoCallInfo(FunctionCallExpr candidateCall, DatatypeValue enclosingCoConstructor) {
      Contract.Requires(candidateCall != null);
      Contract.Requires(enclosingCoConstructor != null);
      CandidateCall = candidateCall;
      EnclosingCoConstructor = enclosingCoConstructor;
    }
  }

  /// <summary>
  /// Recursively goes through the entire "expr".  Every call within the same recursive cluster is a potential
  /// co-call.  If the call is determined not to be a co-recursive call, then its .CoCall field is filled in;
  /// if the situation deals with co-datatypes, then one of the NoBecause... values is chosen (rather
  /// than just No), so that any error message that may later be produced when trying to prove termination of the
  /// recursive call can include a note pointing out that the call was not selected to be a co-call.
  /// If the call looks like it is guarded, then it is added to the list "coCandicates", so that a later analysis
  /// can either set all of those .CoCall fields to Yes or to NoBecauseRecursiveCallsInDestructiveContext, depending
  /// on other intra-cluster calls.
  /// The "destructionLevel" indicates how many pending co-destructors the context has.  It may be infinity (int.MaxValue)
  /// if the enclosing context has no easy way of controlling the uses of "expr" (for example, if the enclosing context
  /// passes "expr" to a function or binds "expr" to a variable).  It is never negative -- excess co-constructors are
  /// not considered an asset, and any immediately enclosing co-constructor is passed in as a non-null "coContext" anyway.
  /// "coContext" is non-null if the immediate context is a co-constructor.
  /// </summary>
  void CheckCoCalls(Expression expr, int destructionLevel, DatatypeValue coContext, List<CoCallInfo> coCandidates, Function functionYouMayWishWereAbstemious = null) {
    Contract.Requires(expr != null);

    Contract.Requires(0 <= destructionLevel);
    Contract.Requires(coCandidates != null);
    expr = expr.Resolved;
    if (expr is ConversionExpr conversion &&
        NewtypeOperationView.IsCoDatatypeIdentityConversion(conversion, extendedNewtypeBases)) {
      CheckCoCalls(conversion.E, destructionLevel, coContext, coCandidates, functionYouMayWishWereAbstemious);
      return;
    }
    if (expr is ConversionExpr refiningConversion &&
        NewtypeOperationView.IsCoDatatypeRefiningConversion(refiningConversion, extendedNewtypeBases)) {
      // A destination predicate may observe arbitrarily deeply. Infinity also
      // prevents a constructor nested inside the cast from recreating a guard.
      CheckCoCalls(refiningConversion.E, int.MaxValue, null, coCandidates);
      return;
    }
    if (expr is DatatypeValue) {
      var e = (DatatypeValue)expr;
      if (e.Ctor.EnclosingDatatype is CoDatatypeDecl) {
        int dl = destructionLevel == int.MaxValue ? int.MaxValue : destructionLevel == 0 ? 0 : destructionLevel - 1;
        foreach (var arg in e.Arguments) {
          CheckCoCalls(arg, dl, e, coCandidates);
        }
        return;
      }
    } else if (expr is MemberSelectExpr) {
      var e = (MemberSelectExpr)expr;
      if (!legacy && e.Member is not (DatatypeDestructor or DatatypeDiscriminator) && MayContainCodata(e.Obj.Type)) {
        // The value of any other member, like a constant, is computed from the object, and the computation may
        // destruct the object indefinitely.
        CheckCoCalls(e.Obj, int.MaxValue, null, coCandidates);
        return;
      }
      if (e.Member.EnclosingClass is CoDatatypeDecl) {
        int dl = destructionLevel == int.MaxValue ? int.MaxValue : destructionLevel + 1;
        CheckCoCalls(e.Obj, dl, coContext, coCandidates);
        return;
      }
    } else if (expr is BinaryExpr) {
      var e = (BinaryExpr)expr;
      if (e.ResolvedOp == BinaryExpr.ResolvedOpcode.EqCommon || e.ResolvedOp == BinaryExpr.ResolvedOpcode.NeqCommon) {
        // Equality and disequality (for any type that may contain a co-datatype) are as destructive as can be--in essence,
        // they destruct the values indefinitely--so don't allow any co-recursive calls in the operands.
        CheckCoCalls(e.E0, int.MaxValue, null, coCandidates);
        CheckCoCalls(e.E1, int.MaxValue, null, coCandidates);
        return;
      }
    } else if (expr is TernaryExpr) {
      var e = (TernaryExpr)expr;
      if (e.Op == TernaryExpr.Opcode.PrefixEqOp || e.Op == TernaryExpr.Opcode.PrefixNeqOp) {
        // Prefix equality and disequality (for any type that may contain a co-datatype) are destructive.
        CheckCoCalls(e.E0, int.MaxValue, null, coCandidates);
        CheckCoCalls(e.E1, int.MaxValue, null, coCandidates);
        CheckCoCalls(e.E2, int.MaxValue, null, coCandidates);
        return;
      }
    } else if (expr is NestedMatchExpr) {
      var e = (NestedMatchExpr)expr;
      if (extendedNewtypeBases || !legacy) {
        // Matching a codata source is destructive. Do not first record a source
        // call as guarded and later overwrite it while traversing it again.
        CheckCoCalls(e.Source, int.MaxValue, null, coCandidates);
        foreach (var kase in e.Cases) {
          CheckCoCalls(kase.Body, destructionLevel, coContext, coCandidates);
        }
        return;
      }
      foreach (var child in e.SubExpressions) {
        CheckCoCalls(child, destructionLevel, coContext, coCandidates);
      }
    } else if (expr is MatchExpr) {
      var e = (MatchExpr)expr;
      CheckCoCalls(e.Source, int.MaxValue, null, coCandidates);
      foreach (var kase in e.Cases) {
        CheckCoCalls(kase.Body, destructionLevel, coContext, coCandidates);
      }
      return;
    } else if (expr is ITEExpr) {
      var e = (ITEExpr)expr;
      CheckCoCalls(e.Test, int.MaxValue, null, coCandidates);
      CheckCoCalls(e.Thn, destructionLevel, coContext, coCandidates);
      CheckCoCalls(e.Els, destructionLevel, coContext, coCandidates);
      return;
    } else if (expr is FunctionCallExpr) {
      var e = (FunctionCallExpr)expr;
      // First, consider the arguments of the call, making sure that they do not include calls within the recursive cluster,
      // unless the callee is abstemious.
      var abstemious = true;
      if (!Attributes.ContainsBool(e.Function.Attributes, "abstemious", ref abstemious)) {
        abstemious = false;
      }
      if (!legacy && !e.Function.IsStatic) {
        CheckCoCalls(e.Receiver, MayContainCodata(e.Receiver.Type) ? int.MaxValue : 0, null, coCandidates);
      }
      Contract.Assert(e.Args.Count == e.Function.Ins.Count);
      for (var i = 0; i < e.Args.Count; i++) {
        var arg = e.Args[i];
        if (!NewtypeOperationView.IsCoDatatype(e.Function.Ins[i].Type, extendedNewtypeBases)) {
          CheckCoCalls(arg, int.MaxValue, null, coCandidates);
        } else if (abstemious) {
          // The check of a function that is declared abstemious is not complete: the function may pass its argument to
          // other functions, and an override of it may destruct the argument. For a co-recursive call in the
          // argument, the verifier checks that the result of the call is known to be a value of its type. For any
          // other call of the cluster there is no such check, so that call is taken to be destructed indefinitely.
          var enclosingInAbstemiousArgument = inAbstemiousArgument;
          inAbstemiousArgument = true;
          CheckCoCalls(arg, 0, coContext, coCandidates);
          inAbstemiousArgument = enclosingInAbstemiousArgument;
        } else {
          // don't you wish the callee were abstemious
          CheckCoCalls(arg, int.MaxValue, null, coCandidates, e.Function);
        }
      }
      // Second, investigate the possibility that this call itself may be a candidate co-call
      if (e.Name != "requires" && ModuleDefinition.InSameSCC(currentFunction, e.Function)) {
        // This call goes to another function in the same recursive cluster
        var isCandidate = false;
        if (destructionLevel != 0 && GuaranteedCoCtors(e.Function, extendedNewtypeBases) <= destructionLevel) {
          // a potentially destructive context
          HasIntraClusterCallsInDestructiveContexts = true;  // this says we found an intra-cluster call unsuitable for recursion, if there were any co-recursive calls
          if (!dealsWithCodatatypes) {
            e.CoCall = FunctionCallExpr.CoCallResolution.No;
          } else {
            e.CoCall = FunctionCallExpr.CoCallResolution.NoBecauseRecursiveCallsAreNotAllowedInThisContext;
            if (functionYouMayWishWereAbstemious != null) {
              e.CoCallHint = string.Format("perhaps try declaring function '{0}' with '{{:abstemious}}'", functionYouMayWishWereAbstemious.Name);
            }
          }
        } else if (coContext == null) {
          // no immediately enclosing co-constructor
          if (!dealsWithCodatatypes) {
            e.CoCall = FunctionCallExpr.CoCallResolution.No;
          } else {
            e.CoCall = FunctionCallExpr.CoCallResolution.NoBecauseIsNotGuarded;
          }
        } else if (e.Function.Reads.Expressions.Count != 0 || (!legacy && EvaluationReadsHeap)) {
          // this call is disqualified from being a co-call, because of side effects
          if (!dealsWithCodatatypes) {
            e.CoCall = FunctionCallExpr.CoCallResolution.No;
          } else {
            e.CoCall = FunctionCallExpr.CoCallResolution.NoBecauseFunctionHasSideEffects;
          }
        } else if (e.Function.Ens.Count != 0) {
          // this call is disqualified from being a co-call, because it has a postcondition
          // (a postcondition could be allowed, as long as it does not get to be used with
          // co-recursive calls, because that could be unsound; for example, consider
          // "ensures false")
          if (!dealsWithCodatatypes) {
            e.CoCall = FunctionCallExpr.CoCallResolution.No;
          } else {
            e.CoCall = FunctionCallExpr.CoCallResolution.NoBecauseFunctionHasPostcondition;
          }
        } else if (NewtypeOperationView.HasConstrainedCoDatatypeResult(e.Type, extendedNewtypeBases)) {
          e.CoCall = FunctionCallExpr.CoCallResolution.NoBecauseFunctionHasConstrainedReturnType;
        } else {
          // e.CoCall is not filled in here, but will be filled in when the list of candidates are processed
          coCandidates.Add(new CoCallInfo(e, coContext));
          isCandidate = true;
        }
        if (!legacy && inAbstemiousArgument && !isCandidate) {
          HasIntraClusterCallsInDestructiveContexts = true;
        }
      }
      return;
    } else if (expr is LambdaExpr) {
      var e = (LambdaExpr)expr;
      CheckCoCalls(e.Term, destructionLevel, coContext, coCandidates);
      if (e.Range != null) {
        CheckCoCalls(e.Range, int.MaxValue, null, coCandidates);
      }
      foreach (var read in e.Reads.Expressions) {
        CheckCoCalls(read.E, int.MaxValue, null, coCandidates);
      }
      return;
    } else if (expr is MapComprehension) {
      var e = (MapComprehension)expr;
      foreach (var ee in Attributes.SubExpressions(e.Attributes)) {
        CheckCoCalls(ee, int.MaxValue, null, coCandidates);
      }
      if (e.Range != null) {
        CheckCoCalls(e.Range, int.MaxValue, null, coCandidates);
      }
      // allow co-calls in the term
      if (e.TermLeft != null) {
        CheckCoCalls(e.TermLeft, destructionLevel, coContext, coCandidates);
      }
      CheckCoCalls(e.Term, destructionLevel, coContext, coCandidates);
      return;
    } else if (expr is OldExpr) {
      var e = (OldExpr)expr;
      // here, "coContext" is passed along (the use of "old" says this must be ghost code, so the compiler does not need to handle this case)
      CheckCoCalls(e.Expr, destructionLevel, coContext, coCandidates);
      return;
    } else if (expr is LetExpr) {
      var e = (LetExpr)expr;
      foreach (var rhs in e.RHSs) {
        CheckCoCalls(rhs, int.MaxValue, null, coCandidates);
      }
      CheckCoCalls(e.Body, destructionLevel, coContext, coCandidates);
      return;
    } else if (expr is ApplyExpr) {
      var e = (ApplyExpr)expr;
      CheckCoCalls(e.Function, int.MaxValue, null, coCandidates);
      foreach (var ee in e.Args) {
        // the applied function may destruct its arguments
        CheckCoCalls(ee, !legacy && MayContainCodata(ee.Type) ? int.MaxValue : destructionLevel, null, coCandidates);
      }
      return;
    }

    // Default handling:
    foreach (var ee in expr.SubExpressions) {
      var level = !legacy && IsDestructedBy(ee, expr) ? int.MaxValue : destructionLevel;
      CheckCoCalls(ee, level, null, coCandidates);
    }
  }

  /// <summary>
  /// The compiled code evaluates the arguments of a co-constructor that hosts a co-recursive call when they are first
  /// used. By then, the heap that "currentFunction" reads may have changed.
  /// </summary>
  private bool EvaluationReadsHeap =>
    currentFunction.Reads.Expressions.Count != 0 && (!currentFunction.IsGhost || currentFunction.ByMethodBody != null);

  /// <summary>
  /// Returns "true" if the value of "expr" may depend on all of "operand", a subexpression of "expr" that is not
  /// treated separately in CheckCoCalls. It doesn't if "expr" just stores "operand" in its value or selects a part of it.
  /// For example, whether a set contains a codatatype value depends on all of that value.
  /// </summary>
  private bool IsDestructedBy(Expression operand, Expression expr) {
    if (operand.Type == null || !MayContainCodata(operand.Type)) {
      return false;
    }
    switch (expr) {
      case DatatypeValue or MemberSelectExpr or DisplayExpression or SetComprehension or SeqConstructionExpr or
        MapDisplayExpr or MultiSetFormingExpr or StmtExpr or ParensExpression or ConversionExpr:
        return false;
      case SeqSelectExpr select:
        return select.Seq.Type.NormalizeToAncestorType().AsSeqType == null;
      case SeqUpdateExpr update:
        return operand != update.Value && update.Seq.Type.NormalizeToAncestorType().AsSeqType == null;
      case UnaryOpExpr unary:
        return unary.ResolvedOp != UnaryOpExpr.ResolvedOpcode.SeqLength;
      case BinaryExpr binary:
        return binary.ResolvedOp is not (BinaryExpr.ResolvedOpcode.Concat or BinaryExpr.ResolvedOpcode.Union or
          BinaryExpr.ResolvedOpcode.MultiSetUnion);
      default:
        return true;
    }
  }

  private static bool MayContainCodata(Type type) {
    return MayContainCodata(type, []);
  }

  private static bool MayContainCodata(Type type, HashSet<TopLevelDecl> visited) {
    type = type.NormalizeToAncestorType();
    if (type.IsRefType || type.IsBoolType || type.IsCharType || type.IsNumericBased() || type.IsBitVectorType ||
        type.IsBigOrdinalType) {
      return false;
    }
    if (type is CollectionType) {
      return type.TypeArgs.Any(argument => MayContainCodata(argument, visited));
    }
    if (type.AsIndDatatype is { } datatype) {
      if (type.TypeArgs.Any(argument => MayContainCodata(argument, visited))) {
        return true;
      }
      return visited.Add(datatype) && datatype.Ctors.Any(ctor => ctor.Formals.Any(formal =>
        // the type arguments have been considered above
        formal.Type.NormalizeExpand().AsTypeParameter is not { } parameter || !datatype.TypeArgs.Contains(parameter)
          ? MayContainCodata(formal.Type, visited)
          : false));
    }
    // a codatatype, or a type whose values are not known here
    return true;
  }

  public static int GuaranteedCoCtors(Function function, bool extendedNewtypeBases = false) {
    Contract.Requires(function != null);
    return function.Body != null ? GuaranteedCoCtorsAux(function.Body, extendedNewtypeBases) : 0;
  }

  private static int GuaranteedCoCtorsAux(Expression expr, bool extendedNewtypeBases) {
    Contract.Requires(expr != null);
    expr = expr.Resolved;
    if (expr is ConversionExpr conversion &&
        NewtypeOperationView.IsCoDatatypeIdentityConversion(conversion, extendedNewtypeBases)) {
      return GuaranteedCoCtorsAux(conversion.E, extendedNewtypeBases);
    }
    if (expr is DatatypeValue) {
      var e = (DatatypeValue)expr;
      if (e.Ctor.EnclosingDatatype is CoDatatypeDecl) {
        var minOfArgs = int.MaxValue;  // int.MaxValue means: not yet encountered a formal whose type is a co-datatype
        Contract.Assert(e.Arguments.Count == e.Ctor.Formals.Count);
        for (var i = 0; i < e.Arguments.Count; i++) {
          if (NewtypeOperationView.IsCoDatatype(e.Ctor.Formals[i].Type, extendedNewtypeBases)) {
            var n = GuaranteedCoCtorsAux(e.Arguments[i], extendedNewtypeBases);
            minOfArgs = Math.Min(minOfArgs, n);
          }
        }
        return minOfArgs == int.MaxValue ? 1 : 1 + minOfArgs;
      }
    } else if (expr is ITEExpr) {
      var e = (ITEExpr)expr;
      var thn = GuaranteedCoCtorsAux(e.Thn, extendedNewtypeBases);
      var els = GuaranteedCoCtorsAux(e.Els, extendedNewtypeBases);
      return thn < els ? thn : els;
    } else if (expr is NestedMatchExpr nestedMatchExpr) {
      var childValues = nestedMatchExpr.Cases.Select(child => GuaranteedCoCtorsAux(child.Body, extendedNewtypeBases)).ToList();
      return childValues.Any() ? childValues.Min() : 0;
    } else if (expr is MatchExpr) {
      var e = (MatchExpr)expr;
      var min = int.MaxValue;
      foreach (var kase in e.Cases) {
        var n = GuaranteedCoCtorsAux(kase.Body, extendedNewtypeBases);
        min = Math.Min(min, n);
      }
      return min == int.MaxValue ? 0 : min;
    } else if (expr is LetExpr) {
      var e = (LetExpr)expr;
      return GuaranteedCoCtorsAux(e.Body, extendedNewtypeBases);
    } else if (expr is IdentifierExpr) {
      var e = (IdentifierExpr)expr;
      if (NewtypeOperationView.IsCoDatatype(e.Type, extendedNewtypeBases) && e.Var is Formal) {
        // even though this is not a co-constructor, count this as 1, since that's what we would have done if it were, e.g., "Cons(s.head, s.tail)" instead of "s"
        return 1;
      }
    }
    return 0;
  }
}