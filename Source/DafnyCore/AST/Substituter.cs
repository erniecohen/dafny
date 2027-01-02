using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;
using JetBrains.Annotations;

namespace Microsoft.Dafny {
  /// <summary>
  /// The substituter has methods to create an expression from an existing one, where the new one has the indicated
  /// substitutions for "this" (receiverReplacement), variables (substMap), and types (typeMap).
  /// CAUTION:  The result of the substitution is intended for use by TrExpr, not for well-formedness checks.  In
  /// particular, the substituter does not copy parts of an expression that are used only for well-formedness checks.
  /// </summary>
  public class Substituter {
    protected Expression receiverReplacement { get; }
    public Dictionary<IVariable, Expression> substMap { get; }
    public Dictionary<TypeParameter, Type> typeMap { get; }
    // If non-null, the label of the two-state call that is expanded. Its state is the previous one of the substituted expression.
    protected readonly Label oldHeapLabel;
    public bool LegacyLetSuchThatLabels { get; init; } // for migration only: leave the label out of let-such-that expressions
    [CanBeNull] protected readonly SystemModuleManager SystemModuleManager; // if non-null, substitutions into FunctionCallExpr's will be wrapped

    public static readonly Substituter EMPTY = new Substituter(null, new Dictionary<IVariable, Expression>(), new Dictionary<TypeParameter, Type>());

    public Substituter(Expression receiverReplacement, Dictionary<IVariable, Expression> substMap, Dictionary<TypeParameter, Type> typeMap, Label oldHeapLabel = null, SystemModuleManager systemModuleManager = null) {
      Contract.Requires(substMap != null);
      Contract.Requires(typeMap != null);
      this.receiverReplacement = receiverReplacement;
      this.substMap = substMap;
      this.typeMap = typeMap;
      this.oldHeapLabel = oldHeapLabel;
      this.SystemModuleManager = systemModuleManager;
    }

    /// <summary>
    /// Substitute in the receiver of a member selection or call.  A receiver "this" is not converted to the trait (see
    /// TraitTypeOfThis): the translation of the selection makes the conversion that the selected member needs.
    /// The "this" in the reads clauses of the built-in members of arrow types has no type, so it does not count as resolved.
    /// </summary>
    protected virtual Expression SubstituteReceiver(Expression receiver) {
      return receiverReplacement != null && receiver.WasResolved() && receiver.Resolved is ThisExpr thisExpr
        ? ReplaceThis(thisExpr)
        : Substitute(receiver);
    }

    /// <summary>
    /// Substitute in a component of a decreases clause.  As a component of its own, "this" is not converted to the trait
    /// (see TraitTypeOfThis): it is compared with the "this" of the caller or of the implementation, and the conversion
    /// would only make the two incomparable, since a value of a newtype is ordered as its base type, and a trait value by
    /// its rank.  It is not needed: a component of the one order never decreases to a component of the other, and the
    /// trait value and the value it was made from determine each other.  "this by O" is not such a component: Substitute
    /// keeps its order, and the elements of an order are never trait values, so there is nothing to convert.
    /// </summary>
    public Expression SubstituteDecreases(Expression component) {
      return DecreasesByExpr.OrderOf(component) == null ? SubstituteReceiver(component) : Substitute(component);
    }

    private Expression ReplaceThis(Expression thisExpr) {
      return new ParensExpression(thisExpr.Origin, receiverReplacement) {
        ResolvedExpression = receiverReplacement,
        Type = receiverReplacement.Type
      };
    }

    /// <summary>
    /// If "thisExpr" is the "this" of a trait and is replaced by a value whose representation is not that of a trait
    /// value, the trait type to convert the replacement to; otherwise null.
    /// A trait value records which newtype it was converted from, so in the body or the contract of a member of the trait,
    /// "this is N" must be evaluated on that value, not on the replacement, whose representation a newtype shares with its
    /// base type and with other newtypes.  See https://github.com/erniecohen/dafny/issues/991 and
    /// https://github.com/erniecohen/dafny/issues/1013.
    /// </summary>
    private Type TraitTypeOfThis(Expression thisExpr) {
      if (thisExpr.Type?.NormalizeExpand() is not UserDefinedType { ResolvedClass: TraitDecl { ValuesRecordNewtype: true } trait }) {
        return null;
      }
      var type = receiverReplacement.Type?.NormalizeExpand() as UserDefinedType;
      if (type is not { ResolvedClass: NewtypeDecl or DatatypeDecl }) {
        return null;
      }
      // The type arguments come from the replacement, since not every caller gives those of the trait in "typeMap".
      // A newtype that does not extend the trait inherits the member from a base type that does.
      while (!((TopLevelDeclWithMembers)type.ResolvedClass).TraitAncestors().Contains(trait)) {
        if (type.ResolvedClass is not NewtypeDecl newtype ||
            newtype.ConcreteBaseType(type.TypeArgs).NormalizeExpand() is not UserDefinedType { ResolvedClass: TopLevelDeclWithMembers } baseType) {
          return thisExpr.Type.Subst(typeMap);
        }
        type = baseType;
      }
      return type.AsParentType(trait);
    }

    public virtual Expression Substitute(Expression expr) {
      Contract.Requires(expr != null);
      Contract.Ensures(Contract.Result<Expression>() != null);

      Expression newExpr = null;  // set to non-null value only if substitution has any effect; if non-null, the .Type of newExpr will be filled in at end

      if (expr is StaticReceiverExpr) {
        var e = (StaticReceiverExpr)expr;
        var ty = e.Type.Subst(typeMap);
        // The discarded receiver object may mention bound variables, and the verifier checks its well-formedness.
        return new StaticReceiverExpr(e.Origin, ty, e.IsImplicit) {
          Type = ty,
          ObjectToDiscard = e.ObjectToDiscard == null ? null : Substitute(e.ObjectToDiscard),
          ContainerExpression = e.ContainerExpression
        };
      } else if (expr is LiteralExpr literalExpr) {
        if (literalExpr.Value == null) {
          var ty = literalExpr.Type.Subst(typeMap);
          if (ty != literalExpr.Type) {
            return new LiteralExpr(literalExpr.Origin) { Type = ty };
          }
        } else {
          // nothing to substitute
        }
      } else if (expr is BoogieGenerator.BoogieWrapper) {
        var e = (BoogieGenerator.BoogieWrapper)expr;
        var ty = e.Type.Subst(typeMap);
        if (ty != e.Type) {
          return new BoogieGenerator.BoogieWrapper(e.Expr, ty);
        }
      } else if (expr is WildcardExpr) {
        // nothing to substitute
      } else if (expr is ThisExpr) {
        if (receiverReplacement == null) {
          return expr;
        }
        var replacement = ReplaceThis(expr);
        return TraitTypeOfThis(expr) is { } traitType
          ? new ConversionExpr(expr.Origin, replacement, traitType) { Type = traitType }
          : replacement;
      } else if (expr is IdentifierExpr) {
        IdentifierExpr e = (IdentifierExpr)expr;
        if (substMap.TryGetValue(e.Var, out var substExpr)) {
          var substIdExpr = substExpr as IdentifierExpr;
          Expression substExprFinal;
          if (substIdExpr != null) {
            // clone it, using the source location of the original
            substExprFinal = new IdentifierExpr(expr.Origin, substIdExpr.Var);
          } else {
            if (substExpr.Origin != e.Origin) {
              var substExprParens = new ParensExpression(expr.Origin, substExpr);
              substExprParens.Type = substExpr.Type;
              substExprParens.ResolvedExpression = substExpr;
              substExprFinal = substExprParens;
            } else {
              substExprFinal = substExpr;
            }
          }

          return Cce.NonNull(substExprFinal);
        }
      } else if (expr is DisplayExpression) {
        DisplayExpression e = (DisplayExpression)expr;
        List<Expression> newElements = SubstituteExprList(e.Elements);
        if (newElements != e.Elements || e.Type.Subst(typeMap) != e.Type) {
          if (expr is SetDisplayExpr) {
            newExpr = new SetDisplayExpr(expr.Origin, ((SetDisplayExpr)expr).Finite, newElements);
          } else if (expr is MultiSetDisplayExpr) {
            newExpr = new MultiSetDisplayExpr(expr.Origin, newElements);
          } else {
            newExpr = new SeqDisplayExpr(expr.Origin, newElements);
          }
        }
      } else if (expr is MapDisplayExpr) {
        var e = (MapDisplayExpr)expr;
        var elmts = new List<MapDisplayEntry>();
        var anyChanges = false;
        foreach (var ep in e.Elements) {
          var a = Substitute(ep.A);
          var b = Substitute(ep.B);
          elmts.Add(new MapDisplayEntry(a, b));
          if (a != ep.A || b != ep.B) {
            anyChanges = true;
          }
        }
        var ty = e.Type.Subst(typeMap);
        if (anyChanges || ty != e.Type) {
          newExpr = new MapDisplayExpr(expr.Origin, e.Finite, elmts);
        }
      } else if (expr is MemberSelectExpr) {
        var mse = (MemberSelectExpr)expr;
        var newObj = SubstituteReceiver(mse.Obj);
        var newTypeApplicationAtEnclosingClass = SubstituteTypeList(mse.TypeApplicationAtEnclosingClass);
        var newTypeApplicationJustMember = SubstituteTypeList(mse.TypeApplicationJustMember);
        if (newObj != mse.Obj ||
            newTypeApplicationAtEnclosingClass != mse.TypeApplicationAtEnclosingClass ||
            newTypeApplicationJustMember != mse.TypeApplicationJustMember) {
          var fseNew = new MemberSelectExpr(mse.Origin, newObj, mse.MemberNameNode) {
            Member = mse.Member,
            TypeApplicationAtEnclosingClass = newTypeApplicationAtEnclosingClass,
            TypeApplicationJustMember = newTypeApplicationJustMember,
            AtLabel = mse.AtLabel ?? oldHeapLabel
          };
          newExpr = fseNew;
        }
      } else if (expr is SeqSelectExpr) {
        SeqSelectExpr sse = (SeqSelectExpr)expr;
        Expression seq = Substitute(sse.Seq);
        Expression e0 = sse.E0 == null ? null : Substitute(sse.E0);
        Expression e1 = sse.E1 == null ? null : Substitute(sse.E1);
        if (seq != sse.Seq || e0 != sse.E0 || e1 != sse.E1) {
          newExpr = new SeqSelectExpr(sse.Origin, sse.SelectOne, seq, e0, e1, sse.CloseParen);
        }

      } else if (expr is SeqUpdateExpr) {
        var sse = (SeqUpdateExpr)expr;
        Expression seq = Substitute(sse.Seq);
        Expression index = Substitute(sse.Index);
        Expression val = Substitute(sse.Value);
        if (seq != sse.Seq || index != sse.Index || val != sse.Value) {
          newExpr = new SeqUpdateExpr(sse.Origin, seq, index, val);
        }
      } else if (expr is MultiSelectExpr) {
        MultiSelectExpr mse = (MultiSelectExpr)expr;
        Expression array = Substitute(mse.Array);
        List<Expression> newArgs = SubstituteExprList(mse.Indices);
        if (array != mse.Array || newArgs != mse.Indices) {
          newExpr = new MultiSelectExpr(mse.Origin, array, newArgs);
        }

      } else if (expr is FunctionCallExpr) {
        var e = (FunctionCallExpr)expr;
        Expression receiver = SubstituteReceiver(e.Receiver);
        List<Expression> newArgs = SubstituteExprList(e.Args);
        var newTypeApplicationAtEnclosingClass = SubstituteTypeList(e.TypeApplication_AtEnclosingClass);
        var newTypeApplicationJustFunction = SubstituteTypeList(e.TypeApplication_JustFunction);
        if (receiver != e.Receiver || newArgs != e.Args ||
            newTypeApplicationAtEnclosingClass != e.TypeApplication_AtEnclosingClass ||
            newTypeApplicationJustFunction != e.TypeApplication_JustFunction) {
          var newFce = new FunctionCallExpr(expr.Origin, e.NameNode, receiver, e.OpenParen, e.CloseParen, newArgs, e.AtLabel ?? oldHeapLabel) {
            IsOperatorCall = e.IsOperatorCall,
            Function = e.Function, // resolve on the fly (and set newFce.Type below, at end)
            CoCall = e.CoCall, // also copy the co-call status
            CoCallHint = e.CoCallHint, // and any co-call hint
            TypeApplication_AtEnclosingClass = newTypeApplicationAtEnclosingClass,
            TypeApplication_JustFunction = newTypeApplicationJustFunction,
            IsByMethodCall = e.IsByMethodCall
          };
          if (SystemModuleManager == null) {
            newExpr = newFce;
          } else {
            newFce.Type = expr.Type.Subst(typeMap);
            newExpr = Expression.WrapResolvedCall(newFce, SystemModuleManager);
          }
        }

      } else if (expr is LemmaResultExpr lemmaResultExpr) {
        var receiver = SubstituteReceiver(lemmaResultExpr.Receiver);
        var newArgs = SubstituteExprList(lemmaResultExpr.Args);
        var newTypeApplicationAtEnclosingClass = SubstituteTypeList(lemmaResultExpr.TypeApplicationAtEnclosingClass);
        var newTypeApplicationJustMember = SubstituteTypeList(lemmaResultExpr.TypeApplicationJustMember);
        if (receiver != lemmaResultExpr.Receiver || newArgs != lemmaResultExpr.Args ||
            newTypeApplicationAtEnclosingClass != lemmaResultExpr.TypeApplicationAtEnclosingClass ||
            newTypeApplicationJustMember != lemmaResultExpr.TypeApplicationJustMember) {
          newExpr = new LemmaResultExpr(expr.Origin, lemmaResultExpr.Lemma, receiver, newArgs, lemmaResultExpr.OutIndex,
            newTypeApplicationAtEnclosingClass, newTypeApplicationJustMember);
        }

      } else if (expr is ApplyExpr) {
        ApplyExpr e = (ApplyExpr)expr;
        Expression fn = Substitute(e.Function);
        List<Expression> args = SubstituteExprList(e.Args);
        newExpr = new ApplyExpr(e.Origin, fn, args, e.CloseParen);

      } else if (expr is DatatypeValue) {
        var dtv = (DatatypeValue)expr;
        var newArguments = SubstituteExprList(dtv.Bindings.Arguments); // substitute into the expressions, but drop any binding names (since those are no longer needed)
        var newTypeArgs = SubstituteTypeList(dtv.InferredTypeArgs);
        if (newArguments != dtv.Bindings.Arguments || newTypeArgs != dtv.InferredTypeArgs) {
          var newDtv = new DatatypeValue(dtv.Origin, dtv.DatatypeName, dtv.MemberName, newArguments) {
            Ctor = dtv.Ctor,
            InferredTypeArgs = newTypeArgs
          };
          newExpr = newDtv;
        }

      } else if (expr is OldExpr) {
        var e = (OldExpr)expr;
        // Note, it is up to the caller to avoid variable capture.  In most cases, this is not a
        // problem, since variables have unique declarations.  However, it is an issue if the substitution
        // takes place inside an OldExpr.  In those cases (see LetExpr), the caller can use a
        // BoogieWrapper before calling Substitute.
        Expression se = Substitute(e.Expr);
        if (se != e.Expr) {
          newExpr = new OldExpr(expr.Origin, se, e.At) {
            AtLabel = e.AtLabel ?? oldHeapLabel,
            Useless = e.Useless
          };
        }
      } else if (expr is UnchangedExpr) {
        var e = (UnchangedExpr)expr;
        var fr = new List<FrameExpression>();
        var anythingChanged = false;
        foreach (var fe in e.Frame) {
          var fefe = SubstFrameExpr(fe);
          if (fefe != fe) {
            anythingChanged = true;
          }
          fr.Add(fefe);
        }
        if (anythingChanged) {
          newExpr = new UnchangedExpr(e.Origin, fr, e.At) { AtLabel = e.AtLabel ?? oldHeapLabel };
        }
      } else if (expr is SeqConstructionExpr) {
        var e = (SeqConstructionExpr)expr;
        var sn = Substitute(e.N);
        var sinit = Substitute(e.Initializer);
        if (sn != e.N || sinit != e.Initializer) {
          newExpr = new SeqConstructionExpr(expr.Origin, e.ExplicitElementType, sn, sinit);
        }
      } else if (expr is MultiSetFormingExpr) {
        var e = (MultiSetFormingExpr)expr;
        var se = Substitute(e.E);
        if (se != e.E) {
          newExpr = new MultiSetFormingExpr(expr.Origin, se);
        }
      } else if (expr is BoxingCastExpr) {
        var e = (BoxingCastExpr)expr;
        var se = Substitute(e.E);
        var fromType = e.FromType.Subst(typeMap);
        var toType = e.ToType.Subst(typeMap);
        if (se != e.E || fromType != e.FromType || toType != e.ToType) {
          newExpr = new BoxingCastExpr(se, fromType, toType);
        }
      } else if (expr is UnboxingCastExpr unboxingCast) {
        var se = Substitute(unboxingCast.E);
        var fromType = unboxingCast.FromType.Subst(typeMap);
        var toType = unboxingCast.ToType.Subst(typeMap);
        if (se != unboxingCast.E || fromType != unboxingCast.FromType || toType != unboxingCast.ToType) {
          newExpr = new UnboxingCastExpr(se, fromType, toType);
        }
      } else if (expr is UnaryExpr) {
        var e = (UnaryExpr)expr;
        var se = Substitute(e.E);
        if (e is TypeUnaryExpr typeUnaryExpr) {
          var toType = typeUnaryExpr.ToType.Subst(typeMap);
          if (se != e.E || toType != typeUnaryExpr.ToType) {
            if (e is ConversionExpr) {
              var ee = (ConversionExpr)e;
              newExpr = new ConversionExpr(expr.Origin, se, toType) {
                IntegerBitwiseWidth = ee.IntegerBitwiseWidth
              };
            } else if (e is TypeTestExpr) {
              var ee = (TypeTestExpr)e;
              newExpr = new TypeTestExpr(expr.Origin, se, toType) {
                LegacyUncheckedTypeArguments = ee.LegacyUncheckedTypeArguments
              };
            } else {
              Contract.Assert(false); // unexpected UnaryExpr subtype
            }
          }
        } else if (se != e.E) {
          if (e is FreshExpr) {
            var ee = (FreshExpr)e;
            newExpr = new FreshExpr(expr.Origin, se, ee.At) { AtLabel = ee.AtLabel ?? oldHeapLabel };
          } else if (e is UnaryOpExpr) {
            var ee = (UnaryOpExpr)e;
            newExpr = new UnaryOpExpr(expr.Origin, ee.Op, se);
          } else {
            Contract.Assert(false);  // unexpected UnaryExpr subtype
          }
        }

      } else if (expr is BinaryExpr) {
        BinaryExpr e = (BinaryExpr)expr;
        Expression e0 = Substitute(e.E0);
        Expression e1 = Substitute(e.E1);
        if (e0 != e.E0 || e1 != e.E1) {
          BinaryExpr newBin = new BinaryExpr(expr.Origin, e.Op, e0, e1);
          newBin.ResolvedOp = e.ResolvedOp;  // part of what needs to be done to resolve on the fly (newBin.Type is set below, at end)
          newExpr = newBin;
        }

      } else if (expr is TernaryExpr) {
        var e = (TernaryExpr)expr;
        var e0 = Substitute(e.E0);
        var e1 = Substitute(e.E1);
        var e2 = Substitute(e.E2);
        if (e0 != e.E0 || e1 != e.E1 || e2 != e.E2) {
          newExpr = new TernaryExpr(expr.Origin, e.Op, e0, e1, e2);
        }

      } else if (expr is LetExpr letExpr) {
        newExpr = LetExpr(letExpr);
      } else if (expr is NestedMatchExpr nestedMatchExpr) {
        var src = Substitute(nestedMatchExpr.Source);
        bool anythingChanged = src != nestedMatchExpr.Source;
        var flattened = nestedMatchExpr.Flattened == null ? null : Substitute(nestedMatchExpr.Flattened);
        anythingChanged |= flattened != nestedMatchExpr.Flattened;

        var cases = new List<NestedMatchCaseExpr>();
        foreach (var mc in nestedMatchExpr.Cases) {

          List<IVariable> discoveredBvs = [];
          var pattern = SubstitutePattern(mc.Pat, discoveredBvs);
          if (discoveredBvs.Any(substMap.ContainsKey)) {
            anythingChanged = true;
          }
          var body = Substitute(mc.Body);
          // undo any changes to substMap (could be optimized to do this only if newBoundVars != mc.Arguments)
          foreach (var bv in discoveredBvs) {
            substMap.Remove(bv);
          }
          // Put things together
          if (body != mc.Body) {
            anythingChanged = true;
          }

          var newCaseExpr = new NestedMatchCaseExpr(mc.Origin, pattern, body, mc.Attributes);
          cases.Add(newCaseExpr);
        }
        if (anythingChanged) {
          newExpr = new NestedMatchExpr(expr.Origin, src, cases, nestedMatchExpr.UsesOptionalBraces) {
            Flattened = flattened
          };
        }

      } else if (expr is MatchExpr) {
        var e = (MatchExpr)expr;
        var src = Substitute(e.Source);
        bool anythingChanged = src != e.Source;
        var cases = new List<MatchCaseExpr>();
        foreach (var mc in e.Cases) {
          var newBoundVars = CreateBoundVarSubstitutions(mc.Arguments, false);
          var body = Substitute(mc.Body);
          // undo any changes to substMap (could be optimized to do this only if newBoundVars != mc.Arguments)
          foreach (var bv in mc.Arguments) {
            substMap.Remove(bv);
          }
          // Put things together
          if (newBoundVars != mc.Arguments || body != mc.Body) {
            anythingChanged = true;
          }
          var newCaseExpr = new MatchCaseExpr(mc.Origin, mc.Ctor, mc.FromBoundVar, newBoundVars, body, mc.Attributes);
          newCaseExpr.Ctor = mc.Ctor;  // resolve here
          cases.Add(newCaseExpr);
        }
        if (anythingChanged) {
          var newME = new MatchExpr(expr.Origin, src, cases, e.UsesOptionalBraces);
          newME.MissingCases.AddRange(e.MissingCases);
          newExpr = newME;
        }

      } else if (expr is ComprehensionExpr) {

        newExpr = SubstituteComprehensionExpr((ComprehensionExpr)expr, true);

      } else if (expr is StmtExpr) {
        var e = (StmtExpr)expr;
        newExpr = new StmtExpr(e.Origin, SubstStmt(e.S), Substitute(e.E));

      } else if (expr is ITEExpr) {
        ITEExpr e = (ITEExpr)expr;
        Expression test = Substitute(e.Test);
        Expression thn = Substitute(e.Thn);
        Expression els = Substitute(e.Els);
        if (test != e.Test || thn != e.Thn || els != e.Els) {
          newExpr = new ITEExpr(expr.Origin, e.IsBindingGuard, test, thn, els);
        }
      } else if (expr is DecreasesByExpr decreasesByExpr) {
        // Keep the wrapper, so the termination check still sees the order.  The order is closed,
        // so it needs no substitution.
        Contract.Assert(decreasesByExpr.ResolvedExpression != null);
        var resolvedExpression = Substitute(decreasesByExpr.ResolvedExpression);
        return new DecreasesByExpr(expr.Origin, resolvedExpression, decreasesByExpr.Order) {
          ResolvedExpression = resolvedExpression,
          Type = resolvedExpression.Type
        };

      } else if (expr is ConcreteSyntaxExpression concreteSyntaxExpression) {
        Contract.Assert(concreteSyntaxExpression.ResolvedExpression != null);
        var resolvedExpression = Substitute(concreteSyntaxExpression.ResolvedExpression);
        return new ParensExpression(expr.Origin, resolvedExpression) {
          ResolvedExpression = resolvedExpression,
          Type = resolvedExpression.Type
        };

      } else if (expr is BoogieGenerator.BoogieFunctionCall) {
        var e = (BoogieGenerator.BoogieFunctionCall)expr;
        // the heap at the label takes the place of the old heap
        var labelOldHeap = e.UsesOldHeap && oldHeapLabel != null;
        bool anythingChanged = labelOldHeap;
        var newTyArgs = new List<Type>();
        foreach (var arg in e.TyArgs) {
          var newArg = arg.Subst(typeMap);
          if (newArg != arg) {
            anythingChanged = true;
          }
          newTyArgs.Add(newArg);
        }
        var newArgs = new List<Expression>();
        foreach (var arg in e.Args) {
          var newArg = Substitute(arg);
          if (newArg != arg) {
            anythingChanged = true;
          }
          newArgs.Add(newArg);
        }
        if (anythingChanged) {
          newExpr = new BoogieGenerator.BoogieFunctionCall(e.Origin, e.FunctionName, e.UsesHeap,
            e.UsesOldHeap && !labelOldHeap, labelOldHeap ? [oldHeapLabel, .. e.HeapAtLabels] : e.HeapAtLabels, newArgs, newTyArgs,
            e.DeclaredArgTypes, e.DeclaredResultType);
        }

      } else if (expr is DecreasesToExpr decreasesToExpr) {
        List<Expression> oldExpressionsSubst = SubstituteExprList(decreasesToExpr.OldExpressions.ToList());
        List<Expression> newExpressionsSubst = SubstituteExprList(decreasesToExpr.NewExpressions.ToList());
        newExpr = new DecreasesToExpr(decreasesToExpr.Origin, oldExpressionsSubst, newExpressionsSubst, decreasesToExpr.AllowNoChange) {
          Type = decreasesToExpr.Type
        };

      } else if (expr is FieldLocation fieldLocation) {
        newExpr = null;
      } else if (expr is IndexFieldLocation indexFieldLocation) {
        var exprList = indexFieldLocation.Indices;
        List<Expression> newArgs = SubstituteExprList(exprList);
        var resolvedArrayCopy = Substitute(indexFieldLocation.ResolvedArrayCopy);
        newExpr = new IndexFieldLocation(resolvedArrayCopy, indexFieldLocation.OpenParen, newArgs, indexFieldLocation.CloseParen);
      } else if (expr is LocalsObjectExpression) {
        newExpr = null;
      } else {
        Contract.Assume(false); // unexpected Expression
      }

      if (newExpr == null) {
        return expr;
      } else {
        newExpr.Type = expr.Type.Subst(typeMap);  // resolve on the fly (any additional resolution must be done above)
        return newExpr;
      }
    }

    private Expression LetExpr(LetExpr letExpr) {
      if (letExpr.Exact) {
        var rhss = new List<Expression>();
        bool anythingChanged = false;
        foreach (var rhs in letExpr.RHSs) {
          var r = Substitute(rhs);
          if (r != rhs) {
            anythingChanged = true;
          }

          rhss.Add(r);
        }

        // Note, CreateBoundVarSubstitutions has the side effect of updating the substitution map.
        // For an Exact let expression, this is something that needs to be done after substituting
        // in the RHSs.
        var newCasePatterns = CreateCasePatternSubstitutions(letExpr.LHSs, true);
        if (newCasePatterns != letExpr.LHSs) {
          anythingChanged = true;
        }

        var body = Substitute(letExpr.Body);
        // undo any changes to substMap (could be optimized to do this only if newBoundVars != e.Vars)
        foreach (var bv in letExpr.BoundVars) {
          substMap.Remove(bv);
        }

        // Put things together
        if (anythingChanged || body != letExpr.Body) {
          return new LetExpr(letExpr.Origin, newCasePatterns, rhss, body, letExpr.Exact) {
            // the call that was written does not have the new receiver and arguments
            LemmaBinding = letExpr.LemmaBinding == null ? null : letExpr.LemmaBinding with { Rhs = null }
          };
        }

        return null;
      } else {
        var newLHSs = CreateCasePatternSubstitutions(letExpr.LHSs, true);
        var rhs = Substitute(letExpr.RHSs[0]);
        var body = Substitute(letExpr.Body);
        var newBounds = SubstituteBoundedPoolList(letExpr.Constraint_Bounds);
        // undo any changes to substMap
        foreach (var bv in letExpr.BoundVars) {
          substMap.Remove(bv);
        }

        if (newLHSs == letExpr.LHSs && rhs == letExpr.RHSs[0] && body == letExpr.Body && newBounds == letExpr.Constraint_Bounds) {
          return null;
        }

        // keep copies of the substitution maps so we can reuse them at desugaring time
        var newSubstMap = new Dictionary<IVariable, Expression>(substMap);
        var newTypeMap = new Dictionary<TypeParameter, Type>(typeMap);
        return new BoogieGenerator.SubstLetExpr(letExpr.Origin, newLHSs, [rhs], body, letExpr.Exact, letExpr, newSubstMap, newTypeMap,
          LegacyLetSuchThatLabels ? null : oldHeapLabel, newBounds);
      }
    }

    /// <summary>
    /// This method calls "SubstituteBoundedPool" on each item in the possibly null list. If any of those calls returns a
    /// change from the original, then all of the results are returned in a new list; otherwise, "list" is returned.
    /// </summary>
    public List<BoundedPool>/*?*/ SubstituteBoundedPoolList(List<BoundedPool>/*?*/ list) {
      if (list != null) {
        var newList = list.ConvertAll(SubstituteBoundedPool);
        for (var i = 0; i < list.Count; i++) {
          if (list[i] != newList[i]) {
            return newList;
          }
        }
      }
      return list;
    }

    public BoundedPool SubstituteBoundedPool(BoundedPool bound) {
      var result = SubstituteBoundedPoolExpressions(bound);
      if (result != bound) {
        result.Definedness = bound.Definedness?.Map(Substitute);
      }
      return result;
    }

    private BoundedPool SubstituteBoundedPoolExpressions(BoundedPool bound) {
      if (bound == null) {
        return null;
      } else if (bound is ExactBoundedPool) {
        var b = (ExactBoundedPool)bound;
        return new ExactBoundedPool(Substitute(b.E)) {
          LegacyUncheckedTypeArguments = b.LegacyUncheckedTypeArguments
        };
      } else if (bound is BoolBoundedPool) {
        return bound;  // nothing to substitute
      } else if (bound is CharBoundedPool) {
        return bound;  // nothing to substitute
      } else if (bound is IntBoundedPool) {
        var b = (IntBoundedPool)bound;
        return new IntBoundedPool(
          b.LowerBound == null ? null : Substitute(b.LowerBound),
          b.UpperBound == null ? null : Substitute(b.UpperBound)) {
          CompiledLowerBound = b.CompiledLowerBound == null ? null : Substitute(b.CompiledLowerBound),
          CompiledUpperBound = b.CompiledUpperBound == null ? null : Substitute(b.CompiledUpperBound)
        };
      } else if (bound is SetBoundedPool) {
        var b = (SetBoundedPool)bound;
        return new SetBoundedPool(Substitute(b.Set), b.BoundVariableType, b.CollectionElementType, b.IsFiniteCollection) {
          LegacyUncheckedTypeArguments = b.LegacyUncheckedTypeArguments
        };
      } else if (bound is MultiSetBoundedPool) {
        var b = (MultiSetBoundedPool)bound;
        return new MultiSetBoundedPool(Substitute(b.MultiSet), b.BoundVariableType, b.CollectionElementType) {
          LegacyUncheckedTypeArguments = b.LegacyUncheckedTypeArguments
        };
      } else if (bound is SubSetBoundedPool) {
        var b = (SubSetBoundedPool)bound;
        return new SubSetBoundedPool(Substitute(b.UpperBound), b.IsFiniteCollection) {
          LegacyUncheckedTypeArguments = b.LegacyUncheckedTypeArguments
        };
      } else if (bound is SuperSetBoundedPool) {
        var b = (SuperSetBoundedPool)bound;
        return new SuperSetBoundedPool(Substitute(b.LowerBound));
      } else if (bound is MapBoundedPool) {
        var b = (MapBoundedPool)bound;
        return new MapBoundedPool(Substitute(b.Map), b.BoundVariableType, b.CollectionElementType, b.IsFiniteCollection) {
          LegacyUncheckedTypeArguments = b.LegacyUncheckedTypeArguments
        };
      } else if (bound is SeqBoundedPool) {
        var b = (SeqBoundedPool)bound;
        return new SeqBoundedPool(Substitute(b.Seq), b.BoundVariableType, b.CollectionElementType) {
          LegacyUncheckedTypeArguments = b.LegacyUncheckedTypeArguments
        };
      } else if (bound is DatatypeBoundedPool) {
        return bound;  // nothing to substitute
      } else if (bound is DatatypeInclusionBoundedPool) {
        return bound;  // nothing to substitute
      } else if (bound is AllocFreeBoundedPool) {
        return bound;  // nothing to substitute
      } else if (bound is ExplicitAllocatedBoundedPool) {
        return bound;  // nothing to substitute
      } else if (bound is AssignSuchThatStmt.WiggleWaggleBound) {
        return bound;  // nothing to substitute
      } else if (bound is SpecialAllocIndependenceAllocatedBoundedPool) {
        return bound;  // nothing to substitute
      } else if (bound is OlderBoundedPool) {
        return bound;  // nothing to substitute
      } else {
        Contract.Assume(false);  // unexpected BoundedPool
        throw new Cce.UnreachableException();  // to please compiler
      }
    }

    /// <summary>
    /// Return a list of bound variables, of the same length as 'vars' but with possible substitutions.
    /// For any change necessary, update 'substMap' to reflect the new substitution; the caller is responsible for
    /// undoing these changes once the updated 'substMap' has been used.
    /// If no changes are necessary, the list returned is exactly 'vars' and 'substMap' is unchanged.
    /// </summary>
    protected virtual List<BoundVar> CreateBoundVarSubstitutions(List<BoundVar> vars, bool forceSubstitutionOfBoundVars) {
      bool anythingChanged = false;
      var newBoundVars = new List<BoundVar>();
      foreach (var bv in vars) {
        var tt = bv.Type.Subst(typeMap);
        if (!forceSubstitutionOfBoundVars && tt == bv.Type) {
          newBoundVars.Add(bv);
        } else {
          anythingChanged = true;
          var newBv = new BoundVar(bv.Origin, bv.Name, tt);
          newBoundVars.Add(newBv);
          // update substMap to reflect the new BoundVar substitutions
          var ie = new IdentifierExpr(newBv.Origin, newBv);
          substMap.Add(bv, ie);
        }
      }
      return anythingChanged ? newBoundVars : vars;
    }

    /// <summary>
    /// Return a list of local variables, of the same length as 'vars' but with possible substitutions.
    /// For any change necessary, update 'substMap' to reflect the new substitution; the caller is responsible for
    /// undoing these changes once the updated 'substMap' has been used.
    /// If no changes are necessary, the list returned is exactly 'vars' and 'substMap' is unchanged.
    /// </summary>
    protected virtual List<LocalVariable> CreateLocalVarSubstitutions(List<LocalVariable> vars, bool forceSubstitutionOfVars) {
      bool anythingChanged = false;
      var newVars = new List<LocalVariable>();
      foreach (var v in vars) {
        var tt = v.SafeSyntacticType.Subst(typeMap);
        if (!forceSubstitutionOfVars && tt == v.SafeSyntacticType) {
          newVars.Add(v);
        } else {
          anythingChanged = true;
          var newVar = new LocalVariable(v.Origin, v.Name, tt, v.IsGhost);
          newVar.type = tt;  // resolve here
          newVars.Add(newVar);
          // update substMap to reflect the new LocalVariable substitutions
          var ie = new IdentifierExpr(newVar.Origin, newVar.Name) { Var = newVar, Type = newVar.Type };
          substMap.Add(v, ie);
        }
      }
      return anythingChanged ? newVars : vars;
    }

    /// <summary>
    /// Return a list of case patterns, of the same length as 'patterns' but with possible substitutions.
    /// For any change necessary, update 'substMap' to reflect the new substitution; the caller is responsible for
    /// undoing these changes once the updated 'substMap' has been used.
    /// If no changes are necessary, the list returned is exactly 'patterns' and 'substMap' is unchanged.
    /// </summary>
    protected virtual List<CasePattern<BoundVar>> CreateCasePatternSubstitutions(List<CasePattern<BoundVar>> patterns, bool forceSubstitutionOfBoundVars) {
      bool anythingChanged = false;
      var newPatterns = new List<CasePattern<BoundVar>>();
      foreach (var pat in patterns) {
        var newPat = SubstituteCasePattern(pat, forceSubstitutionOfBoundVars, CloneBoundVar);
        newPatterns.Add(newPat);
        if (newPat != pat) {
          anythingChanged = true;
        }
      }
      return anythingChanged ? newPatterns : patterns;
    }
    CasePattern<VT> SubstituteCasePattern<VT>(CasePattern<VT> pat, bool forceSubstitutionOfBoundVars,
        Func<CasePattern<VT>, Type, VT, VT> cloneVt
      ) where VT : class, IVariable {
      Contract.Requires(pat != null);
      if (pat.Var != null) {
        var bv = pat.Var;
        var tt = bv.Type.Subst(typeMap);
        if (forceSubstitutionOfBoundVars || tt != bv.Type) {
          var newBv = cloneVt(pat, tt, bv);
          // update substMap to reflect the new BoundVar substitutions
          var ie = new IdentifierExpr(newBv.Origin, newBv.Name) { Var = newBv, Type = newBv.Type };
          substMap.Add(bv, ie);
          var newPat = new CasePattern<VT>(pat.Origin, newBv);
          newPat.AssembleExpr(null);
          return newPat;
        }
      } else if (pat.Arguments != null) {
        bool anythingChanged = false;
        var newArgs = new List<CasePattern<VT>>();
        foreach (var arg in pat.Arguments) {
          var newArg = SubstituteCasePattern(arg, forceSubstitutionOfBoundVars, cloneVt);
          newArgs.Add(newArg);
          if (newArg != arg) {
            anythingChanged = true;
          }
        }
        if (anythingChanged) {
          var patE = (DatatypeValue)pat.Expr;
          var newPat = new CasePattern<VT>(pat.Origin, pat.Id, newArgs);
          newPat.Ctor = pat.Ctor;
          newPat.AssembleExpr(patE.InferredTypeArgs.ConvertAll(tp => tp.Subst(typeMap)));
          return newPat;
        }
      }
      return pat;
    }

    protected List<Expression/*!*/>/*!*/ SubstituteExprList(List<Expression/*!*/>/*!*/ elist) {
      Contract.Requires(Cce.NonNullElements(elist));
      Contract.Ensures(Cce.NonNullElements(Contract.Result<List<Expression>>()));

      List<Expression> newElist = null;  // initialized lazily
      for (int i = 0; i < elist.Count; i++) {
        Cce.LoopInvariant(newElist == null || newElist.Count == i);

        Expression substE = Substitute(elist[i]);
        if (substE != elist[i] && newElist == null) {
          newElist = [];
          for (int j = 0; j < i; j++) {
            newElist.Add(elist[j]);
          }
        }
        if (newElist != null) {
          newElist.Add(substE);
        }
      }
      if (newElist == null) {
        return elist;
      } else {
        return newElist;
      }
    }

    protected Dictionary<TypeParameter, Type> SubstituteTypeMap(Dictionary<TypeParameter, Type> tmap) {
      Contract.Requires(tmap != null);
      Contract.Ensures(Contract.Result<Dictionary<TypeParameter, Type>>() != null);
      if (typeMap.Count == 0) {  // optimization
        return tmap;
      }
      bool anythingChanged = false;
      var newTmap = new Dictionary<TypeParameter, Type>();
      var i = 0;
      foreach (var maplet in tmap) {
        var tt = maplet.Value.Subst(typeMap);
        if (tt != maplet.Value) {
          anythingChanged = true;
        }
        newTmap.Add(maplet.Key, tt);
        i++;
      }
      if (anythingChanged) {
        return newTmap;
      } else {
        return tmap;
      }
    }

    protected List<Type> SubstituteTypeList(List<Type> types) {
      Contract.Requires(types != null);
      Contract.Ensures(Contract.Result<List<Type>>() != null);
      if (types.Count == 0) {  // optimization
        return types;
      }
      bool anythingChanged = false;
      var newTypes = new List<Type>();
      var i = 0;
      foreach (var ty in types) {
        var tt = ty.Subst(typeMap);
        if (tt != ty) {
          anythingChanged = true;
        }
        newTypes.Add(tt);
        i++;
      }
      if (anythingChanged) {
        return newTypes;
      } else {
        return types;
      }
    }

    public LocalVariable CloneLocalVariable(CasePattern<LocalVariable> pat, Type tt, LocalVariable lv) {
      return new LocalVariable(pat.Origin, pat.Id, tt, lv.IsGhost) {
        type = tt
      };
    }
    public BoundVar CloneBoundVar(CasePattern<BoundVar> pat, Type tt, BoundVar bv) {
      return new BoundVar(pat.Origin, pat.Id, tt);
    }
    /// <summary>
    /// This method (which currently is used only internally to class Substituter) performs substitutions in
    /// statements that can occur in a StmtExpr.  (For example, it does not bother to do anything with a
    /// PrintStmt, ReturnStmt, or YieldStmt.)
    /// </summary>
    protected virtual Statement SubstStmt(Statement stmt) {
      Statement r;
      if (stmt == null) {
        return null;
      } else if (stmt is AssertStmt) {
        var s = (AssertStmt)stmt;
        r = new AssertStmt(s.Origin, Substitute(s.Expr), s.Label, SubstAttributes(s.Attributes));
      } else if (stmt is ExpectStmt) {
        var s = (ExpectStmt)stmt;
        r = new ExpectStmt(s.Origin, Substitute(s.Expr), Substitute(s.Message), SubstAttributes(s.Attributes));
      } else if (stmt is AssumeStmt) {
        var s = (AssumeStmt)stmt;
        r = new AssumeStmt(s.Origin, Substitute(s.Expr), SubstAttributes(s.Attributes));
      } else if (stmt is BreakOrContinueStmt) {
        var s = (BreakOrContinueStmt)stmt;
        BreakOrContinueStmt rr;
        if (s.TargetLabel != null) {
          rr = new BreakOrContinueStmt(s.Origin, s.TargetLabel, 0, s.IsContinue);
        } else {
          rr = new BreakOrContinueStmt(s.Origin, s.BreakAndContinueCount, s.IsContinue);
        }
        // r.TargetStmt will be filled in as later
        if (!breaksToBeResolved.TryGetValue(s.TargetStmt, out var breaks)) {
          breaks = [];
          breaksToBeResolved.Add(s.TargetStmt, breaks);
        }
        breaks.Add(rr);
        r = rr;
      } else if (stmt is SingleAssignStmt) {
        var s = (SingleAssignStmt)stmt;
        r = new SingleAssignStmt(s.Origin, Substitute(s.Lhs), SubstRHS(s.Rhs));
      } else if (stmt is CallStmt) {
        var s = (CallStmt)stmt;
        var rr = new CallStmt(s.Origin, s.Lhs.ConvertAll(Substitute), (MemberSelectExpr)Substitute(s.MethodSelect), s.Args.ConvertAll(Substitute)) {
          OriginalInitialLhs = s.OriginalInitialLhs == null ? null : Substitute(s.OriginalInitialLhs),
          OriginalInitialLhsIsCopied = true
        };
        r = rr;
      } else if (stmt is DividedBlockStmt) {
        r = SubstDividedBlockStmt((DividedBlockStmt)stmt);
      } else if (stmt is BlockStmt) {
        r = SubstBlockStmt((BlockStmt)stmt);
      } else if (stmt is IfStmt) {
        var s = (IfStmt)stmt;
        var guard = s.IsBindingGuard ? SubstituteComprehensionExpr((ExistsExpr)s.Guard, false) : Substitute(s.Guard);
        r = new IfStmt(s.Origin, s.IsBindingGuard, guard, SubstBlockStmt(s.Thn), SubstStmt(s.Els));
      } else if (stmt is AlternativeStmt) {
        var s = (AlternativeStmt)stmt;
        r = new AlternativeStmt(s.Origin, s.Alternatives.ConvertAll(SubstGuardedAlternative), s.UsesOptionalBraces);
      } else if (stmt is WhileStmt) {
        var s = (WhileStmt)stmt;
        r = new WhileStmt(s.Origin, Substitute(s.Guard), s.Invariants.ConvertAll(SubstMayBeFreeExpr), SubstSpecExpr(s.Decreases), SubstSpecFrameExpr(s.Mod), SubstBlockStmt(s.Body)) {
          BodySurrogate = s.LegacySubstitution ? null : SubstLoopBodySurrogate(s.BodySurrogate)
        };
      } else if (stmt is ForLoopStmt { LegacySubstitution: false }) {
        var s = (ForLoopStmt)stmt;
        var start = Substitute(s.Start);
        var end = Substitute(s.End);
        var newLoopIndex = CreateBoundVarSubstitutions([s.LoopIndex], false)[0];
        // The specification, the body and the attributes are in the scope of the index variable.
        r = new ForLoopStmt(s.Origin, newLoopIndex, start, end, s.GoingUp, s.Invariants.ConvertAll(SubstMayBeFreeExpr),
          SubstSpecExpr(s.Decreases), SubstSpecFrameExpr(s.Mod), SubstBlockStmt(s.Body), s.Labels, SubstAttributes(s.Attributes)) {
          BodySurrogate = SubstLoopBodySurrogate(s.BodySurrogate)
        };
        substMap.Remove(s.LoopIndex);
      } else if (stmt is AlternativeLoopStmt) {
        var s = (AlternativeLoopStmt)stmt;
        r = new AlternativeLoopStmt(s.Origin, s.Invariants.ConvertAll(SubstMayBeFreeExpr), SubstSpecExpr(s.Decreases), SubstSpecFrameExpr(s.Mod), s.Alternatives.ConvertAll(SubstGuardedAlternative), s.UsesOptionalBraces);
      } else if (stmt is ForallStmt) {
        var s = (ForallStmt)stmt;
        var newBoundVars = CreateBoundVarSubstitutions(s.BoundVars, false);
        var body = SubstStmt(s.Body);
        // The range, postconditions, attributes and bounds share the statement's binders.
        var rr = new ForallStmt(s.Origin, newBoundVars, SubstAttributes(s.Attributes), Substitute(s.Range), s.Ens.ConvertAll(SubstMayBeFreeExpr), body);
        rr.Kind = s.Kind;
        rr.CanConvert = s.CanConvert;
        rr.Bounds = SubstituteBoundedPoolList(s.Bounds);
        foreach (var bv in s.BoundVars) {
          substMap.Remove(bv);
        }
        // These quantified expressions introduce their own binders.
        if (s.EffectiveEnsuresClauses != null) {
          rr.EffectiveEnsuresClauses = s.EffectiveEnsuresClauses.ConvertAll(Substitute);
        }
        rr.IsGhost = s.IsGhost;
        // Keep the attributes substituted while the statement's binders were in scope.
        return rr;
      } else if (stmt is CalcStmt) {
        var s = (CalcStmt)stmt;
        var rr = new CalcStmt(s.Origin, SubstCalcOp(s.UserSuppliedOp), s.Lines.ConvertAll(Substitute), s.Hints.ConvertAll(SubstBlockStmt), s.StepOps.ConvertAll(SubstCalcOp), SubstAttributes(s.Attributes));
        rr.Op = SubstCalcOp(s.Op);
        rr.Steps.AddRange(s.Steps.ConvertAll(Substitute));
        rr.Result = Substitute(s.Result);
        r = rr;
      } else if (stmt is NestedMatchStmt nestedMatchStmt) {
        if (nestedMatchStmt.Flattened != null) {
          // Verification uses the resolved decision tree, including all proof bodies.
          var decisionTree = SubstStmt(nestedMatchStmt.Flattened);
          if (nestedMatchStmt.Labels.Count == 0) {
            return decisionTree;
          }
          // The decision tree may be any statement. The block gets the labels, below.
          r = new BlockStmt(stmt.Origin, [decisionTree], []);
        } else {
          // {:autoReq} copies preconditions before the match statements in them are turned into decision trees.
          r = new NestedMatchStmt(stmt.Origin, Substitute(nestedMatchStmt.Source),
            nestedMatchStmt.Cases.ConvertAll(SubstNestedMatchCaseStmt), nestedMatchStmt.UsesOptionalBraces, []);
        }
      } else if (stmt is MatchStmt) {
        var s = (MatchStmt)stmt;
        var rr = new MatchStmt(s.Origin, Substitute(s.Source), s.Cases.ConvertAll(SubstMatchCaseStmt), s.UsesOptionalBraces);
        rr.MissingCases.AddRange(s.MissingCases);
        r = rr;
      } else if (stmt is AssignSuchThatStmt) {
        var s = (AssignSuchThatStmt)stmt;
        r = new AssignSuchThatStmt(s.Origin, s.Lhss.ConvertAll(Substitute), Substitute(s.Expr), s.AssumeToken, null) {
          Bounds = SubstituteBoundedPoolList(s.Bounds)
        };
      } else if (stmt is AssignStatement) {
        var s = (AssignStatement)stmt;
        var resolved = s.ResolvedStatements;
        AssignStatement rr;
        if (resolved.Count == 1) {
          // when later translating this UpdateStmt, the s.Lhss and s.Rhss components won't be used, only s.ResolvedStatements
          rr = new AssignStatement(s.Origin, s.Lhss, s.Rhss, s.CanMutateKnownState);
        } else {
          rr = new AssignStatement(s.Origin, s.Lhss.ConvertAll(Substitute), s.Rhss.ConvertAll(SubstRHS), s.CanMutateKnownState);
        }

        if (s.ResolvedStatements != null) {
          rr.ResolvedStatements = s.ResolvedStatements.ConvertAll(SubstStmt);
        }
        rr.OriginalInitialLhs = s.OriginalInitialLhs == null ? null : Substitute(s.OriginalInitialLhs);
        rr.OriginalInitialLhsIsCopied = true;
        r = rr;
      } else if (stmt is AssignOrReturnStmt) {
        var s = (AssignOrReturnStmt)stmt;
        // Only the resolved statements are used later.
        r = new AssignOrReturnStmt(s.Origin, s.Lhss, s.Rhs, s.KeywordToken, s.Rhss) {
          ReverifyPost = s.ReverifyPost,
          ResolvedStatements = s.ResolvedStatements.ConvertAll(SubstStmt)
        };
      } else if (stmt is VarDeclStmt) {
        var s = (VarDeclStmt)stmt;
        var lhss = CreateLocalVarSubstitutions(s.Locals, false);
        var rr = new VarDeclStmt(s.Origin, lhss, (ConcreteAssignStatement)SubstStmt(s.Assign));
        r = rr;
      } else if (stmt is VarDeclPattern) {
        var s = (VarDeclPattern)stmt;
        var lhss = SubstituteCasePattern(s.LHS, false, CloneLocalVariable);
        var rr = new VarDeclPattern(s.Origin, lhss, (Expression)Substitute(s.RHS), s.HasGhostModifier);
        r = rr;
      } else if (stmt is HideRevealStmt revealStmt) {
        // don't need to substitute s.Expr since it won't be used, only the s.ResolvedStatements are used.
        var rr = revealStmt.Wildcard
          ? new HideRevealStmt(revealStmt.Origin, revealStmt.Mode)
          : new HideRevealStmt(revealStmt.Origin, revealStmt.Exprs, revealStmt.Mode);
        rr.LabeledAsserts.AddRange(revealStmt.LabeledAsserts);
        rr.ResolvedStatements.AddRange(revealStmt.ResolvedStatements.ConvertAll(SubstStmt));
        rr.OffsetMembers = revealStmt.OffsetMembers.ToList();
        r = rr;
      } else if (stmt is BlockByProofStmt blockByProofStmt) {
        var rr = new BlockByProofStmt(blockByProofStmt.Origin,
          (BlockStmt)SubstStmt(blockByProofStmt.Proof),
          SubstStmt(blockByProofStmt.Body));
        r = rr;
      } else if (stmt is LabeledStatement labelledStatement) {
        var rr = new LabeledStatement(labelledStatement.Origin,
          labelledStatement.Labels, null);
        r = rr;
      } else {
        Contract.Assert(false); throw new Cce.UnreachableException();  // unexpected statement
      }

      if (r is LoopStmt newLoop) {
        newLoop.InferredDecreases = ((LoopStmt)stmt).InferredDecreases;
      }
      if (r is not ForLoopStmt) {
        r.Attributes = SubstAttributes(stmt.Attributes);
      }
      r.IsGhost = stmt.IsGhost;
      if (stmt is LabeledStatement labelledStatement2) {
        ((LabeledStatement)r).Labels = labelledStatement2.Labels.ToList();
        if (breaksToBeResolved.TryGetValue(stmt, out var breaks)) {
          foreach (var b in breaks) {
            b.TargetStmt = (LabeledStatement)r;
          }
          breaksToBeResolved.Remove(stmt);
        }
      }

      return r;
    }

    private readonly Dictionary<Statement, List<BreakOrContinueStmt>> breaksToBeResolved = new();  // old-target -> new-breaks

    protected virtual DividedBlockStmt SubstDividedBlockStmt(DividedBlockStmt stmt) {
      return stmt == null ? null : new DividedBlockStmt(stmt.Origin, stmt.BodyInit.ConvertAll(SubstStmt),
        stmt.SeparatorTok, stmt.BodyProper.ConvertAll(SubstStmt), stmt.Labels);
    }

    protected virtual BlockStmt SubstBlockStmt(BlockStmt stmt) {
      if (stmt == null) {
        return null;
      }
      var prevSubstMap = new Dictionary<IVariable, Expression>(substMap);
      var body = stmt.Body.ConvertAll(SubstStmt);
      if (substMap.Count != prevSubstMap.Count) {
        // reset substMap to what it was (note that substMap is a readonly field, so we can't just change it back to prevSubstMap)
        substMap.Clear();
        foreach (var item in prevSubstMap) {
          substMap.Add(item.Key, item.Value);
        }
      }
      if (stmt is OpaqueBlock { LegacySubstitution: false } opaqueBlock) {
        // The variables that the body declares are not in the scope of the clauses.
        return new OpaqueBlock(stmt.Origin, body, opaqueBlock.Ensures.ConvertAll(SubstMayBeFreeExpr),
          SubstSpecFrameExpr(opaqueBlock.Modifies), stmt.Labels);
      }
      return new BlockStmt(stmt.Origin, body);
    }

    private WhileStmt.LoopBodySurrogate SubstLoopBodySurrogate(WhileStmt.LoopBodySurrogate surrogate) {
      return surrogate == null ? null : new WhileStmt.LoopBodySurrogate(
        surrogate.LocalLoopTargets.ConvertAll(v => substMap.TryGetValue(v, out var e) && e is IdentifierExpr ie ? ie.Var : v),
        surrogate.UsesHeap);
    }

    protected GuardedAlternative SubstGuardedAlternative(GuardedAlternative alt) {
      Contract.Requires(alt != null);
      var guard = alt.IsBindingGuard ? SubstituteComprehensionExpr((ExistsExpr)alt.Guard, false) : Substitute(alt.Guard);
      return new GuardedAlternative(alt.Origin, alt.IsBindingGuard, guard, alt.Body.ConvertAll(SubstStmt), SubstAttributes(alt.Attributes));
    }

    protected AttributedExpression SubstMayBeFreeExpr(AttributedExpression expr) {
      Contract.Requires(expr != null);
      var mfe = new AttributedExpression(Substitute(expr.E));
      mfe.Attributes = SubstAttributes(expr.Attributes);
      return mfe;
    }

    protected Specification<Expression> SubstSpecExpr(Specification<Expression> spec) {
      var ee = spec.Expressions == null ? null : spec.Expressions.ConvertAll(Substitute);
      return new Specification<Expression>(ee, SubstAttributes(spec.Attributes));
    }

    public Specification<FrameExpression> SubstSpecFrameExpr(Specification<FrameExpression> frame) {
      var ee = frame.Expressions == null ? null : frame.Expressions.ConvertAll(SubstFrameExpr);
      return new Specification<FrameExpression>(ee, SubstAttributes(frame.Attributes));
    }

    public FrameExpression SubstFrameExpr(FrameExpression frame) {
      Contract.Requires(frame != null);
      var fe = new FrameExpression(frame.Origin, Substitute(frame.E), frame.FieldName);
      fe.Field = frame.Field;  // resolve here
      return fe;
    }

    protected AssignmentRhs SubstRHS(AssignmentRhs rhs) {
      AssignmentRhs c;
      if (rhs is ExprRhs) {
        var r = (ExprRhs)rhs;
        c = new ExprRhs(Substitute(r.Expr));
      } else if (rhs is HavocRhs) {
        c = new HavocRhs(rhs.Origin);
      } else {
        // since the Substituter is assumed to operate on statements only if they are part of a StatementExpression, then the TypeRhs case cannot occur
        Contract.Assume(false); throw new Cce.UnreachableException();
      }
      c.Attributes = SubstAttributes(rhs.Attributes);
      return c;
    }

    /// <summary>
    /// Substitute in a pattern. The variables that the pattern binds are added to "boundVars"; the caller is
    /// responsible for removing them from "substMap" once the scope of the pattern has been substituted.
    /// </summary>
    private ExtendedPattern SubstitutePattern(ExtendedPattern pattern, List<IVariable> boundVars) {
      switch (pattern) {
        case DisjunctivePattern disjunctivePattern:
          return new DisjunctivePattern(disjunctivePattern.Origin,
            disjunctivePattern.Alternatives.Select(p => SubstitutePattern(p, boundVars)).ToList(), disjunctivePattern.IsGhost);
        case IdPattern { BoundVar: null } idPattern:
          return new IdPattern(idPattern.Origin, idPattern.Id, idPattern.Type,
            idPattern.Arguments?.Select(p => SubstitutePattern(p, boundVars)).ToList(), idPattern.IsGhost) {
            Ctor = idPattern.Ctor,
            ResolvedLit = idPattern.ResolvedLit
          };
        case IdPattern idPattern:
          boundVars.Add(idPattern.BoundVar);
          // A wildcard without a type binds nothing, and the proxy is what says that it has no type.
          var type = idPattern.IsWildcardPattern && idPattern.Type is TypeProxy ? idPattern.Type : idPattern.Type.Subst(typeMap);
          return new IdPattern(idPattern.Origin, idPattern.Id, type, null, idPattern.IsGhost) {
            BoundVar = idPattern.BoundVar is LocalVariable local
              ? SubstitutePatternVariable(local)
              : CreateBoundVarSubstitutions([(BoundVar)idPattern.BoundVar], false)[0]
          };
        case LitPattern litPattern:
          return litPattern;
        default:
          throw new ArgumentOutOfRangeException(nameof(pattern));
      }
    }

    /// <summary>
    /// Unlike a variable that a statement declares, a variable that a pattern of a "match" statement binds has no
    /// syntactic type, so its type is what tells whether it needs a substitution.
    /// </summary>
    private LocalVariable SubstitutePatternVariable(LocalVariable variable) {
      var type = variable.Type.Subst(typeMap);
      if (type == variable.Type) {
        return variable;
      }
      var newVariable = new LocalVariable(variable.Origin, variable.Name, type, variable.IsGhost) {
        type = type
      };
      substMap.Add(variable, new IdentifierExpr(newVariable.Origin, newVariable.Name) { Var = newVariable, Type = type });
      return newVariable;
    }

    private NestedMatchCaseStmt SubstNestedMatchCaseStmt(NestedMatchCaseStmt c) {
      List<IVariable> boundVars = [];
      var pattern = SubstitutePattern(c.Pat, boundVars);
      var r = new NestedMatchCaseStmt(c.Origin, pattern, c.Body.ConvertAll(SubstStmt), SubstAttributes(c.Attributes));
      foreach (var bv in boundVars) {
        substMap.Remove(bv);
      }
      return r;
    }

    protected MatchCaseStmt SubstMatchCaseStmt(MatchCaseStmt c) {
      Contract.Requires(c != null);
      var newBoundVars = CreateBoundVarSubstitutions(c.Arguments, false);
      var r = new MatchCaseStmt(c.Origin, c.Ctor, c.FromBoundVar, newBoundVars, c.Body.ConvertAll(SubstStmt), SubstAttributes(c.Attributes));
      r.Ctor = c.Ctor;
      // undo any changes to substMap (could be optimized to do this only if newBoundVars != e.Vars)
      foreach (var bv in c.Arguments) {
        substMap.Remove(bv);
      }
      return r;
    }

    protected CalcStmt.CalcOp SubstCalcOp(CalcStmt.CalcOp op) {
      if (op == null) {
        return null;
      } else if (op is CalcStmt.BinaryCalcOp) {
        return new CalcStmt.BinaryCalcOp(((CalcStmt.BinaryCalcOp)op).Op);
      } else if (op is CalcStmt.TernaryCalcOp) {
        return new CalcStmt.TernaryCalcOp(Substitute(((CalcStmt.TernaryCalcOp)op).Index));
      } else {
        Contract.Assert(false);
        throw new Cce.UnreachableException();
      }
    }

    public Attributes SubstAttributes(Attributes attrs) {
      Contract.Requires(Cce.NonNullDictionaryAndValues(substMap));
      if (attrs != null) {
        var newArgs = new List<Expression>();  // allocate it eagerly, what the heck, it doesn't seem worth the extra complexity in the code to do it lazily for the infrequently occurring attributes
        bool anyArgSubst = false;
        foreach (var arg in attrs.Args) {
          var argToBeAdded = arg;
          var substArg = Substitute(arg);
          if (substArg != arg) {
            argToBeAdded = substArg;
            anyArgSubst = true;
          }
          newArgs.Add(argToBeAdded);
        }
        if (!anyArgSubst) {
          newArgs = attrs.Args;
        }

        Attributes prev = SubstAttributes(attrs.Prev);
        if (newArgs != attrs.Args || prev != attrs.Prev) {
          if (attrs is UserSuppliedAttributes) {
            var usa = (UserSuppliedAttributes)attrs;
            return new UserSuppliedAttributes(usa.Origin, usa.OpenBrace, usa.CloseBrace, newArgs, prev);
          } else {
            return new Attributes(attrs.Name, newArgs, prev);
          }
        }
      }
      return attrs;
    }

    /// <summary>
    /// Substitution in a comprehension expression. 
    /// Parameter 'forceSubstituteOfBoundVars' should be set to false if and only if
    /// the expression is a binding guard, in which case a bound variable is introduced.
    /// Such a variable must not be substituted. 
    /// </summary>
    protected Expression SubstituteComprehensionExpr(ComprehensionExpr expr, bool forceSubstituteOfBoundVars) {

      Expression newExpr = null;

      var e = (ComprehensionExpr)expr;
      // For quantifiers and setComprehesion we want to make sure that we don't introduce name clashes with
      // the enclosing scopes.

      if (e is QuantifierExpr { SplitQuantifier: not null } quantifierExpr) {
        if (forceSubstituteOfBoundVars) {
          return Substitute(quantifierExpr.SplitQuantifierExpression);
        } else {
          return SubstituteComprehensionExpr((ComprehensionExpr)quantifierExpr.SplitQuantifierExpression, false);
        }
      }

      var newBoundVars = CreateBoundVarSubstitutions(e.BoundVars, forceSubstituteOfBoundVars && expr is ForallExpr or ExistsExpr or SetComprehension);
      var newRange = e.Range == null ? null : Substitute(e.Range);
      var newTerm = Substitute(e.Term);
      var originalTermLeft = (e as MapComprehension)?.TermLeft;
      var newTermLeft = originalTermLeft == null ? null : Substitute(originalTermLeft);
      var newAttrs = SubstAttributes(e.Attributes);
      var newBounds = SubstituteBoundedPoolList(e.Bounds);
      var source = (e as QuantifierExpr)?.Source;
      var newSource = source?.Map(Substitute);
      var lambda = e as LambdaExpr;
      var newReads = lambda == null ? null : SubstSpecFrameExpr(lambda.Reads);
      var readsChanged = lambda is { LegacyReadsSubstitution: false, Reads.Expressions: { } reads } &&
                         reads.Zip(newReads.Expressions).Any(pair => pair.First.E != pair.Second.E);
      if (newBoundVars != e.BoundVars || newRange != e.Range || newTerm != e.Term || newTermLeft != originalTermLeft || newAttrs != e.Attributes ||
          newBounds != e.Bounds || newSource != source || readsChanged || !forceSubstituteOfBoundVars) {
        if (e is SetComprehension) {
          newExpr = new SetComprehension(e.Origin, ((SetComprehension)e).Finite, newBoundVars,
            newRange, newTerm, newAttrs);
        } else if (e is MapComprehension) {
          var mc = (MapComprehension)e;
          var newMap = new MapComprehension(e.Origin, mc.Finite, newBoundVars, newRange, newTermLeft, newTerm, newAttrs);
          if (ReferenceEquals(newBoundVars, mc.BoundVars)) {
            // The witness representation is unchanged. Keep its stable source
            // identity; each generator owns the declarations for its own backend
            // types, and relation arguments carry the substituted environment.
            newMap.ProjectionFunctionsSource = mc.ProjectionFunctionsSource ?? mc;
          }
          newExpr = newMap;
        } else if (expr is ForallExpr forallExpr) {
          newExpr = new ForallExpr(e.Origin, newBoundVars, newRange, newTerm, newAttrs);
        } else if (expr is ExistsExpr existsExpr) {
          newExpr = new ExistsExpr(e.Origin, newBoundVars, newRange, newTerm, newAttrs);
        } else if (lambda != null) {
          newExpr = new LambdaExpr(e.Origin, newBoundVars, newRange, newReads, newTerm) {
            LegacyReadsSubstitution = lambda.LegacyReadsSubstitution
          };
        } else {
          Contract.Assert(false); // unexpected ComprehensionExpr
        }

        ((ComprehensionExpr)newExpr).Bounds = newBounds;
        if (newExpr is QuantifierExpr newQuantifier) {
          newQuantifier.Source = newSource;
        }
      }

      // undo any changes to substMap (could be optimized to do this only if newBoundVars != e.BoundVars)
      foreach (var bv in e.BoundVars) {
        substMap.Remove(bv);
      }

      return newExpr;

    }

  }
}

