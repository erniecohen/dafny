//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------

using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;

namespace Microsoft.Dafny;

/// <summary>
/// The purpose of the PreTypeToTypeVisitor is to fill in a type to each expression and other AST nodes where types make
/// sense. This computation of this type draws from two sources:
///    - the pre-type inferred earlier
///    - any user-supplied type
/// For most AST nodes, this will not consider subset types; instead, subset types are considered later during
/// the type refinement phase.
///
/// Of the types filled in here, two special TypeProxy's are used.
///    - TypeRefinementWrapper
///    - BottomTypePlaceholder
/// </summary>
class PreTypeToTypeVisitor : ASTVisitor<IASTVisitorContext> {
  public override IASTVisitorContext GetContext(IASTVisitorContext astVisitorContext, bool inFunctionPostcondition) {
    return astVisitorContext;
  }

  private readonly SystemModuleManager systemModuleManager;

  /// <summary>
  /// The lambda binders that --contextual-lambda-domains gave the declared arrow domain as their type.
  /// Such a binder's pre-type may print as a different, equivalent spelling of that domain, such as a type synonym
  /// or subset type of a formal it is passed to, so it is combined with that pre-type modulo synonyms.
  /// </summary>
  private readonly HashSet<IVariable> contextualLambdaBinders = new();

  /// <summary>
  /// Issue 105: non-null when the declarations include a type with member invariants. It gives the type of "this" in
  /// the instance members of such a type.
  /// </summary>
  private readonly RawMemberInference rawMemberInference;

  public PreTypeToTypeVisitor(SystemModuleManager systemModuleManager, RawMemberInference rawMemberInference = null) {
    this.systemModuleManager = systemModuleManager;
    this.rawMemberInference = rawMemberInference;
  }

  /// <summary>
  /// This method combines the inferred pre-type with any user-supplied type for newtype, subset type,
  /// and const declarations. Those are the declarations whose signature contains inferred elements.
  /// When the other declarations are visited, it is expected that the signatures of all top-level and
  /// member declarations have types. For example, to call NormalizeExpand() on a subset type requires
  /// knowing its Rhs type, and visiting a MemberSelectExpr for a constant field requires knowing the
  /// type of the field.
  /// </summary>
  public void VisitConstantsAndRedirectingTypes(List<TopLevelDecl> declarations) {
    foreach (var decl in declarations) {
      if (decl is NewtypeDecl newtypeDecl) {
        PreType2TypeUtil.Combine(newtypeDecl.BaseType, newtypeDecl.BasePreType, false);
      } else if (decl is SubsetTypeDecl subsetTypeDecl) {
        PreType2TypeUtil.Combine(subsetTypeDecl.Var.Type, subsetTypeDecl.Var.PreType, false);
      }
      if (decl is TopLevelDeclWithMembers topLevelDeclWithMembers) {
        foreach (var member in topLevelDeclWithMembers.Members.Where(member => member is ConstantField)) {
          var constField = (ConstantField)member;
          PreType2TypeUtil.Combine(constField.Type, constField.PreType, true);
        }
      }
    }
  }

  /// <summary>
  /// This method should be called only after VisitConstantsAndRedirectingTypes has been called.
  /// </summary>
  protected override void VisitOneDeclaration(TopLevelDecl decl) {
    if (decl is NewtypeDecl newtypeDecl) {
      PreType2TypeUtil.Combine(newtypeDecl.BaseType, newtypeDecl.BasePreType, false);
    } else if (decl is SubsetTypeDecl subsetTypeDecl) {
      PreType2TypeUtil.Combine(subsetTypeDecl.Var.Type, subsetTypeDecl.Var.PreType, false);
    }

    base.VisitOneDeclaration(decl);
  }

  public override void VisitField(Field field) {
    if (field is ConstantField ||
        (field.EnclosingClass is IteratorDecl iteratorDecl && iteratorDecl.DecreasesFields.Contains(field))) {
      // The type of the const might have been omitted in the program text and then inferred.
      // Also, the automatically generated _decreases fields of an iterator have inferred types.
      PreType2TypeUtil.Combine(field.Type, field.PreType, true);
    }

    base.VisitField(field);
  }

  public override void VisitFunction(Function function) {
    if (systemModuleManager.Options.Get(CommonOptionBag.ContextualLambdaDomains) &&
        function.Body?.Resolved is LambdaExpr lambda && function.ResultType.AsArrowType is { } arrow &&
        lambda.BoundVars.Count == arrow.Arity) {
      for (var i = 0; i < lambda.BoundVars.Count; i++) {
        var boundVar = lambda.BoundVars[i];
        var domain = arrow.Args[i];
        if (!boundVar.IsTypeExplicit && boundVar.UnnormalizedType is InferredTypeProxy { T: null } proxy &&
            domain.NormalizeToAncestorType().Equals(
              PreType2TypeUtil.PreType2FixedType(boundVar.PreType).NormalizeToAncestorType())) {
          // A declared arrow domain supplies a checking context for this lambda,
          // without refining unrelated quantified or comprehension variables.
          proxy.T = domain;
          contextualLambdaBinders.Add(boundVar);
        }
      }
    }
    base.VisitFunction(function);
  }

  private void VisitVariableList(IEnumerable<IVariable> variables, bool allowFutureRefinements) {
    foreach (var v in variables) {
      if (contextualLambdaBinders.Contains(v)) {
        PreType2TypeUtil.CombineModuloPreTypeSynonyms(v.Type, v.PreType, allowFutureRefinements);
      } else {
        PreType2TypeUtil.Combine(v.Type, v.PreType, allowFutureRefinements);
      }
    }
  }

  /// <summary>
  /// Under --contextual-quantifier-domains, give a bound variable of a forall or exists expression whose type is
  /// omitted the declared type S of the formals it is passed to, as if it were written "x: S". This applies only if
  /// every occurrence of the variable is a direct argument of a call to a function without type parameters, all
  /// those formals are declared with the same type S, and S has the variable's inferred base type. Any other use of
  /// the variable, such as "x.f" or "x == e", keeps the base type.
  /// </summary>
  private static void InferQuantifierDomains(QuantifierExpr quantifierExpr) {
    foreach (var boundVar in quantifierExpr.BoundVars) {
      if (boundVar.IsTypeExplicit || boundVar.UnnormalizedType is not InferredTypeProxy { T: null } proxy) {
        continue;
      }
      var occurrences = new HashSet<IdentifierExpr>();
      var argumentOccurrences = new HashSet<IdentifierExpr>();
      Type domain = null;
      var consistent = true;
      void Collect(Expression e) {
        if (e is IdentifierExpr { Var: var v } identifierExpr && v == boundVar) {
          occurrences.Add(identifierExpr);
        } else if (e is FunctionCallExpr { Function: { } function } call &&
                   function.TypeArgs.Count == 0 && function.EnclosingClass.TypeArgs.Count == 0 &&
                   call.Args.Count == function.Ins.Count) {
          for (var i = 0; i < call.Args.Count; i++) {
            if (call.Args[i].Resolved is IdentifierExpr { Var: var w } arg && w == boundVar) {
              argumentOccurrences.Add(arg);
              var formalType = function.Ins[i].Type;
              if (domain == null) {
                domain = formalType;
              } else if (!domain.Equals(formalType)) {
                consistent = false;
              }
            }
          }
        }
        foreach (var sub in e.SubExpressions) {
          Collect(sub);
        }
      }
      if (quantifierExpr.Range != null) {
        Collect(quantifierExpr.Range);
      }
      Collect(quantifierExpr.Term);
      if (consistent && domain != null && occurrences.SetEquals(argumentOccurrences) &&
          domain.NormalizeToAncestorType().Equals(
            PreType2TypeUtil.PreType2FixedType(boundVar.PreType).NormalizeToAncestorType())) {
        proxy.T = domain;
      }
    }
  }

  // Whether "type" is a type the program wrote, with no part left to inference
  private static bool IsWritten(Type type) {
    var t = type.Normalize();
    return t is not TypeProxy && t.TypeArgs.All(IsWritten);
  }

  protected override bool VisitOneExpression(Expression expr, IASTVisitorContext context) {
    if (expr is QuantifierExpr quantifierExpr && systemModuleManager.Options.Get(CommonOptionBag.ContextualQuantifierDomains)) {
      InferQuantifierDomains(quantifierExpr);
    }
    if (expr is DatatypeUpdateExpr datatypeUpdateExpr) {
      // How a DatatypeUpdateExpr desugars depends on whether or not the expression is ghost, which hasn't been determined
      // yet. So, if there is a difference between the two, then pre-type resolution prepares two different resolved expressions.
      // The choice between these two is done in a later phase during resolution. For now, if there are two, we visit them both.
      // ASTVisitor arranges to visit ResolvedExpression, but we consider ResolvedCompiledExpression here.
      if (datatypeUpdateExpr.ResolvedCompiledExpression != datatypeUpdateExpr.ResolvedExpression) {
        VisitExpression(datatypeUpdateExpr.ResolvedCompiledExpression, context);
      }
    }
    return base.VisitOneExpression(expr, context);
  }

  protected override void PostVisitOneExpression(Expression expr, IASTVisitorContext context) {
    if (IsNewtypeArithmetic(expr)) {
      // Issue 105: the type of a literal or of an arithmetic operation of a newtype with member invariants is refined,
      // to "raw N" or N (see TypeRefinementVisitor.AddNewtypeArithmeticFlows); with nothing raw, it is N
      expr.UnnormalizedType = PreType2TypeUtil.PreType2RefinableType(expr.PreType);
      return;
    } else if (expr is ThisExpr && rawMemberInference?.ThisType(context) is { } thisType) {
      // Issue 105: every "this" in the member shares one type, which becomes "raw T" if the member is raw
      expr.UnnormalizedType = thisType;
      return;
    } else if (expr is LiteralExpr or ThisExpr) {
      // Note, for the LiteralExpr "null", we expect to get a possibly-null type, whereas for a reference-type ThisExpr, we expect
      // to get the non-null type. The .PreType of these two distinguish between those cases, because the latter has a .PrintablePreType
      // field that gives the non-null type.
      expr.Type = PreType2TypeUtil.PreType2FixedType(expr.PreType);
      return;
    } else if (expr is FunctionCallExpr functionCallExpr) {
      functionCallExpr.TypeApplication_AtEnclosingClass = functionCallExpr.PreTypeApplication_AtEnclosingClass.ConvertAll(PreType2TypeUtil.PreType2FixedType);
      if (BoundedCallables.IsCertify(functionCallExpr.Function)) {
        // Pre-types do not tell nat from int, and nat is the only int-based order a bounded type admits; nor do they
        // tell the arrow families apart, so the payload is refined from the function argument (issue 266).  The
        // call's type map comes from its static receiver, so that receiver carries both.
        var typeArgs = functionCallExpr.TypeApplication_AtEnclosingClass;
        if (typeArgs[0].NormalizeExpand() is IntType) {
          typeArgs[0] = systemModuleManager.Nat();
        }
        if (functionCallExpr.Receiver is StaticReceiverExpr { UnresolvedType: UserDefinedType { TypeArgs.Count: 2 } written } &&
            IsWritten(written.TypeArgs[0])) {
          // A written order is kept as written: refinement from the bound argument would otherwise replace the order
          // type that is the result of an argument-dependent order by its base type (issue 211)
          typeArgs[0] = written.TypeArgs[0];
        }
        typeArgs[1] = PreType2TypeUtil.PreType2RefinableType(functionCallExpr.PreTypeApplication_AtEnclosingClass[1]);
        functionCallExpr.Receiver.Type = new UserDefinedType(functionCallExpr.Receiver.Origin, BoundedCallables.TypeName,
          functionCallExpr.Function.EnclosingClass, functionCallExpr.TypeApplication_AtEnclosingClass);
      }
      functionCallExpr.TypeApplication_JustFunction = PreType2TypeUtil.Combine(functionCallExpr.TypeApplication_JustFunction,
        functionCallExpr.PreTypeApplication_JustFunction, true);
    } else if (expr is MemberSelectExpr memberSelectExpr) {
      memberSelectExpr.TypeApplicationAtEnclosingClass = memberSelectExpr.PreTypeApplicationAtEnclosingClass.ConvertAll(PreType2TypeUtil.PreType2FixedType);
      memberSelectExpr.TypeApplicationJustMember =
        PreType2TypeUtil.Combine(memberSelectExpr.TypeApplicationJustMember, memberSelectExpr.PreTypeApplicationJustMember, true);
    } else if (expr is ComprehensionExpr comprehensionExpr) {
      VisitVariableList(comprehensionExpr.BoundVars, false);
    } else if (expr is LetExpr letExpr) {
      VisitVariableList(letExpr.BoundVars, letExpr.Exact);
      foreach (var lhs in letExpr.LHSs) {
        VisitPattern(lhs, context);
      }
      if (letExpr.Exact && letExpr.RHSs.Count != 0 && letExpr.RHSs[0] is StmtExpr { LemmaBindingCall: { } lemmaBindingCall, E: LemmaResultExpr }) {
        // This let binds the results of a lemma (see LetExpr.LemmaBinding). The result expressions take the very type
        // arguments of the call statement, so that the call and the results it justifies cannot come to differ.
        var callSelection = (MemberSelectExpr)lemmaBindingCall.MethodSelect;
        foreach (var rhs in letExpr.RHSs) {
          var result = (LemmaResultExpr)(rhs is StmtExpr rhsStmtExpr ? rhsStmtExpr.E : rhs);
          result.TypeApplicationAtEnclosingClass = callSelection.TypeApplicationAtEnclosingClass;
          result.TypeApplicationJustMember = callSelection.TypeApplicationJustMember;
        }
      }
    } else if (expr is DatatypeValue datatypeValue) {
      // If the datatype has no type parameters, then .InferredTypeArgs.Count == .InferredPreTypeArgs.Count == 0.
      // If it has type parameters, say n of them, then:
      //     with Ctor(args),                 .InferredTypeArgs.Count == 0 and .InferredPreTypeArgs.Count == n
      //     with Dt<TArgs>.Ctor(args),       .InferredTypeArgs.Count == .InferredPreTypeArgs.Count == n
      //     with Dt.Ctor(args),              .InferredTypeArgs.Count == .InferredPreTypeArgs.Count == n where the .InferredTypeArgs are
      //                                      all InferredTypeProxy's.
      // Note that "TArgs" may contain types whose type arguments are InferredTypeProxy's; this happens if a type argument
      // in "TArgs" is given without its arguments
      Contract.Assert(datatypeValue.InferredTypeArgs.Count == 0 || datatypeValue.InferredTypeArgs.Count == datatypeValue.InferredPreTypeArgs.Count);
      if (datatypeValue.InferredTypeArgs.Any(typeArg => typeArg is InferredTypeProxy)) {
        Contract.Assert(datatypeValue.InferredTypeArgs.All(typeArg => typeArg is InferredTypeProxy));
      }
      var datatypeDecl = datatypeValue.Ctor.EnclosingDatatype;
      Contract.Assert(datatypeValue.InferredPreTypeArgs.Count == datatypeDecl.TypeArgs.Count);

      for (var i = 0; i < datatypeDecl.TypeArgs.Count; i++) {
        var actualPreType = datatypeValue.InferredPreTypeArgs[i];
        if (i < datatypeValue.InferredTypeArgs.Count) {
          var givenTypeOrProxy = datatypeValue.InferredTypeArgs[i];
          PreType2TypeUtil.Combine(givenTypeOrProxy, actualPreType, givenTypeOrProxy is TypeProxy);
        } else {
          datatypeValue.InferredTypeArgs.Add(PreType2TypeUtil.PreType2RefinableType(actualPreType));
        }
      }

    } else if (expr is ConversionExpr conversionExpr) {
      // Pre-types omit subset refinements, including total/no-reads arrow families.
      // A synthetic base view must recover them from its nominal source during refinement.
      PreType2TypeUtil.Combine(conversionExpr.ToType, conversionExpr.PreType, conversionExpr.IsBaseOperation);
      if (conversionExpr.IsBaseOperation && conversionExpr.PreType.Normalize() is DPreType { Decl: ArrowTypeDecl }) {
        // Combine can retain an explicit head, and Expression.Type normalizes away
        // outer proxies. Give this projection an owned target before parent flows
        // capture it, and share that target with its checked conversion type.
        var target = new TypeRefinementWrapper(conversionExpr.ToType.Normalize());
        conversionExpr.ToType = target;
        conversionExpr.UnnormalizedType = target;
      } else {
        expr.Type = conversionExpr.ToType;
      }
      return;
    }

    if (expr.PreType is MethodPreType) {
      expr.Type = new InferredTypeProxy();
      return;
    }

    // In what remains, we set the type of the expression in one of four ways:
    //   - The expression gets set to a fixed version of expr.PreType. For example, integer plus, which is
    //     always int, regardless of any subset type of the operands.
    //   - The expression gets set to a fixed subset type. For example, multiset selection returns a nat.
    //   - The expression type is fused directly with the type of some subexpression. This means that any
    //     later refinements of the type of the subexpression is immediately reflected in the type of the expression,
    //     without needing to set up any "flow". For example, the type of a ConcreteSyntaxExpression is fused
    //     with the type of its .ResolvedExpression.
    //   - The expression type gets set to a refinement-wrapper version of expr.PreType, specifically
    //     _bottom<expr.PreType> (that is, expr.PreType as a type with the strongest possible constraint).
    //     For example, IdentifierExpr, which gets a refinement-wrapper type (into which the type from the identifier's
    //     declaration will later flow).

    // Case: fuse the type
    if (expr is ConcreteSyntaxExpression { ResolvedExpression: { } resolvedExpression }) {
      expr.UnnormalizedType = resolvedExpression.UnnormalizedType;
      return;
    } else if (expr is StmtExpr stmtExpr) {
      expr.UnnormalizedType = stmtExpr.E.UnnormalizedType;
      return;
    }

    // Case: fixed subset type
    // The type of a multiplicity m[x] is nat also if the type of m is a newtype. Uses of it are checked against the
    // type that the context expects, since that type is not the type of m[x].
    if (expr is SeqSelectExpr { SelectOne: true, Seq: { Type: { } collectionType } } &&
        (collectionType.AsMultiSetType != null ||
         (collectionType.NormalizeToAncestorType().AsMultiSetType != null &&
          !systemModuleManager.Options.Get(CommonOptionBag.LegacyUncheckedNewtypeMultiplicity)))) {
      expr.UnnormalizedType = systemModuleManager.Nat();
      return;
    } else if (expr is SeqSelectExpr { SelectOne: false }) {
      expr.Type = PreType2TypeUtil.PreType2FixedType(expr.PreType);
      return;
    }

    // Case: fixed pre-type type
    if (expr is LiteralExpr or ThisExpr or UnaryExpr or BinaryExpr or NegationExpression or DisplayExpression or MapDisplayExpr or SeqUpdateExpr) {
      // Note, for the LiteralExpr "null", we expect to get a possibly-null type, whereas for a reference-type ThisExpr, we expect
      // to get the non-null type. The .PreType of these two distinguish between those cases, because the latter has a .PrintablePreType
      // field that gives the non-null type.
      expr.Type = PreType2TypeUtil.PreType2FixedType(expr.PreType);
      return;
    }

    if (expr is LocalsObjectExpression) {
      Contract.Assert(expr.Type != null); // Must already have been set to non-nullable object
      return;
    }

    // Case: refinement-wrapper pre-type type
    expr.UnnormalizedType = PreType2TypeUtil.PreType2RefinableType(expr.PreType);
  }

  /// <summary>
  /// Issue 105: whether "expr" is a literal, or a unary or binary operation, whose pre-type is a newtype with member
  /// invariants (a conversion and a type test are not). Its type is "raw N" if a value of "raw N" takes part, and N
  /// otherwise (see TypeRefinementVisitor.AddNewtypeArithmeticFlows).
  /// </summary>
  public static bool IsNewtypeArithmetic(Expression expr) {
    return expr is LiteralExpr or UnaryOpExpr or BinaryExpr &&
           expr.PreType?.Normalize() is DPreType { Decl: NewtypeDecl { InvariantTypeDecl: not null } };
  }

  private void VisitPattern<VT>(CasePattern<VT> casePattern, IASTVisitorContext context) where VT : class, IVariable {
    if (casePattern.Var != null) {
      PreType2TypeUtil.Combine(casePattern.Var.Type, casePattern.Var.PreType, false);
    }
    VisitExpression(casePattern.Expr, context);

    casePattern.Arguments?.ForEach(v => VisitPattern(v, context));
  }

  protected override bool VisitOneStatement(Statement stmt, IASTVisitorContext context) {
    if (stmt is VarDeclStmt varDeclStmt) {
      VisitVariableList(varDeclStmt.Locals, true);
    } else if (stmt is VarDeclPattern varDeclPattern) {
      VisitVariableList(varDeclPattern.LocalVars, true);
    } else if (stmt is ForLoopStmt forLoopStmt) {
      PreType2TypeUtil.Combine(forLoopStmt.LoopIndex.Type, forLoopStmt.LoopIndex.PreType, false);
    } else if (stmt is ForallStmt forallStmt) {
      VisitVariableList(forallStmt.BoundVars, false);
    }

    return base.VisitOneStatement(stmt, context);
  }

  protected override void PostVisitOneStatement(Statement stmt, IASTVisitorContext context) {
    if (stmt is VarDeclPattern varDeclPattern) {
      VisitPattern(varDeclPattern.LHS, context);
    } else if (stmt is SingleAssignStmt { Rhs: TypeRhs tRhs }) {
      Type rhsType;
      // convert the type of the RHS, which we expect to be a reference type, and then create the non-null version of it
      var udtConvertedFromPretype = (UserDefinedType)PreType2TypeUtil.PreType2FixedType(tRhs.PreType);
      Contract.Assert(udtConvertedFromPretype.IsRefType);
      if (tRhs is AllocateClass allocateClass) {
        // Fill in any missing type arguments in the user-supplied tRhs.EType.
        PreType2TypeUtil.Combine(allocateClass.Type, tRhs.PreType, false);
        rhsType = (UserDefinedType)allocateClass.Type;
        if (allocateClass.InitCall != null) {
          // We want the type of tRhs.InitCall.MethodSelect.Obj to be the same as what the "new" gives, but the previous
          // visitation of this MemberSelectExpr would have set it to the type obtained from the pre-type. Since the MemberSelectExpr
          // won't be visited again during type refinement, we set it here once and for all.
          allocateClass.InitCall.MethodSelect.Obj.UnnormalizedType = rhsType;
        }
      } else if (tRhs is AllocateArray allocateArray) {
        // In this case, we expect tRhs.PreType (and udtConvertedFromPretype) to be an array type
        var arrayPreType = (DPreType)tRhs.PreType.Normalize();
        Contract.Assert(arrayPreType.Decl is ArrayClassDecl);
        Contract.Assert(arrayPreType.Arguments.Count == 1);
        Contract.Assert(udtConvertedFromPretype.ResolvedClass is ArrayClassDecl);
        Contract.Assert(udtConvertedFromPretype.TypeArgs.Count == 1);

        // The user-supplied tRhs.EType may have some components that are more exact than what's in udtConvertedFromPretype, since
        // tRhs.EType may contain user-supplied subset types. But tRhs.EType may also be missing some type arguments altogether, because
        // they may have been omitted in the source text. The following has the effect of filling in any such missing components with
        // whatever was inferred during pre-type inference.
        PreType2TypeUtil.Combine(allocateArray.ElementType, arrayPreType.Arguments[0], false);
        var arrayTypeDecl = systemModuleManager.arrayTypeDecls[allocateArray.ArrayDimensions.Count];
        var rhsMaybeNullType = new UserDefinedType(stmt.Origin, arrayTypeDecl.Name, arrayTypeDecl, [allocateArray.ElementType]);
        rhsType = UserDefinedType.CreateNonNullType(rhsMaybeNullType);
      } else {
        throw new Cce.UnreachableException();
      }
      tRhs.Type = rhsType;

    } else if (stmt is AssignSuchThatStmt assignSuchThatStmt) {
      foreach (var lhs in assignSuchThatStmt.Lhss) {
        VisitExpression(lhs, context);
      }

    } else if (stmt is ProduceStmt produceStmt) {
      if (produceStmt.HiddenUpdate != null) {
        VisitStatement(produceStmt.HiddenUpdate, context);
      }

    } else if (stmt is CalcStmt calcStmt) {
      // The expression in each line has been visited, but pairs of those lines are then put together to
      // form steps. These steps (are always boolean, and) need to be visited, too. Their subexpressions
      // have already been visited, so it suffices to call PostVisitOneExpression (instead of VisitExpression)
      // here.
      foreach (var step in calcStmt.Steps) {
        PostVisitOneExpression(step, context);
      }
      PostVisitOneExpression(calcStmt.Result, context);
    }

    base.PostVisitOneStatement(stmt, context);
  }

  protected override void VisitExtendedPattern(ExtendedPattern pattern, IASTVisitorContext context) {
    switch (pattern) {
      case DisjunctivePattern disjunctivePattern:
        break;
      case LitPattern litPattern:
        PostVisitOneExpression(litPattern.OptimisticallyDesugaredLit, context);
        break;
      case IdPattern idPattern:
        if (idPattern.BoundVar != null) {
          // The type of a variable bound by a case pattern is refined by the flow that TypeRefinementVisitor sets up from
          // the match source (for a constructor argument, the declared type of the constructor's formal).
          PreType2TypeUtil.Combine(idPattern.BoundVar.Type, idPattern.BoundVar.PreType, true);
        }
        if (idPattern.ResolvedLit != null) {
          PostVisitOneExpression(idPattern.ResolvedLit, context);
        }
        break;
      default:
        Contract.Assert(false); // unexpected case
        break;
    }
    base.VisitExtendedPattern(pattern, context);
  }

}
