#nullable enable
using System.Collections.Generic;
using System.Linq;
using Bpl = Microsoft.Boogie;

namespace Microsoft.Dafny {
  /// <summary>
  /// The override checks of the members that a newtype inherits from its base types
  /// (https://github.com/erniecohen/dafny/issues/991).
  ///
  /// In
  ///     trait Tr { lemma L() ensures P(this) }
  ///     newtype Q extends Tr = int { lemma L() { ... } }
  ///     newtype QQ extends Tr = Q
  /// the implementation of "Tr.L" for a value of "QQ" is "Q.L", called on "this as Q".  The override check of "Q.L"
  /// is for a trait value converted from "Q".  A trait value converted from "QQ" is another value, about which "P" may
  /// say something else.  So the check is made again for "QQ", as if "QQ" declared the member itself, with the contract
  /// of "Q.L" for the receiver "this as Q":
  ///     newtype QQ extends Tr = Q { lemma L() ensures the postcondition of (this as Q).L() { (this as Q).L(); } }
  /// That declaration is made here, for the check only.  Its override check is the one of any other member, except that
  /// errors are reported at "QQ" and name the member.
  /// </summary>
  public partial class BoogieGenerator {
    /// <summary>
    /// The override check being translated: "Check" is the member made for it, "Specifications" rewrites an expression
    /// over the parameters of "Entry.Overriding" to one over those of "Check", and "Reverify" is whether a refining
    /// module makes the check for a copy of "Newtype".
    /// </summary>
    private sealed record InheritedOverrideCheck(NewtypeDecl Newtype, InheritedNewtypeOverride Entry, MemberDecl Check,
      Substituter Specifications, bool Reverify);

    /// <summary>
    /// Non-null while translating the override check of a member that a newtype inherits.
    /// </summary>
    private InheritedOverrideCheck? inheritedOverrideCheck;

    private FunctionCallSubstituter OverrideSubstituter(Dictionary<IVariable, Expression> substMap,
      Dictionary<TypeParameter, Type> typeMap, TopLevelDecl trait, TopLevelDecl implementation) {
      return new FunctionCallSubstituter(substMap, typeMap, (TraitDecl)trait, (TopLevelDeclWithMembers)implementation,
        options.Get(CommonOptionBag.LegacyResolverChecks));
    }

    private void AddInheritedNewtypeOverrides(NewtypeDecl newtype) {
      // The prefix lemmas of inherited extreme lemmas are checked where those in the base type are
      var prefixLemmas = newtype.InheritedOverrides
        .Where(entry => entry is { Overriding: ExtremeLemma, Overridden: ExtremeLemma } && MustCheckPrefixOverride(((ExtremeLemma)entry.Overriding).PrefixLemma))
        .Select(entry => new InheritedNewtypeOverride(((ExtremeLemma)entry.Overriding).PrefixLemma, ((ExtremeLemma)entry.Overridden).PrefixLemma));
      foreach (var entry in newtype.InheritedOverrides.Concat(prefixLemmas)) {
        if (!VisibleInScope(entry.Overriding) || !VisibleInScope(entry.Overridden)) {
          // The module being verified does not know the members; the check is made with the newtype's module.
          continue;
        }
        var reverify = MustReverifyInheritedNewtypeOverride(newtype, entry, options);
        var check = MakeInheritedOverrideCheck(newtype, entry, reverify);
        var oldDeclaration = CurrentDeclaration;
        var oldFuelContext = fuelContext;
        CurrentDeclaration = check.Check;
        fuelContext = FuelSetting.NewFuelContext(check.Check);
        inheritedOverrideCheck = check;

        if (check.Check is Function overridingFunction && options.Get(CommonOptionBag.AdditionalAxioms)) {
          currentModule = newtype.EnclosingModuleDefinition;
          codeContext = overridingFunction;
          var overriddenFunction = overridingFunction.OverriddenFunction;
          sink.AddTopLevelDeclaration(FunctionOverrideAxiom(overriddenFunction, overridingFunction));
          if (!overriddenFunction.IsFuelAware() && ((Function)entry.Overriding).IsFuelAware()) {
            sink.AddTopLevelDeclaration(FunctionOverrideAxiom(overriddenFunction, overridingFunction, callLayer: true));
          }
          Reset();
        }

        if (InheritedOverrideInVerificationScope(newtype, reverify) &&
            !filesWhereOnlyMembersAreVerified.Contains(newtype.Origin.Uri)) {
          if (check.Check is Function function) {
            IsAllocContext = new IsAllocContext(options, true);
            AddFunctionOverrideCheckImpl(function);
            IsAllocContext = null;
          } else {
            var method = (MethodOrConstructor)check.Check;
            var procedure = AddMethod(method, MethodTranslationKind.OverrideCheck);
            sink.AddTopLevelDeclaration(procedure);
            AddMethodOverrideCheckImpl(method, procedure);
          }
        }

        inheritedOverrideCheck = null;
        fuelContext = oldFuelContext;
        CurrentDeclaration = oldDeclaration;
      }
    }

    private bool InheritedOverrideInVerificationScope(NewtypeDecl newtype, bool reverify) {
      if (InVerificationScope((Declaration)newtype) || AddedInvariantsInVerificationScope(newtype)) {
        return true;
      }
      var module = newtype.EnclosingModuleDefinition;
      return reverify && !module.IsFacade && module.ShouldVerify(program.Compilation) &&
             newtype.IsVisibleInScope(verificationScope);
    }

    /// <summary>
    /// Whether the refining module that copied "newtype" from its refinement base must check the inherited override
    /// "entry" itself, for the reasons given at MustReverifyInheritedOverrideCheck: the base did not check the same
    /// override against the same contract.
    /// </summary>
    private static bool MustReverifyInheritedNewtypeOverride(NewtypeDecl newtype, InheritedNewtypeOverride entry, DafnyOptions options) {
      var module = newtype.EnclosingModuleDefinition;
      if (options.Get(CommonOptionBag.LegacyElidedOverrideChecks) || !newtype.Origin.IsInherited(module)) {
        return false;
      }
      if (entry is { Overriding: PrefixLemma overriding, Overridden: PrefixLemma overridden }) {
        entry = new InheritedNewtypeOverride(overriding.ExtremeLemma, overridden.ExtremeLemma);
      }
      var baseEntry = (newtype.CardinalityRefinementBase as NewtypeDecl)?.InheritedOverrides
        .Find(candidate => candidate.Overriding.Name == entry.Overriding.Name);
      return baseEntry == null ||
             !IsUnchangedCopy(entry.Overriding, baseEntry.Overriding) || !IsUnchangedCopy(entry.Overridden, baseEntry.Overridden);

      bool IsUnchangedCopy(MemberDecl member, MemberDecl baseMember) {
        return member.EnclosingClass.EnclosingModuleDefinition != module
          ? member == baseMember
          : member.Origin.IsInherited(module) && RefinementBaseCounterpart(member) == baseMember;
      }
    }

    private static bool MustReverifyInheritedNewtypeOverrides(Declaration copy, DafnyOptions options) {
      return copy is NewtypeDecl newtype &&
             newtype.InheritedOverrides.Any(entry => MustReverifyInheritedNewtypeOverride(newtype, entry, options));
    }

    /// <summary>
    /// The member that "newtype" would declare to override "entry.Overridden" by calling "entry.Overriding" on "this",
    /// converted to its base type.  It has fresh parameters, and is not a member of "newtype".
    /// </summary>
    private static InheritedOverrideCheck MakeInheritedOverrideCheck(NewtypeDecl newtype, InheritedNewtypeOverride entry, bool reverify) {
      var origin = newtype.Origin;
      var overriding = entry.Overriding;
      var callable = (ICallable)overriding;
      var self = new ThisExpr(newtype);
      var receiver = FunctionCallSubstituter.InheritedReceiver(newtype, overriding, self);

      var typeMap = TypeParameter.SubstitutionMap(overriding.EnclosingClass.TypeArgs, receiver.Type.TypeArgs);
      var typeParameters = callable.TypeArgs.ConvertAll(parameter =>
        new TypeParameter(origin, parameter.NameNode, parameter.VarianceSyntax, parameter.Characteristics, []) {
          PositionalIndex = parameter.PositionalIndex
        });
      foreach (var (parameter, copy) in callable.TypeArgs.Zip(typeParameters)) {
        typeMap.Add(parameter, new UserDefinedType(copy));
      }
      foreach (var (parameter, copy) in callable.TypeArgs.Zip(typeParameters)) {
        copy.TypeBounds = parameter.TypeBounds.ConvertAll(bound => bound.Subst(typeMap));
      }

      var substMap = new Dictionary<IVariable, Expression>();
      Formal CopyFormal(Formal formal) {
        var copy = new Formal(origin, formal.NameNode, formal.Type.Subst(typeMap), formal.InParam, formal.IsGhost, null, null,
          formal.IsOld, formal.IsNameOnly, formal.IsOlder, formal.NameForCompilation);
        substMap.Add(formal, Expression.CreateIdentExpr(copy));
        return copy;
      }
      var ins = callable.Ins.ConvertAll(CopyFormal);
      var specifications = new Substituter(receiver, substMap, typeMap);
      List<AttributedExpression> Conditions(List<AttributedExpression> conditions) => conditions.ConvertAll(condition =>
        new AttributedExpression(specifications.Substitute(condition.E), specifications.SubstAttributes(condition.Attributes)));
      Specification<Expression> Decreases() => new(callable.Decreases.Expressions?.ConvertAll(specifications.Substitute), null);

      MemberDecl check;
      if (overriding is Function function) {
        var result = function.Result == null ? null : CopyFormal(function.Result);
        var resultType = function.ResultType.Subst(typeMap);
        var attributes = CheckAttributes(specifications.SubstAttributes(function.Attributes));
        check = function is TwoStateFunction
          ? new TwoStateFunction(origin, function.NameNode, false, function.IsOpaque, typeParameters, ins, result, resultType,
            Conditions(function.Req), specifications.SubstSpecFrameExpr(function.Reads), Conditions(function.Ens), Decreases(),
            null, attributes, null)
          : new Function(origin, function.NameNode, false, function.IsGhost, function.IsOpaque, typeParameters, ins, result, resultType,
            Conditions(function.Req), specifications.SubstSpecFrameExpr(function.Reads), Conditions(function.Ens), Decreases(),
            null, null, null, attributes, null);
        ((Function)check).OverriddenFunction = (Function)entry.Overridden;
      } else {
        var method = (MethodOrConstructor)overriding;
        var outs = method.Outs.ConvertAll(CopyFormal);
        var reads = specifications.SubstSpecFrameExpr(method.Reads);
        var modifies = specifications.SubstSpecFrameExpr(method.Mod);
        var attributes = CheckAttributes(specifications.SubstAttributes(method.Attributes));
        check = method switch {
          TwoStateLemma => new TwoStateLemma(origin, method.NameNode, false, typeParameters, ins, outs,
            Conditions(method.Req), reads, modifies, Conditions(method.Ens), Decreases(), null, attributes, null),
          { IsLemmaLike: true } => new Lemma(origin, method.NameNode, false, typeParameters, ins, outs,
            Conditions(method.Req), reads, modifies, Conditions(method.Ens), Decreases(), null, attributes, null),
          _ => new Method(origin, method.NameNode, attributes, false, method.IsGhost, typeParameters, ins,
            Conditions(method.Req), Conditions(method.Ens), reads, Decreases(), outs, modifies, null, null)
        };
        ((MethodOrConstructor)check).OverriddenMethod = (Method)entry.Overridden;
      }
      check.EnclosingClass = newtype;
      check.OverriddenMember = entry.Overridden;
      check.IsRawMember = newtype.InvariantTypeDecl != null && (overriding.IsRawMember || entry.Overridden.IsRawMember);
      check.InheritVisibility(newtype, false);
      typeParameters.ForEach(parameter => parameter.Parent = (TypeParameter.ParentType)check);
      return new InheritedOverrideCheck(newtype, entry, check, specifications, reverify);

      // The attributes set the resources of the check.  Whether the inherited member is verified says nothing about
      // the newtype, which has its own {:verify}.
      Attributes? CheckAttributes(Attributes? inherited) {
        Attributes? result = null;
        foreach (var attribute in inherited.AsEnumerable().Reverse()) {
          if (attribute.Name is not ("verify" or "only")) {
            result = new Attributes(attribute.Origin, attribute.Name, attribute.Args, result);
          }
        }
        return Attributes.Find(newtype.Attributes, "verify") is { } verify
          ? new Attributes(verify.Origin, verify.Name, verify.Args, result) : result;
      }
    }

    /// <summary>
    /// "inheritedOverrideCheck.Check" is a member without a body.  Its result is that of the inherited function, "Q.F"
    /// above, called on "this as Q".  Its precondition, which is that of "Q.F", has been checked.
    /// </summary>
    private void AssumeResultOfInheritedFunction(Function check, Formal result, BoogieStmtListBuilder builder, ExpressionTranslator etran) {
      var overriding = (Function)inheritedOverrideCheck!.Entry.Overriding;
      var receiver = FunctionCallSubstituter.InheritedReceiver(inheritedOverrideCheck.Newtype, overriding, new ThisExpr(inheritedOverrideCheck.Newtype));
      var call = new FunctionCallExpr(check.Origin, overriding.NameNode, receiver, Token.NoToken, Token.NoToken,
        check.Ins.ConvertAll(formal => Expression.CreateIdentExpr(formal))) {
        Function = overriding,
        Type = check.ResultType,
        TypeApplication_AtEnclosingClass = receiver.Type.TypeArgs.ToList(),
        TypeApplication_JustFunction = check.TypeArgs.ConvertAll(parameter => (Type)new UserDefinedType(parameter))
      };
      var equality = new BinaryExpr(check.Origin, BinaryExpr.Opcode.Eq, call, Expression.CreateIdentExpr(result)) {
        ResolvedOp = BinaryExpr.ResolvedOpcode.EqCommon,
        Type = Type.Bool
      };
      builder.Add(TrAssumeCmd(check.Origin, etran.CanCallAssumptionForVerification(call)));
      builder.Add(TrAssumeCmd(check.Origin, etran.TrExpr(equality)));
    }

    /// <summary>
    /// Under --modular-termination, a caller of the trait member passes callbacks under the bounds that member gives
    /// them, and the inherited member runs them under its own.  An override cannot declare such a bound, so in its
    /// own type the two are the same, but they are evaluated for different receivers here.
    /// </summary>
    private void AddInheritedCallbackBoundChecks(ICallable original, ICallable overryd, BoogieStmtListBuilder builder,
      ExpressionTranslator etran, Dictionary<IVariable, Expression> substMap, Dictionary<TypeParameter, Type> typeMap) {
      var substituter = OverrideSubstituter(substMap, typeMap, ((MemberDecl)overryd).EnclosingClass, ((MemberDecl)original).EnclosingClass);
      for (var i = 0; i < overryd.Ins.Count; i++) {
        if (CallbackBound(overryd, i) is { } traitBound && InheritedBound(CallbackBound((ICallable)inheritedOverrideCheck!.Entry.Overriding, i)) is { } bound) {
          AddOverrideTerminationChk(original, overryd, bound, traitBound.ConvertAll(substituter.SubstituteDecreases),
            builder, etran, substMap, typeMap, overryd.Ins[i]);
        }
      }
    }

    private List<Expression>? InheritedBound(List<Expression>? bound) {
      return bound?.ConvertAll(inheritedOverrideCheck!.Specifications.Substitute);
    }

    private ProofObligationDescription DescribeInheritedOverride(ProofObligationDescription description) {
      return inheritedOverrideCheck == null ? description
        : new InheritedOverrideObligation(description, inheritedOverrideCheck.Newtype, inheritedOverrideCheck.Entry);
    }
  }
}
