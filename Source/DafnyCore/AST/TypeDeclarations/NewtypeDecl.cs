using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;
using System.Numerics;
using Microsoft.Dafny.Auditor;

namespace Microsoft.Dafny;

public class NewtypeDecl : TopLevelDeclWithMembers, RevealableTypeDecl, RedirectingTypeDecl, IHasDocstring, ICanVerify {
  public override string WhatKind { get { return "newtype"; } }
  public override bool CanBeRevealed() { return true; }
  public PreType BasePreType;
  PreType RedirectingTypeDecl.BasePreType => BasePreType;
  public Type BaseType { get; set; } // null when refining

  /// <summary>
  /// Resolution-derived error metadata. Fresh declarations and clones start unmarked; this is not
  /// copied from an earlier resolution, and marking a cycle does not change BaseType or Var.Type.
  /// </summary>
  [FilledInDuringResolution] public bool IsCyclic { get; set; }
  public BoundVar Var { get; set; }  // can be null (if non-null, then object.ReferenceEquals(Var.Type, BaseType))
  public Expression Constraint { get; set; }  // is null iff Var is
  public SubsetTypeDecl.WKind WitnessKind { get; set; } = SubsetTypeDecl.WKind.CompiledZero;
  public Expression/*?*/ Witness { get; set; } // non-null iff WitnessKind is Compiled or Ghost
  [FilledInDuringResolution] public NativeType NativeType; // non-null for fixed-size representations (otherwise, use BigIntegers for integers)

  private bool? constraintIsCompilable = null;
  [FilledInDuringResolution]
  bool RedirectingTypeDecl.ConstraintIsCompilable {
    get {
      Contract.Assert(constraintIsCompilable != null);
      return (bool)constraintIsCompilable;
    }
    set {
      Contract.Assert(constraintIsCompilable == null);
      constraintIsCompilable = value;
    }
  }

  // Marks extended operations and equality behavior; reference freedom is checked for every newtype.
  [FilledInDuringResolution] public bool UseBaseReferenceCharacteristics;
  [FilledInDuringResolution] public bool InheritsBaseDefault;
  /// <summary>
  /// The default value of this type is that of its base type, witness included, since this type adds no constraint and
  /// the verifier checked that the base type has a default, not that the zero of the ancestor type is a value of it.
  /// </summary>
  public bool HasDefaultOfBaseType => Constraint == null && (InheritsBaseDefault || MovedHeaderClauses != null);

  /// <summary>
  /// The members that this newtype inherits from its base types as implementations of members of its parent traits.
  /// The verifier checks each against the trait's contract for the values of this newtype.  Empty under the hidden
  /// --legacy-newtype-override-checks.
  /// </summary>
  [FilledInDuringResolution] public List<InheritedNewtypeOverride> InheritedOverrides { get; set; } = [];

  [FilledInDuringResolution] public bool TargetTypeCoversAllBitPatterns; // "target complete" -- indicates that any bit pattern that can fill the target type is a value of the newtype

  public NewtypeDecl(IOrigin origin, Name nameNode, List<TypeParameter> typeParameters, ModuleDefinition enclosingModule,
    Type baseType,
    SubsetTypeDecl.WKind witnessKind, Expression witness, List<Type> parentTraits, List<MemberDecl> members, Attributes attributes, bool isRefining)
    : base(origin, nameNode, enclosingModule, typeParameters, members, attributes, parentTraits) {
    Contract.Requires(origin != null);
    Contract.Requires(nameNode != null);
    Contract.Requires(enclosingModule != null);
    Contract.Requires((witnessKind == SubsetTypeDecl.WKind.Compiled || witnessKind == SubsetTypeDecl.WKind.Ghost) == (witness != null));
    Contract.Requires(members != null);
    BaseType = baseType;
    Witness = witness;
    IsRefining = isRefining;
    WitnessKind = witnessKind;
    this.NewSelfSynonym();
  }
  public NewtypeDecl(IOrigin origin, Name nameNode, List<TypeParameter> typeParameters, ModuleDefinition enclosingModule,
    BoundVar bv, Expression constraint,
    SubsetTypeDecl.WKind witnessKind, Expression witness, List<Type> parentTraits, List<MemberDecl> members, Attributes attributes, bool isRefining)
    : base(origin, nameNode, enclosingModule, typeParameters, members, attributes, parentTraits) {
    Contract.Requires(origin != null);
    Contract.Requires(nameNode != null);
    Contract.Requires(enclosingModule != null);
    Contract.Requires(bv != null && bv.Type != null);
    Contract.Requires((witnessKind == SubsetTypeDecl.WKind.Compiled || witnessKind == SubsetTypeDecl.WKind.Ghost) == (witness != null));
    Contract.Requires(members != null);
    BaseType = bv.Type;
    Var = bv;
    IsRefining = isRefining;
    Constraint = constraint;
    Witness = witness;
    WitnessKind = witnessKind;
    this.NewSelfSynonym();
  }

  public override bool IsRefining { get; }

  public override IEnumerable<Assumption> Assumptions(Declaration decl) {
    return base.Assumptions(this).Concat(AssumptionsWithin(Constraint, Witness));
  }

  public override IEnumerable<INode> Children =>
    Util.IgnoreNulls<Node>(Constraint, Witness).Concat(base.Children);

  /// <summary>
  /// Issue 105: the clauses of a newtype header in the old syntax, "newtype N = x: B | P(x) witness w", where the
  /// newtype has member invariants, declared or inherited, under --member-invariants. They are sugar for the member
  /// form (section 3.5 of the plan): the constraint is a conjunct of the invariants, and the witness clause gives the
  /// witness of the type with its invariants, its default included. Its InvariantTypeDecl takes them over when it is
  /// made (see TakeHeaderClauses), and the newtype itself, "raw N", is then the base type with no constraint.
  /// </summary>
  public record HeaderClauses(BoundVar Var, Expression Constraint, SubsetTypeDecl.WKind WitnessKind, Expression Witness);

  /// <summary>
  /// The clauses that the InvariantTypeDecl took over, or null. Kept as written, for the printer, the cloner and
  /// refinement, which use WrittenVar, WrittenConstraint, WrittenWitnessKind and WrittenWitness.
  /// </summary>
  public HeaderClauses MovedHeaderClauses { get; private set; }

  public BoundVar WrittenVar => MovedHeaderClauses != null ? MovedHeaderClauses.Var : Var;
  public Expression WrittenConstraint => MovedHeaderClauses != null ? MovedHeaderClauses.Constraint : Constraint;
  public SubsetTypeDecl.WKind WrittenWitnessKind => MovedHeaderClauses?.WitnessKind ?? WitnessKind;
  public Expression WrittenWitness => MovedHeaderClauses != null ? MovedHeaderClauses.Witness : Witness;

  /// <summary>
  /// Issue 105: give up the constraint and witness clauses of the header, if it has any, to the InvariantTypeDecl
  /// being made for this newtype, before either is resolved, and return them (or null).
  /// </summary>
  public HeaderClauses TakeHeaderClauses() {
    if (MovedHeaderClauses == null && (Var != null || WitnessKind != SubsetTypeDecl.WKind.CompiledZero)) {
      MovedHeaderClauses = new HeaderClauses(Var, Constraint, WitnessKind, Witness);
      Var = null;
      Constraint = null;
      WitnessKind = SubsetTypeDecl.WKind.CompiledZero;
      Witness = null;
    }
    return MovedHeaderClauses;
  }

  public Type ConcreteBaseType(List<Type> typeArguments) {
    Contract.Requires(TypeArgs.Count == typeArguments.Count);
    if (typeArguments.Count == 0) {
      // this optimization seems worthwhile
      return BaseType;
    }
    var subst = TypeParameter.SubstitutionMap(TypeArgs, typeArguments);
    return BaseType.Subst(subst);
  }

  /// <summary>
  /// Return .BaseType instantiated with "typeArgs", but only look at the part of .BaseType that is in scope.
  /// </summary>
  public Type RhsWithArgument(List<Type> typeArgs) {
    Contract.Requires(typeArgs != null);
    Contract.Requires(typeArgs.Count == TypeArgs.Count);
    var baseType = ConcreteBaseType(typeArgs);
    var scope = Type.GetScope();
    var rtd = baseType.AsRevealableType;
    if (rtd != null) {
      Contract.Assume(rtd.AsTopLevelDecl.IsVisibleInScope(scope));
      if (!rtd.IsRevealedInScope(scope)) {
        // Preserve the instantiated base's arguments, which may differ from this newtype's arguments.
        return rtd.SelfSynonym(baseType.TypeArgs);
      }
    }
    return baseType;
  }

  public TopLevelDecl AsTopLevelDecl => this;
  public TypeDeclSynonymInfo SynonymInfo { get; set; }

  private IndDatatypeDecl.ES equalitySupport = IndDatatypeDecl.ES.NotYetComputed;

  public IndDatatypeDecl.ES EqualitySupport {
    get {
      if (equalitySupport == IndDatatypeDecl.ES.NotYetComputed) {
        var thingsChanged = false;
        if (ModuleResolver.SurelyNeverSupportEquality(BaseType)) {
          equalitySupport = IndDatatypeDecl.ES.Never;
        } else {
          ModuleResolver.DetermineEqualitySupportType(BaseType, ref thingsChanged);
          equalitySupport = IndDatatypeDecl.ES.ConsultTypeArguments;
        }
      }

      return equalitySupport;
    }
  }

  string RedirectingTypeDecl.Name { get { return Name; } }
  IOrigin RedirectingTypeDecl.Tok { get { return Origin; } }
  Attributes RedirectingTypeDecl.Attributes { get { return Attributes; } }
  ModuleDefinition RedirectingTypeDecl.Module { get { return EnclosingModuleDefinition; } }
  BoundVar RedirectingTypeDecl.Var { get { return Var; } }
  Expression RedirectingTypeDecl.Constraint { get { return Constraint; } }
  SubsetTypeDecl.WKind RedirectingTypeDecl.WitnessKind { get { return WitnessKind; } }
  Expression RedirectingTypeDecl.Witness { get { return Witness; } }
  VerificationIdGenerator RedirectingTypeDecl.IdGenerator { get { return IdGenerator; } }

  public bool ContainsHide { get; set; }

  bool ICodeContext.IsGhost {
    get { throw new NotSupportedException(); }  // if .IsGhost is needed, the object should always be wrapped in an CodeContextWrapper
  }
  List<TypeParameter> ICodeContext.TypeArgs => TypeArgs;
  List<Formal> ICodeContext.Ins => [];
  ModuleDefinition IASTVisitorContext.EnclosingModule { get { return EnclosingModuleDefinition; } }
  bool ICodeContext.MustReverify { get { return false; } }
  bool ICodeContext.AllowsNontermination { get { return false; } }
  CodeGenIdGenerator ICodeContext.CodeGenIdGenerator => CodeGenIdGenerator;
  string ICallable.NameRelativeToModule { get { return Name; } }
  Specification<Expression> ICallable.Decreases {
    get {
      // The resolver checks that a NewtypeDecl sits in its own SSC in the call graph.  Therefore,
      // the question of what its Decreases clause is should never arise.
      throw new Cce.UnreachableException();
    }
  }
  bool ICallable.InferredDecreases {
    get { throw new Cce.UnreachableException(); }  // see comment above about ICallable.Decreases
    set { throw new Cce.UnreachableException(); }  // see comment above about ICallable.Decreases
  }

  public override bool AcceptThis => true;

  public override bool IsEssentiallyEmpty() {
    // A "newtype" is not considered "essentially empty", because it always has a parent type to be resolved.
    return false;
  }

  public string GetTriviaContainingDocstring() {
    if (GetStartTriviaDocstring(out var triviaFound)) {
      return triviaFound;
    }

    foreach (var token in OwnedTokens) {
      if (token.val == "=") {
        if ((token.Prev.TrailingTrivia + token.LeadingTrivia).Trim() is { } tentativeTrivia1 and not "") {
          return tentativeTrivia1;
        }
      }
    }

    if (EndToken.TrailingTrivia.Trim() is { } tentativeTrivia and not "") {
      return tentativeTrivia;
    }

    return null;
  }

  public ModuleDefinition ContainingModule => EnclosingModuleDefinition;
  public bool ShouldVerify => true; // This could be made more accurate
  public string Designator => WhatKind;
}

public class NativeType {
  public string Name;
  public BigInteger LowerBound;
  public BigInteger UpperBound;
  public int Bitwidth;  // for unassigned types, this shows the number of bits in the type; else is 0
  public enum Selection { Byte, SByte, UShort, Short, UInt, Int, Number, ULong, Long, UDoubleLong, DoubleLong }
  public Selection Sel;
  public NativeType(string Name, BigInteger LowerBound, BigInteger UpperBound, int bitwidth, Selection sel) {
    Contract.Requires(Name != null);
    Contract.Requires(0 <= bitwidth && (bitwidth == 0 || LowerBound == 0));
    this.Name = Name;
    this.LowerBound = LowerBound;
    this.UpperBound = UpperBound;
    this.Bitwidth = bitwidth;
    this.Sel = sel;
  }

  public Selection? UnsignedCounterpart() {
    switch (Sel) {
      case Selection.SByte: return Selection.Byte;
      case Selection.Short: return Selection.UShort;
      case Selection.Int: return Selection.UInt;
      case Selection.Long: return Selection.ULong;
      default:
        return null;
    }
  }
}

public interface RevealableTypeDecl {
  TopLevelDecl AsTopLevelDecl { get; }
  TypeDeclSynonymInfo SynonymInfo { get; set; }
}