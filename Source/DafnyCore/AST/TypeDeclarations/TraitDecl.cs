#nullable enable
using System.Collections.Generic;
using Microsoft.Dafny.Auditor;
using System.Diagnostics.Contracts;
using System.Linq;

namespace Microsoft.Dafny;

public class TraitDecl : ClassLikeDecl {
  public override string WhatKind => "trait";
  public bool IsParent { set; get; }
  public override bool AcceptThis => true;

  [FilledInDuringResolution] public List<TraitDecl> TraitDeclsCanBeDowncastedTo = new();

  internal void SetUpAsReferenceType(bool isReferenceType) {
    // Note, it's important to set .NonNullTypeDecl first, before calling NewSelfSynonym(), since the latter will look at the former.
    Contract.Assert(NonNullTypeDecl == null); // SetUpAsReferenceType should be called only once
    if (isReferenceType) {
      NonNullTypeDecl = new NonNullTypeDecl(this);
    }

    this.NewSelfSynonym();
  }

  public override bool IsReferenceTypeDecl => NonNullTypeDecl != null;

  /// <summary>
  /// Whether a value of this trait records the newtype it was converted from, so that the "this" of a member of the
  /// trait is not replaced by the unconverted value (see Substituter).  False under the hidden
  /// --legacy-newtype-override-checks.  Set together with IsReferenceTypeDecl, before any substitution.
  /// </summary>
  [FilledInDuringResolution] public bool ValuesRecordNewtype { get; internal set; }

  /// <summary>
  /// This constructor creates a TraitDecl object. However, before the object really functions as a TraitDecl, it is necessary
  /// to call SetUpAsReferenceType, which sets .NonNullTypeDecl (if necessary) and calls NewSelfSynonym().
  /// </summary>
  [SyntaxConstructor]
  public TraitDecl(IOrigin origin, Name nameNode, ModuleDefinition enclosingModuleDefinition,
    List<TypeParameter> typeArgs, [Captured] List<MemberDecl> members, Attributes? attributes, bool isRefining, List<Type> traits)
    : base(origin, nameNode, attributes, typeArgs, enclosingModuleDefinition, members, traits) {
    IsRefining = isRefining;
  }

  public override bool IsRefining { get; }

  public override IEnumerable<Assumption> Assumptions(Declaration decl) {
    foreach (var assumption in base.Assumptions(this)) {
      yield return assumption;
    }

    if (Attributes.Find(Attributes, "termination") is { } ta && ta.Args.Count == 1 && LiteralExpr.IsFalse(ta.Args[0])) {
      yield return new Assumption(this, Origin, AssumptionDescription.HasTerminationFalseAttribute);
    }
  }

  // Given a trait declaration, returns the list of traits, direct subtraits or not, that this trait can downcast to,
  // using its type parameters only (no run-time information about the type available)
  // Used in backends that apply monomorphization
  public List<Type> DowncastableSubTraitsIfMonomorphized() {
    var downcastableTraits = new List<Type>();
    foreach (var subTrait in TraitDeclsCanBeDowncastedTo) {
      // Recovers which of the parent traits of the subTraits is the current trait declaration
      var parentTrait = subTrait.Traits.FirstOrDefault(t => t.AsTraitType == this);
      if (parentTrait is UserDefinedType { TypeArgs: var parentTypeArguments }) {
        var downcastType = CanDowncastIfMonomorphized(parentTypeArguments, subTrait);
        if (downcastType != null) {
          Add(downcastType);
          // A value can be tested for being a subtrait of the subtrait as well
          var instantiation = TypeParameter.SubstitutionMap(subTrait.TypeArgs, downcastType.TypeArgs);
          foreach (var indirect in subTrait.DowncastableSubTraitsIfMonomorphized()) {
            Add(indirect.Subst(instantiation));
          }
        }
      }
    }

    return downcastableTraits;

    void Add(Type type) {
      if (!downcastableTraits.Any(other => other.Equals(type))) {
        downcastableTraits.Add(type);
      }
    }
  }

  /// When traits generics are monomorphized, i.e. they are simply instantiated for every type for which they are used,
  /// it becomes impossible to express some downcasts in the target language. For example,
  /// trait SuperTrait {}
  /// trait SubTrait<T> extends SuperTrait {}
  /// Although it's possible to cast a SubTrait<int> to a SuperTrait, the other direction is not possible
  /// if traits are monomorphized, because there could be infinitely new traits depending on the generic argument,
  /// and traits only build a finite virtual dispatch table.
  /// This algorithm determines if there are enough type parameters in common so that the downcast can be known
  /// no matter what 
  public Type? CanDowncastIfMonomorphized(
    List<Type> parentTypeArguments, TraitDecl subTrait) {
    // Algorithm:
    // trait Sub<TC1, ...TCn> extends Parent<PT1, ...PTn>   where trait Parent<TP1, ...TPn>
    // Foreach type parameter in the parent TPi
    //   if PTi is some TCj, store the mapping TCj => TPi. We need only to store the first of such mapping
    //   If PTi is anything else, ok
    // End of the loop: if not all children type parameters were found, cancel
    // build the type Sub<TP...> by iterating on the type parameters TC.
    Contract.Assert(TypeArgs.Count == parentTypeArguments.Count);
    var mapping = new Dictionary<TypeParameter, Type>();
    for (var i = 0; i < TypeArgs.Count; i++) {
      var TP = TypeArgs[i];
      var maybeTc = parentTypeArguments[i];
      if (maybeTc is UserDefinedType { ResolvedClass: TypeParameter maybeTc2 }) {
        if (subTrait.TypeArgs.Contains(maybeTc2) && !mapping.ContainsKey(maybeTc2)) {
          mapping.Add(maybeTc2, new UserDefinedType(TP));
        }
      }
    }

    var allTypeParametersCovered = subTrait.TypeArgs.TrueForAll(
      tp => mapping.ContainsKey(tp));
    if (allTypeParametersCovered) {
      // Now we need to make sure that type characteristics are compatible
      var typeArgs = subTrait.TypeArgs.Select(tp => mapping[tp]).ToList();
      for (var i = 0; i < typeArgs.Count; i++) {
        var downcastTypeParam = subTrait.TypeArgs[i];
        var parentType = typeArgs[i];
        if (!IsCompatibleWith(parentType, downcastTypeParam)) {
          return null;
        }
      }

      var subTraitTypeDowncastable =
        new UserDefinedType(Token.NoToken, subTrait.Name, subTrait, typeArgs);
      return subTraitTypeDowncastable;
    }

    return null;
  }

  private static bool IsCompatibleWith(Type type, TypeParameter typeParameter) {
    return (typeParameter.Characteristics.EqualitySupport == TypeParameter.EqualitySupportValue.Unspecified ||
            type.SupportsEquality) && typeParameter.TypeBounds.TrueForAll(t => type.IsSubtypeOf(t, false, true));
  }
}