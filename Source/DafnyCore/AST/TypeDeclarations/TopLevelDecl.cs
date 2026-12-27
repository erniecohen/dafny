#nullable enable annotations
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Diagnostics.Contracts;
using System.Linq;
using Newtonsoft.Json;
using NJsonSchema.Converters;
using OmniSharp.Extensions.LanguageServer.Protocol.Models;

namespace Microsoft.Dafny;

[JsonConverter(typeof(JsonInheritanceConverter<TopLevelDecl>), "discriminator")]
public abstract class TopLevelDecl : Declaration, TypeParameter.ParentType {
  public abstract string WhatKind { get; }
  public string WhatKindAndName => $"{WhatKind} '{Name}'";
  public ModuleDefinition EnclosingModuleDefinition;
  public List<TypeParameter> TypeArgs;

  // Pure visibility views share a carrier with their source declaration. Semantic
  // clones, including refinements, have their own declaration identity.
  [FilledInDuringResolution, JsonIgnore]
  internal TopLevelDecl? CardinalityViewOf;

  // The actual declaration merged or cloned to create this specialization. This
  // is activated only by a program's selected replacement environment, not by
  // ordinary refinement or visibility canonicalization.
  [FilledInDuringResolution, JsonIgnore]
  internal TopLevelDecl? CardinalityRefinementBase;

  // Refinement parents that a replacement declaration cannot keep in its ordinary
  // inheritance list. These are analysis obligations, never logical AST children.
  [FilledInDuringResolution, JsonIgnore]
  internal ImmutableArray<Type> CardinalityParentObligations = ImmutableArray<Type>.Empty;

  // For a class or trait that refines one (notation `...`): how many of its parent traits, counted from
  // the front of the list, were taken from the declaration it refines.  The rest were written on the refining
  // declaration itself (--refinement-extends), and those are the ones to print after `...`.
  [FilledInDuringResolution, JsonIgnore]
  internal int ParentTraitsFromRefinementBase;
  [ContractInvariantMethod]
  void ObjectInvariant() {
    Contract.Invariant(Cce.NonNullElements(TypeArgs));
  }

  protected TopLevelDecl(Cloner cloner, TopLevelDecl original, ModuleDefinition enclosingModule) : base(cloner, original) {
    TypeArgs = original.TypeArgs.ConvertAll(cloner.CloneTypeParam);
    EnclosingModuleDefinition = enclosingModule;
    CardinalityParentObligations = original.CardinalityParentObligations.Select(cloner.CloneType).ToImmutableArray();
    // View identity and refinement ancestry are set only by their respective cloners.
  }

  [SyntaxConstructor]
  protected TopLevelDecl(IOrigin origin, Name nameNode,
    [BackEdge] ModuleDefinition enclosingModuleDefinition,
    List<TypeParameter> typeArgs, Attributes attributes)
    : base(origin, nameNode, attributes) {
    EnclosingModuleDefinition = enclosingModuleDefinition;
    TypeArgs = typeArgs;
  }

  public string FullDafnyName {
    get {
      if (Name == "_module") {
        return "";
      }

      if (Name == "_default") {
        return EnclosingModuleDefinition.FullDafnyName;
      }

      string n = EnclosingModuleDefinition.FullDafnyName;
      return (n.Length == 0 ? n : (n + ".")) + Name;
    }
  }
  public virtual string FullName {
    get {
      if (EnclosingModuleDefinition is null) {
        return Name;
      }
      return EnclosingModuleDefinition.FullName + "." + Name;
    }
  }
  public string FullSanitizedName {
    get {
      if (EnclosingModuleDefinition is null) {
        return SanitizedName;
      }
      return EnclosingModuleDefinition.SanitizedName + "." + SanitizedName;
    }
  }

  public string FullNameInContext(ModuleDefinition context) {
    if (EnclosingModuleDefinition == context) {
      return Name;
    } else {
      return EnclosingModuleDefinition.Name + "." + Name;
    }
  }

  /// <summary>
  /// Is added to the name in the target if another type would get the same name there. The code generators set it.
  /// </summary>
  internal virtual string TargetNameSuffix { get; set; } = "";

  public override string GetCompileName(DafnyOptions options) => base.GetCompileName(options) + TargetNameSuffix;

  public string GetFullCompileName(DafnyOptions options) {
    var externArgs = Attributes.FindExpressions(this.Attributes, "extern");
    if (!options.DisallowExterns && externArgs != null) {
      if (externArgs.Count == 2 && externArgs[0] is StringLiteralExpr && externArgs[1] is StringLiteralExpr) {
        return externArgs[0].AsStringLiteral() + "." + externArgs[1].AsStringLiteral();
      }
    }

    return options.Backend.GetCompileName(EnclosingModuleDefinition.TryToAvoidName,
      EnclosingModuleDefinition.GetCompileName(options), GetCompileName(options));
  }

  public TopLevelDecl ViewAsClass {
    get {
      if (this is NonNullTypeDecl) {
        return ((NonNullTypeDecl)this).Class;
      } else {
        return this;
      }
    }
  }

  /// <summary>
  /// Return the list of parent types of "this", where the type parameters
  /// of "this" have been instantiated by "typeArgs". For example, for a subset
  /// type, the return value is the RHS type, appropriately instantiated. As
  /// two other examples, given
  ///     class C<X> extends J<X, int>
  /// C.ParentTypes(real) = J<real, int>    // non-null types C and J
  /// C?.ParentTypes(real) = J?<real, int>  // possibly-null type C? and J?
  /// 
  /// If "includeTypeBounds" is "true", then for a type parameter, ParentTypes() returns the type bounds.
  /// </summary>
  public virtual List<Type> ParentTypes(List<Type> typeArgs, bool includeTypeBounds) {
    Contract.Requires(typeArgs != null);
    Contract.Requires(this.TypeArgs.Count == typeArgs.Count);
    return [];
  }

  public bool AllowsAllocation => true;
  public override IEnumerable<INode> Children => Enumerable.Empty<Node>();

  /// <summary>
  /// A top-level declaration is considered "essentially empty" if there is no way it could generate any resolution error
  /// other than introducing a duplicate name.
  /// </summary>
  public virtual bool IsEssentiallyEmpty() {
    return Attributes == null || TypeArgs.Count != 0;
  }
}