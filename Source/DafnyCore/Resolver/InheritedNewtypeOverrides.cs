#nullable enable
using System.Collections.Generic;
using System.Linq;

namespace Microsoft.Dafny;

/// <summary>
/// A newtype that extends a trait may inherit the implementation of a trait member from its base type, which is a
/// newtype with a member "Overriding" that overrides "Overridden", the member of the trait
/// (https://github.com/erniecohen/dafny/issues/991).
/// </summary>
public record InheritedNewtypeOverride(MemberDecl Overriding, MemberDecl Overridden) {
  /// <summary>
  /// The types to convert "this" of "newtype" to, one after the other, to get the receiver of a member of "owner" that
  /// "newtype" inherits from its base types: the first base type that is "owner" or, if "owner" is a trait, extends it,
  /// and then "owner".  The types are in terms of the type parameters of "newtype".  Null if there is no such base type.
  /// </summary>
  public static List<UserDefinedType>? ReceiverTypes(NewtypeDecl newtype, TopLevelDeclWithMembers owner) {
    var type = (Type)UserDefinedType.FromTopLevelDecl(newtype.Origin, newtype);
    while (type is UserDefinedType { ResolvedClass: NewtypeDecl { BaseType: not null } derived } derivedType) {
      type = derived.ConcreteBaseType(derivedType.TypeArgs).NormalizeExpand();
      if (type is UserDefinedType { ResolvedClass: TopLevelDeclWithMembers baseDecl } baseType) {
        if (baseDecl == owner) {
          return [baseType];
        }
        if (owner is TraitDecl && baseDecl.HeadDerivesFrom(owner)) {
          return [baseType, baseType.AsParentType(owner)];
        }
      }
    }
    return null;
  }
}

public partial class ModuleResolver {
  /// <summary>
  /// Record the overrides that each newtype inherits from its base types for the traits it extends.  The override check
  /// of such a member in the base type is for values of the base type only, so the verifier checks it again for the
  /// newtype.  This runs after type inference, which may find the base type.
  /// </summary>
  private void ComputeInheritedNewtypeOverrides(NewtypeDecl newtype) {
    newtype.InheritedOverrides = [];
    if (newtype.Traits.Count == 0 || Options.Get(CommonOptionBag.LegacyNewtypeOverrideChecks)) {
      return;
    }
    var ancestors = newtype.TraitAncestors();
    foreach (var (name, member) in GetClassMembers(newtype)) {
      if (member.EnclosingClass == newtype || member.IsStatic || member is not (Function or MethodOrConstructor) ||
          member is PrefixPredicate or PrefixLemma ||
          member.EnclosingClass is TraitDecl trait && ancestors.Contains(trait)) {
        continue;
      }
      // All of these are among the members that "member" overrides, so one of them overrides the others.
      var overriddenMembers = newtype.ParentTraitHeads
        .Select(head => GetClassMembers(head).GetValueOrDefault(name))
        .Where(candidate => candidate != null && member.Overrides(candidate)).ToList();
      if (overriddenMembers.Find(candidate => overriddenMembers.TrueForAll(candidate!.Overrides)) is { } overridden) {
        AddInheritedNewtypeOverride(newtype, new InheritedNewtypeOverride(member, overridden));
      }
    }
  }

  private void AddInheritedNewtypeOverride(NewtypeDecl newtype, InheritedNewtypeOverride entry) {
    var overriding = entry.Overriding;
    var description = $"newtype '{newtype.Name}' inherits {overriding.WhatKind} '{overriding.Name}' from " +
                      $"{overriding.EnclosingClass.WhatKind} '{overriding.EnclosingClass.Name}' as its implementation of " +
                      $"'{entry.Overridden.EnclosingClass.Name}.{overriding.Name}'";
    var hidden = new[] { overriding, entry.Overridden }.FirstOrDefault(member =>
      !member.IsVisibleInScope(moduleInfo.VisibilityScope) || !member.EnclosingClass.IsVisibleInScope(moduleInfo.VisibilityScope));
    if (hidden != null) {
      reporter.Error(MessageSource.Resolver, newtype.Origin,
        $"{description}, but '{hidden.EnclosingClass.Name}.{hidden.Name}' is not visible here, so its contract cannot be checked for '{newtype.Name}'; " +
        $"export it from module '{hidden.EnclosingClass.EnclosingModuleDefinition.Name}'");
      return;
    }
    var receiverTypes = InheritedNewtypeOverride.ReceiverTypes(newtype, (TopLevelDeclWithMembers)overriding.EnclosingClass);
    if (receiverTypes == null || !SameSignature(entry, receiverTypes.Last(), newtype)) {
      reporter.Error(MessageSource.Resolver, newtype.Origin,
        $"{description}, but the two have different types for the type arguments that '{newtype.Name}' gives to its base type and to its parent traits");
      return;
    }
    newtype.InheritedOverrides.Add(entry);
  }

  /// <summary>
  /// Whether the signature of the inherited member, instantiated through the base type, is that of the trait member,
  /// instantiated through the parent traits of "newtype".  The members agree in everything but these instantiations,
  /// which the resolver checked where the base type, or its parent, declares the override.
  /// </summary>
  private static bool SameSignature(InheritedNewtypeOverride entry, UserDefinedType receiverType, NewtypeDecl newtype) {
    var overriding = (ICallable)entry.Overriding;
    var overridden = (ICallable)entry.Overridden;
    var overridingMap = TypeParameter.SubstitutionMap(entry.Overriding.EnclosingClass.TypeArgs, receiverType.TypeArgs);
    var overriddenMap = new Dictionary<TypeParameter, Type>(newtype.ParentFormalTypeParametersToActuals);
    foreach (var (parameter, overridingParameter) in overridden.TypeArgs.Zip(overriding.TypeArgs)) {
      overriddenMap.Add(parameter, new UserDefinedType(overridingParameter));
    }
    return SignatureTypes(overriding).Zip(SignatureTypes(overridden))
      .All(pair => pair.First.Subst(overridingMap).Equals(pair.Second.Subst(overriddenMap), true));
  }

  private static IEnumerable<Type> SignatureTypes(ICallable callable) {
    var results = callable switch {
      Function function => [function.ResultType],
      MethodOrConstructor method => method.Outs.Select(formal => formal.Type),
      _ => Enumerable.Empty<Type>()
    };
    return callable.TypeArgs.SelectMany(parameter => parameter.TypeBounds.Select(bound => bound.NormalizeExpandKeepConstraints()))
      .Concat(callable.Ins.Select(formal => formal.Type)).Concat(results);
  }
}
