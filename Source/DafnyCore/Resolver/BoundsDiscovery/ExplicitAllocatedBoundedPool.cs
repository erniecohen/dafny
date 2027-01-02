//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------

using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;

namespace Microsoft.Dafny;

/// <summary>
/// The allocated values of a type. There are finitely many allocated references, but for other types, like
/// "seq&lt;object?&gt;", there can be infinitely many allocated values.
/// </summary>
public class ExplicitAllocatedBoundedPool : BoundedPool {
  public readonly Type BoundVariableType;

  /// <summary>
  /// Use the legacy, unsound rule that the pool is finite for every type.
  /// </summary>
  public bool LegacyFinite { get; set; }

  public ExplicitAllocatedBoundedPool(Type boundVariableType) {
    BoundVariableType = boundVariableType;
  }

  public override PoolVirtues Virtues =>
    (LegacyFinite || HasFinitelyManyAllocatedValues(BoundVariableType, [], new HashSet<TypeParameter>()) ? PoolVirtues.Finite : PoolVirtues.None) |
    PoolVirtues.IndependentOfAlloc_or_ExplicitAlloc;

  public override int Preference() => 0;

  public override BoundedPool Clone(Cloner cloner) {
    return new ExplicitAllocatedBoundedPool(cloner.CloneType(BoundVariableType)) { LegacyFinite = LegacyFinite };
  }

  /// <summary>
  /// Says whether "type" has finitely many allocated values. It occurs in a declaration of "enclosingDatatypes", and
  /// "finiteTypeParameters" are the type parameters that stand for types with finitely many allocated values.
  /// </summary>
  private static bool HasFinitelyManyAllocatedValues(Type type, ImmutableHashSet<TopLevelDecl> enclosingDatatypes,
    IReadOnlySet<TypeParameter> finiteTypeParameters) {
    type = type.NormalizeToAncestorType();
    if (type.IsRefType || type.IsBoolType || type.IsCharType || type.IsBitVectorType) {
      return true;
    }
    if (type.AsTypeParameter is { } typeParameter) {
      return finiteTypeParameters.Contains(typeParameter);
    }
    if (type.AsSetType is { } set) {
      return HasFinitelyManyAllocatedValues(set.Arg, enclosingDatatypes, finiteTypeParameters);
    }
    if (type.AsIndDatatype is { } datatype && !enclosingDatatypes.Contains(datatype)) {
      var finiteArguments = datatype.TypeArgs.Where((_, i) =>
        HasFinitelyManyAllocatedValues(type.TypeArgs[i], enclosingDatatypes, finiteTypeParameters)).ToHashSet();
      return datatype.Ctors.All(ctor => ctor.Formals.All(formal =>
        HasFinitelyManyAllocatedValues(formal.Type, enclosingDatatypes.Add(datatype), finiteArguments)));
    }
    return false;
  }
}
