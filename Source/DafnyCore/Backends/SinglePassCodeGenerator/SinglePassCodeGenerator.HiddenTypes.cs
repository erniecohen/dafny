// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
#nullable enable
using System.Collections.Generic;
using System.Linq;

namespace Microsoft.Dafny.Compilers;

/// <summary>
/// In some target languages, the simple name of a type means a field or parameter with that name instead, where one is in scope. Then
/// the generated code needs a qualified name for the type (https://github.com/erniecohen/dafny/issues/1146).
/// </summary>
partial class SinglePassCodeGenerator {
  private readonly Dictionary<ModuleDefinition, HashSet<string>> namesThatHideTypes = [];

  /// <summary>
  /// Whether methods, and not only variables, hide types with the same name
  /// </summary>
  protected virtual bool MethodsHideTypes => false;

  /// <summary>
  /// Whether "name" may mean something else than a type somewhere in the code for "module". This does not look at where the name is
  /// used, since it is always possible to qualify the name of a type.
  /// </summary>
  protected bool MayHideType(ModuleDefinition module, string name) {
    if (!namesThatHideTypes.TryGetValue(module, out var names)) {
      var types = TypesWithMembers([module]).ToList();
      var members = types.SelectMany(type => type.Members.Concat(type.InheritedMembers)).Where(member => !member.IsGhost).ToList();
      var formals = members.SelectMany(member => member switch {
        Function function => function.Ins,
        MethodOrConstructor method => method.Ins.Concat(method.Outs),
        _ => []
      }).Concat(types.OfType<IteratorDecl>().SelectMany(iterator => iterator.Ins.Concat(iterator.Outs)));
      names = members.Where(member => MethodsHideTypes || member is Field and not ConstantField).Select(IdName)
        .Concat(formals.Where(formal => !formal.IsGhost).Select(formal => IdProtect(formal.CompileName)))
        .Select(hiding => hiding.TrimStart('@')).ToHashSet();
      namesThatHideTypes[module] = names;
    }
    return names.Contains(name.TrimStart('@'));
  }
}
