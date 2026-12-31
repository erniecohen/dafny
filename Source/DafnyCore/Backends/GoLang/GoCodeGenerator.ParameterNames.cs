// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
#nullable enable
using System;
using System.Collections.Generic;
using System.Linq;

namespace Microsoft.Dafny.Compilers;

/// <summary>
/// The Go names of parameters. A parameter hides everything else with its name in the body of the function, and Go has no other name
/// for a type of the same package. So a parameter with such a name gets another one, which no caller sees
/// (https://github.com/erniecohen/dafny/issues/1150). All other variables have names that start with an underscore and a number, so
/// they do not hide anything.
/// </summary>
partial class GoCodeGenerator {
  private Program? program;
  private (ModuleDefinition? Module, int Imports) scopeOfHideableNames;
  private HashSet<string>? hideableNames;

  protected override string IdName(IVariable variable) => variable is Formal formal ? ParameterName(formal) : base.IdName(variable);

  protected override string FormalName(Formal formal, int index) =>
    formal.HasName ? ParameterName(formal) : base.FormalName(formal, index);

  private string ParameterName(Formal formal) {
    var name = IdProtect(formal.CompileName);
    // An underscore in a Dafny name is doubled, so no other parameter has the new name
    for (var i = 0; HideableNames.Contains(name); i++) {
      name = $"{formal.CompileName}_{i}";
    }
    return name;
  }

  /// <summary>
  /// The names from outside a function that its body can use without a qualifier
  /// </summary>
  private HashSet<string> HideableNames {
    get {
      var scope = (CurrentModule, ModuleImports.Count + ExternModuleImports.Count);
      if (hideableNames == null || scopeOfHideableNames != scope) {
        var declarations = program!.CompileModules.SelectMany(module => module.TopLevelDecls).ToList();
        hideableNames = ["nil", .. ModuleImports.Values.Concat(ExternModuleImports.Values).Select(import => import.Name),
          .. declarations.SelectMany(TypeNamesInScope), .. declarations.SelectMany(ExternFunctionNamesInScope)];
        scopeOfHideableNames = scope;
      }
      return hideableNames;
    }
  }

  private IEnumerable<string> TypeNamesInScope(TopLevelDecl declaration) {
    var module = declaration.EnclosingModuleDefinition;
    var isLocal = module == CurrentModule || (CurrentModule == null ? module.IsDefaultModule :
      CurrentModule.RecursiveGroup != null && ModuleDefinition.InSameRecursiveGroup(CurrentModule, module));
    if (declaration is not (ClassLikeDecl or DatatypeDecl or AbstractTypeDecl) || declaration is DefaultClassDecl ||
        !isLocal && !(declaration.IsExtern(Options, out _, out _) && ModuleImports.ContainsKey(module))) {
      yield break;
    }
    // The name of an extern type can start with that of a package
    yield return UserDefinedTypeName(declaration, true).Split('.')[0];
    if (isLocal && declaration is DatatypeDecl datatype) {
      foreach (var constructor in datatype.Ctors) {
        yield return ConstructorStructName(IdName(datatype), constructor);
      }
    }
  }

  /// <summary>
  /// Generated functions are members of companion objects. Only extern functions in the package of a group of recursive modules are
  /// called without a qualifier.
  /// </summary>
  private IEnumerable<string> ExternFunctionNamesInScope(TopLevelDecl declaration) {
    if (LocalGroupPackage == null || declaration is not TopLevelDeclWithMembers type) {
      yield break;
    }
    foreach (var member in type.Members) {
      if (member.IsExtern(Options, out var qualifier, out _) &&
          (qualifier != null || type is DefaultClassDecl && IsLocalForeignModule(type.EnclosingModuleDefinition))) {
        var prefix = qualifier == null ? "" : ExternQualifier(qualifier);
        yield return prefix == "" ? IdName(member) : prefix.Split('.')[0];
      }
    }
  }

  private string ConstructorStructName(string datatype, DatatypeCtor constructor) =>
    datatype + "_" + constructor.GetCompileName(Options);
}
