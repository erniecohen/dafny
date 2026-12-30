// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
using System;
using System.Collections.Generic;
using System.Linq;

namespace Microsoft.Dafny.Compilers;

/// <summary>
/// Names that would hide something that the generated code refers to, or that JavaScript does not allow. A new name starts with "_$$_",
/// which no name of a Dafny program does.
/// </summary>
partial class JavaScriptCodeGenerator {
  private const string RenamingPrefix = "_$$_";

  /// <summary>
  /// The names of JavaScript that the generated code and the runtime refer to
  /// </summary>
  private static readonly HashSet<string> UsedGlobalNames = new(StringComparer.Ordinal) {
    "Array", "BigInt", "BigNumber", "Error", "Math", "Number", "Object", "String", "WeakMap", "globalThis", "process", "require",
    "undefined"
  };

  /// <summary>
  /// A word that is reserved in classes, since these are always in strict mode. It is allowed as the name of a property.
  /// PublicIdProtect takes care of the words that Dafny programs have always been able to use for all kinds of names.
  /// </summary>
  private const string ReservedInClasses = "protected";

  /// <summary>
  /// The names in the scope of the program through which generated code refers to modules
  /// </summary>
  private readonly HashSet<string> moduleRootNames = new(StringComparer.Ordinal);

  protected override void ChooseTypeNames(Program program) {
    base.ChooseTypeNames(program);
    moduleRootNames.UnionWith(program.CompileModules.Where(module => module.CanCompile())
      .Select(module => ModuleName(module).Split('.')[0]));
  }

  /// <summary>
  /// The name of a parameter or variable whose name is "name" in other languages. The names of parameters cannot be seen elsewhere.
  /// </summary>
  private string LocalName(string name) =>
    name == ReservedInClasses || UsedGlobalNames.Contains(name) || moduleRootNames.Contains(name) ? RenamingPrefix + name : name;

  protected override string IdName(IVariable variable) => LocalName(base.IdName(variable));

  /// <summary>
  /// The name by which a class can refer to itself, "class name { ... }". It cannot be seen outside the class, where the name is that
  /// of the property of the module. The class of a codatatype has variables of its own, "dt" and "initializer".
  /// </summary>
  private string NameInsideClass(string name, bool isCodatatype = false) =>
    isCodatatype && name is "dt" or "initializer" ? RenamingPrefix + name : LocalName(name);
}
