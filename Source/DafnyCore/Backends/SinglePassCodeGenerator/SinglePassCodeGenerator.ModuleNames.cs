// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
#nullable enable

namespace Microsoft.Dafny.Compilers;

/// <summary>
/// The modules whose names are used in the target
/// </summary>
partial class SinglePassCodeGenerator {
  /// <summary>
  /// The module whose name is used in the target: a module that replaces another has the name of that one
  /// </summary>
  protected static ModuleDefinition ImplementedModule(ModuleDefinition module) {
    while (module.GetImplementedModule() is { } implemented) {
      module = implemented;
    }
    return module;
  }

  protected bool IsInExternModule(ModuleDefinition? module) =>
    module != null && (ImplementedModule(module).IsExtern(Options) || IsInExternModule(ImplementedModule(module).EnclosingModule));
}
