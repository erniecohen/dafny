// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
#nullable enable
using System;
using System.Collections.Generic;
using System.Linq;
using DafnyCore.Options;

namespace Microsoft.Dafny.Compilers;

/// <summary>
/// Different names for modules whose names in the target differ only in case, where the target cannot have both. They are chosen for the
/// whole program, before any code is generated. Every other module keeps its name (https://github.com/erniecohen/dafny/issues/1112).
/// </summary>
partial class SinglePassCodeGenerator {
  /// <summary>
  /// The entry of a module in a translation record that has what was added to the parts of the name of the module, separated by dots.
  /// A program that uses the translated module may not see the other modules that were translated with it.
  /// </summary>
  public const string ModuleNameSuffixesKey = "module-name-suffixes";

  private readonly Dictionary<ModuleDefinition, string[]> moduleNameSuffixes = [];

  /// <summary>
  /// What to add to part "index" of the name of "module" in the target
  /// </summary>
  protected string ModuleNameSuffix(ModuleDefinition module, int index) =>
    moduleNameSuffixes.TryGetValue(ImplementedModule(module), out var suffixes) && index < suffixes.Length ? suffixes[index] : "";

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

  /// <summary>
  /// Calls "RenameModules" if the target cannot have modules whose names differ only in case
  /// </summary>
  protected virtual void ChooseModuleNames(Program program) {
  }

  /// <summary>
  /// Choose suffixes for the names of modules, so that no two parts in the same place differ only in case. "targetName" gives the parts
  /// of the name of a module without suffixes, each of which is a directory. The names of extern modules stay as they are, and so does
  /// "runtimeName", the directory of the runtime library. No name without a suffix ends with an underscore and a number, since
  /// underscores in the names of modules are doubled.
  /// </summary>
  protected void RenameModules(Program program, IEnumerable<ModuleDefinition> modules, Func<ModuleDefinition, string[]> targetName,
    string? runtimeName = null) {
    moduleNameSuffixes.Clear();
    var names = modules.Where(module => !TranslationRecord.ModuleEmptyForCompilation(module)).Select(ImplementedModule).Distinct()
      .ToDictionary(module => module, targetName);
    foreach (var (module, name) in names) {
      moduleNameSuffixes[module] = name.Select(_ => "").ToArray();
    }
    RenamePart(names.Keys.ToList(), 0);

    void RenamePart(List<ModuleDefinition> siblings, int index) {
      foreach (var clash in siblings.Where(module => index < names[module].Length).GroupBy(module => names[module][index].ToLowerInvariant())) {
        var usedSuffixes = new HashSet<string>();
        if (index == 0 && clash.Key == runtimeName) {
          usedSuffixes.Add("");
        }
        var toChoose = new List<List<ModuleDefinition>>();
        foreach (var sameName in clash.GroupBy(module => names[module][index]).Select(group => group.ToList())) {
          if (sameName.Any(module => module.IsDefaultModule || IsInExternModule(module)) ||
              (index == 0 && sameName[0] is var first && names[first][0] == runtimeName)) {
            usedSuffixes.Add("");
          } else if (sameName.Select(module => RecordedSuffix(module, index)).FirstOrDefault(suffix => suffix != null) is { } recorded) {
            SetSuffix(sameName, recorded);
          } else {
            toChoose.Add(sameName);
          }
        }
        // Without a translation record, the modules of a library get the names that they got when they were translated together
        foreach (var sameName in toChoose.OrderBy(group => group.All(IsTranslatedHere)).ThenBy(group => names[group[0]][index], StringComparer.Ordinal)) {
          SetSuffix(sameName, Enumerable.Range(0, int.MaxValue).Select(number => number == 0 ? "" : $"_{number}")
            .First(suffix => !usedSuffixes.Contains(suffix)));
        }
        foreach (var sameName in clash.GroupBy(module => names[module][index])) {
          RenamePart(sameName.ToList(), index + 1);
        }

        void SetSuffix(List<ModuleDefinition> group, string suffix) {
          foreach (var module in group) {
            var ownSuffix = RecordedSuffix(module, index) ?? suffix;
            usedSuffixes.Add(ownSuffix);
            moduleNameSuffixes[module][index] = ownSuffix;
          }
        }
      }
    }

    bool IsTranslatedHere(ModuleDefinition module) => module.ShouldCompile(program.Compilation);

    string? RecordedSuffix(ModuleDefinition module, int index) {
      if (IsTranslatedHere(module) ||
          !program.Compilation.AlreadyTranslatedRecord.OptionsByModule.TryGetValue(module.FullDafnyName, out var entries)) {
        return null;
      }
      var suffixes = entries.TryGetValue(ModuleNameSuffixesKey, out var value) ? ((string)value).Split(".") : [];
      return index < suffixes.Length ? suffixes[index] : "";
    }
  }

  private void RecordModuleNames(Program program, TranslationRecord record) {
    foreach (var module in program.CompileModules) {
      if (moduleNameSuffixes.TryGetValue(ImplementedModule(module), out var suffixes) && suffixes.Any(suffix => suffix != "") &&
          record.OptionsByModule.TryGetValue(module.FullDafnyName, out var entries)) {
        entries[ModuleNameSuffixesKey] = string.Join(".", suffixes);
      }
    }
  }
}
