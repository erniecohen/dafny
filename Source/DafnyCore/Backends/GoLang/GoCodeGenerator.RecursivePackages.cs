// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
using System;
using System.Collections.Generic;
using System.Linq;
using System.Text.RegularExpressions;

namespace Microsoft.Dafny.Compilers;

partial class GoCodeGenerator {
  private readonly Dictionary<RecursiveModuleGroup, string> GroupOwners = new();
  private string LocalGroupPackage => CurrentModule?.RecursiveGroup is { } group
    ? GroupOwners.GetValueOrDefault(group) : null;

  private void RegisterGroupOwners(Program program) {
    var owners = new Dictionary<string, RecursiveModuleGroup>(StringComparer.Ordinal);
    foreach (var module in program.CompileModules) {
      var annotation = Attributes.Find(module.Attributes, "goGroupPackage");
      if (annotation == null) { continue; }
      if (!Options.Get(CommonOptionBag.RecursiveModules) || module.RecursiveGroup == null) {
        Reporter.Error(MessageSource.Compiler, module.Origin, "goGroupPackage requires a recursive module group and --recursive-modules");
        continue;
      }
      if (annotation.Args.Count != 1 || annotation.Args[0] is not StringLiteralExpr { Value: string owner } ||
          !Regex.IsMatch(owner, @"\A[A-Za-z][A-Za-z0-9_]*\z") || owner == "main" || owner == "dafny" ||
          PublicModuleIdProtect(owner) != owner) {
        Reporter.Error(MessageSource.Compiler, module.Origin, "goGroupPackage requires one non-reserved Go package identifier");
        continue;
      }
      if (GoModuleMode) {
        Reporter.Error(MessageSource.Compiler, module.Origin, "goGroupPackage currently requires GOPATH mode (omit --go-module-name)");
        continue;
      }
      var group = module.RecursiveGroup;
      if (GroupOwners.TryGetValue(group, out var previous) && previous != owner) {
        Reporter.Error(MessageSource.Compiler, module.Origin, "members of a recursive group must agree on goGroupPackage");
      } else if (owners.TryGetValue(owner, out var other) && other != group ||
                 program.CompileModules.Any(m => m.RecursiveGroup == null && !m.IsExtern(Options, out _, out _) &&
                   PublicModuleIdProtect(m.GetCompileName(Options)) == owner)) {
        Reporter.Error(MessageSource.Compiler, module.Origin, "goGroupPackage must not share its owner with another generated package or group");
      } else {
        GroupOwners[group] = owner;
        owners[owner] = group;
      }
    }
    // All explicit owners are known before comparing with unannotated groups.
    foreach (var (group, owner) in GroupOwners) {
      if (program.CompileModules.Any(m => m.RecursiveGroup != null && m.RecursiveGroup != group &&
          !GroupOwners.ContainsKey(m.RecursiveGroup) && GroupPackage(m) == owner)) {
        Reporter.Error(MessageSource.Compiler, GroupMembers(group).First().Origin,
          "goGroupPackage must not share its owner with another generated package or group");
      }
    }
  }

  private bool IsLocalForeignModule(ModuleDefinition module) {
    return LocalGroupPackage is { } owner && ExternModuleImports.TryGetValue(module, out var import) &&
      import.Path == owner;
  }

  private bool IsLocalForeignType(TopLevelDecl declaration) {
    if (LocalGroupPackage == null) { return false; }
    return declaration.IsExtern(Options, out var qualifier, out _) &&
      (qualifier == null ? IsLocalForeignModule(declaration.EnclosingModuleDefinition) : ExternQualifier(qualifier) == "");
  }

  protected override void EmitCompanionPrefix(Type type, ConcreteSyntaxTree wr, IOrigin tok, MemberDecl member) {
    if (LocalGroupPackage == null || TypeName_Companion(type, wr, tok, member) != "") {
      base.EmitCompanionPrefix(type, wr, tok, member);
    }
  }

  protected override void EmitExternPrefix(string qualifier, string separator, ConcreteSyntaxTree wr) {
    if (LocalGroupPackage == null) { base.EmitExternPrefix(qualifier, separator, wr); return; }
    var name = ExternQualifier(qualifier);
    if (name != "") { wr.Write(name + separator); }
  }
}
