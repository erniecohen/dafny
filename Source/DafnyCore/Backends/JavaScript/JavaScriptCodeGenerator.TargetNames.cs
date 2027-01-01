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
  /// Names of JavaScript that only bignumber.js refers to. It is in the same scope as the modules if the program is not split into files.
  /// </summary>
  private static readonly HashSet<string> NamesUsedByBigNumber = new(StringComparer.Ordinal) { "Infinity", "NaN", "define", "isFinite", "isNaN" };

  /// <summary>
  /// The name of the variable that refers to a module. An extern module is a name that JavaScript code declares.
  /// </summary>
  private string NameOfModuleObject(ModuleDefinition module) {
    var name = IdProtect(module.GetCompileName(Options));
    return !module.IsExtern(Options) && (name == ReservedInClasses || UsedGlobalNames.Contains(name) || NamesUsedByBigNumber.Contains(name))
      ? RenamingPrefix + name : name;
  }

  protected override bool StaticAndInstanceMembersShareNames => false;
  protected override bool DestructorsAreFields => true;

  private string CreateName(DatatypeCtor ctor) => CreateMethodName(ctor, "create_" + ctor.GetCompileName(Options));
  private string LazyName(DatatypeCtor ctor) => CreateMethodName(ctor, "lazy_" + ctor.GetCompileName(Options));
  private string RtdName(TopLevelDecl type) => HelperName(type, "Rtd", true);
  private string NewtypeDefaultName(NewtypeDecl newtype) => HelperName(newtype, "Default", true);

  protected override (Type, Action<ConcreteSyntaxTree>) EmitIntegerRange(Type type, Action<ConcreteSyntaxTree> wLo, Action<ConcreteSyntaxTree> wHi) {
    var (result, emit) = base.EmitIntegerRange(type, wLo, wHi);
    if (AsNativeType(type) == null) {
      return (result, emit);
    }
    return (result, wr => {
      wr.Write($"{FullDeclarationName(type.AsNewtype)}.{IntegerRangeName(type.AsNewtype)}(");
      wLo(wr);
      wr.Write(", ");
      wHi(wr);
      wr.Write(")");
    });
  }

  /// <summary>
  /// A static member of a JavaScript class cannot have the name "prototype"
  /// </summary>
  private string StaticName(MemberDecl member, string name) =>
    name == "prototype" && !member.IsExtern(Options) ? RenamingPrefix + name : name;

  protected override string IdName(MemberDecl member) =>
    member.IsStatic || member is ConstantField && NeedsCustomReceiver(member) ? CompanionMemberIdName(member) : base.IdName(member);

  protected override string CompanionMemberIdName(MemberDecl member) => StaticName(member, base.IdName(member));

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
