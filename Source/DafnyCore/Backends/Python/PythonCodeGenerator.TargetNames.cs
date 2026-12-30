// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
using System;
using System.Collections.Generic;
using System.Linq;
using DafnyCore.Options;

namespace Microsoft.Dafny.Compilers;

/// <summary>
/// The names of the files of modules, and names that would hide something that the generated code refers to. The name by which
/// generated code refers to a module does not depend on the name of the file: "import copy_ as copy".
/// </summary>
partial class PythonCodeGenerator {
  /// <summary>
  /// The modules of Python that are loaded with the runtime, for all supported versions of Python. A file with such a name would be
  /// loaded instead, or never be loaded, unless it is in a package.
  /// </summary>
  private static readonly HashSet<string> LibraryModules = new(StringComparer.Ordinal) {
    "abc", "annotationlib", "ast", "atexit", "builtins", "codecs", "collections", "contextlib", "copy", "copyreg", "dataclasses",
    "decimal", "dis", "encodings", "enum", "errno", "faulthandler", "fractions", "functools", "gc", "genericpath", "heapq", "importlib",
    "inspect", "io", "itertools", "keyword", "linecache", "marshal", "math", "nt", "ntpath", "numbers", "opcode", "operator", "os",
    "pkgutil", "posix", "posixpath", "pwd", "re", "reprlib", "runpy", "site", "sitecustomize", "sre_compile", "sre_constants",
    "sre_parse", "stat", "sys", "time", "token", "tokenize", "types", "typing", "usercustomize", "warnings", "weakref", "winreg",
    "zipimport"
  };

  private readonly HashSet<string> ReservedModuleNames = [
    "itertools",
    "math",
    "typing",
    "sys"
  ];

  private string PublicModuleIdProtect(string name) {
    if (ReservedModuleNames.Contains(name)) {
      return "_" + name;
    }
    return IdProtect(name);
  }

  /// <summary>
  /// Formals that are parameters or variables of Python functions that have a parameter "self"
  /// </summary>
  private readonly HashSet<IVariable> formalsBesideSelf = [];

  /// <summary>
  /// The name of the file of "module" without the extension. No name of a module ends with one underscore, since the underscores in
  /// its name are doubled.
  /// </summary>
  private string FileName(ModuleDefinition module, bool inPackage) {
    var name = module.GetCompileName(Options);
    // Python has a module _typing
    var isTaken = !inPackage && LibraryModules.Contains(name) && (name == "typing" || !ReservedModuleNames.Contains(name));
    return isTaken && !module.IsExtern(Options) ? name + "_" : PublicModuleIdProtect(name);
  }

  protected override void ChooseTypeNames(Program program) {
    base.ChooseTypeNames(program);
    foreach (var member in TypesWithMembers(program.CompileModules.Concat(program.Replacements.Keys)).SelectMany(type => type.Members)) {
      if (!member.IsStatic) {
        formalsBesideSelf.UnionWith(FormalsOf(member));
      }
    }
  }

  /// <summary>
  /// The name by which generated code refers to "module"
  /// </summary>
  private string NameOfImport(ModuleDefinition module) => PublicModuleIdProtect(module.GetCompileName(Options));

  /// <summary>
  /// The name of "declaration" outside its module
  /// </summary>
  private string QualifiedName(TopLevelDecl declaration, string suffix = "") =>
    declaration.IsExtern(Options, out var qualifier, out _) && qualifier != null
      ? declaration.GetFullCompileName(Options) + suffix
      : $"{NameInFile(NameOfImport(declaration.EnclosingModuleDefinition), enclosingModule)}.{IdProtect(declaration.GetCompileName(Options))}{suffix}";

  private static readonly List<(string Module, string Name)> ImportedHelpers = [
    ("typing", "Callable"), ("typing", "Any"), ("typing", "TypeVar"), ("typing", "NamedTuple"), ("math", "floor"), ("itertools", "count")
  ];

  /// <summary>
  /// No name of a Dafny program starts with an underscore
  /// </summary>
  private const string AliasPrefix = "_dafny_";

  private string Helper(string name) => NameInFile(name, enclosingModule);

  /// <summary>
  /// The name of something that is imported as "name" in the file of "module"
  /// </summary>
  private string NameInFile(string name, ModuleDefinition module) => IsHidden(name, module) ? AliasPrefix + name : name;

  private readonly Dictionary<ModuleDefinition, (HashSet<string> Declarations, HashSet<string> Variables)> namesInFiles = new();

  private bool IsHidden(string name, ModuleDefinition module) {
    if (module == null) {
      // The file with the call to the main method
      return name == "dafnyArgs";
    }
    var (declarations, variables) = NamesInFile(module);
    return declarations.Contains(name) || variables.Contains(name);
  }

  /// <summary>
  /// The names in the file of "module" that follow from the program: those of types, and of parameters and out-parameters. All other
  /// variables have names with a number.
  /// </summary>
  private (HashSet<string> Declarations, HashSet<string> Variables) NamesInFile(ModuleDefinition module) {
    if (!namesInFiles.TryGetValue(module, out var names)) {
      names = (new HashSet<string>(StringComparer.Ordinal), new HashSet<string>(StringComparer.Ordinal));
      var declarations = (module.RecursiveGroup is { } group ? GroupMembers(group).Where(member => !IsForeignGroupModule(member)) : [module])
        .SelectMany(member => member.TopLevelDecls).ToList();
      foreach (var declaration in declarations.Where(declaration => declaration is not (ModuleDecl or DefaultClassDecl))) {
        names.Declarations.Add(IdName(declaration));
      }
      foreach (var ctor in declarations.OfType<DatatypeDecl>().SelectMany(datatype => datatype.Ctors)) {
        names.Declarations.Add(DtCtorDeclarationName(ctor));
      }
      names.Variables.UnionWith(declarations.OfType<TopLevelDeclWithMembers>().SelectMany(type => type.Members)
        .SelectMany(FormalsOf).Where(formal => formal.HasName).Select(IdName));
      namesInFiles.Add(module, names);
    }
    return names;
  }

  private static IEnumerable<Formal> FormalsOf(MemberDecl member) => member switch {
    MethodOrConstructor method => method.Ins.Concat(method.Outs),
    Function { ByMethodDecl: { } byMethod } function => function.Ins.Concat(FormalsOf(byMethod)),
    Function function => function.Ins,
    _ => []
  };

  /// <summary>
  /// A declaration of the module that is generated now, for which a variable has the same name, is found among the global names.
  /// </summary>
  private string LocalDeclarationName(string name) =>
    enclosingModule != null && NamesInFile(enclosingModule).Variables.Contains(name) ? $"globals()[\"{name}\"]" : name;

  protected override string IdName(IVariable variable) {
    var name = base.IdName(variable);
    return formalsBesideSelf.Contains(variable) ? NameBesideSelf(name) : name;
  }

  private static string NameBesideSelf(string name) => name == "self" ? "self_" : name;
}
