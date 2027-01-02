using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;
using System.Numerics;
using System.Text.Json;
using DafnyCore.Backends.Python;
using DafnyCore.Options;
using JetBrains.Annotations;
using Microsoft.BaseTypes;

namespace Microsoft.Dafny.Compilers {

  partial class PythonCodeGenerator : SinglePassCodeGenerator {

    protected override void EmitIntegerBitwise(ConversionExpr expression, bool inLetExprBody,
      ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      var width = expression.IntegerBitwiseWidth.Value;
      var name = ((FunctionCallExpr)expression.E.Resolved).Function.Name;
      var operands = expression.IntegerBitwiseOperands.ToList();
      var variables = operands.Select(_ => ProtectedFreshId("_integerBitwise")).ToList();
      var x = variables[0];
      var y = variables.Last();
      var mask = $"((1 << {width}) - 1)";
      // Python integers preserve every source bit, regardless of nativeType.
      // Mask only the operations that can introduce digits outside the word.
      var operation = name switch {
        "andNat" => $"{x} & {y}",
        "orNat" => $"{x} | {y}",
        "xorNat" => $"{x} ^ {y}",
        "notNat" => $"(~{x}) & {mask}",
        "shlNat" => $"0 if {y} >= {width} else ({x} << {y}) & {mask}",
        "shrNat" => $"0 if {y} >= {width} else {x} >> {y}",
        "rolNat" => $"{x} if {y} == 0 or {y} == {width} else " +
          $"(({x} << {y}) & {mask}) | ({x} >> ({width} - {y}))",
        "rorNat" => $"{x} if {y} == 0 or {y} == {width} else " +
          $"({x} >> {y}) | (({x} << ({width} - {y})) & {mask})",
        // bin/count is available on every supported Python version (including
        // versions before int.bit_count), and source operands are nonnegative.
        "popNat" => $"bin({x}).count('1')",
        _ => throw new InvalidOperationException("unexpected integer bitwise reference")
      };
      // Arguments are evaluated once in source order, outside the lambda's
      // scope. Its fresh parameters also avoid capturing caller locals.
      wr.Write($"(lambda {string.Join(", ", variables)}: {operation})(");
      for (var i = 0; i < operands.Count; i++) {
        if (i != 0) { wr.Write(", "); }
        EmitExpr(operands[i], inLetExprBody, wr, wStmts);
      }
      wr.Write(")");
    }

    private bool PythonModuleMode;
    private string PythonModuleName;
    private bool HasRecursiveGroups;
    private bool hasReceiver;

    public PythonCodeGenerator(DafnyOptions options, ErrorReporter reporter) : base(options, reporter) {
      var pythonModuleName = Options.Get(PythonBackend.PythonModuleNameCliOption);
      PythonModuleMode = pythonModuleName != null;
      if (PythonModuleMode) {
        PythonModuleName = pythonModuleName.ToString();
      }

      if (Options?.CoverageLegendFile != null) {
        Imports.Add("DafnyProfiling", "DafnyProfiling");
      }
    }

    // Key: Fully-qualified module name with python-module-name/outer-module
    // Value: Dafny-generated Python module name without python-module-name/outer-module
    // Ordinary dotted extern imports retain their package restriction. Foreign
    // recursive-group bindings instead use the separately qualified lazy tree.
    private readonly Dictionary<string, string> Imports = new Dictionary<string, string>();
    private readonly HashSet<string> ForeignImports = new();

    private sealed class ForeignImport {
      public string Path;
      public readonly SortedDictionary<string, ForeignImport> Children = new(StringComparer.Ordinal);

      public string Expression() => $"_dafny_lazy_module({(Path == null ? "None" : JsonSerializer.Serialize(Path))}, " +
        "{" + string.Join(", ", Children.Select(child => $"{JsonSerializer.Serialize(child.Key)}: {child.Value.Expression()}")) + "})";
    }

    private sealed class GroupEmission {
      public ConcreteSyntaxTree File;
      public readonly Dictionary<TopLevelDecl, ConcreteSyntaxTree> Declarations = new();
      public readonly Dictionary<ModuleDefinition, ConcreteSyntaxTree> Modules = new();
    }

    private readonly Dictionary<RecursiveModuleGroup, GroupEmission> Groups = new();

    // Python foreign inputs replace a complete module, rather than individual members.
    // Keep that interface outside the group's generated implementation file.
    private bool IsForeignGroupModule(ModuleDefinition module) =>
      module.RecursiveGroup != null && (!ProgramResolver.ShouldCompile(module) || module.IsExtern(Options) ||
        module.TopLevelDecls.Any(declaration => !ProgramResolver.ShouldCompile(declaration) || declaration.IsExtern(Options) ||
          declaration is TopLevelDeclWithMembers type && type.Members.Any(member =>
            !ProgramResolver.ShouldCompile(member) || member.IsExtern(Options))));

    protected override bool ShouldCompileModule(Program program, ModuleDefinition module) {
      var shouldCompile = !IsForeignGroupModule(module) && base.ShouldCompileModule(program, module);
      if (shouldCompile && module.RecursiveGroup is { } group && !Groups.ContainsKey(group)) {
        // A foreign sibling can follow the first generated member. Register this group's
        // foreign interfaces before its import snapshot, after lower dependencies are emitted.
        foreach (var sibling in GroupMembers(group).Where(IsForeignGroupModule)) {
          DependOnModule(program, sibling, null, null);
        }
      }
      return shouldCompile;
    }

    // These identities depend on module names, not source-file positions or archive layout.
    private static List<ModuleDefinition> GroupMembers(RecursiveModuleGroup group) =>
      group.Members.Select(member => member.ModuleDef).OrderBy(member => member.FullDafnyName, StringComparer.Ordinal).ToList();

    // Foreign names can be dotted import paths; a generated member names the implementation file.
    private string GroupFileName(RecursiveModuleGroup group) =>
      "_dafny_group_" + FileName(GroupMembers(group).First(module => !IsForeignGroupModule(module)), PythonModuleMode);

    protected override string IdName(TopLevelDecl declaration) {
      var name = base.IdName(declaration);
      return declaration.EnclosingModuleDefinition.RecursiveGroup is { } group
        ? $"_module{GroupMembers(group).IndexOf(declaration.EnclosingModuleDefinition)}_{name}"
        : name;
    }

    private ConcreteSyntaxTree DeclarationWriter(TopLevelDecl declaration, ConcreteSyntaxTree writer) {
      if (declaration.EnclosingModuleDefinition.RecursiveGroup is not { } group) {
        return writer;
      }
      var declarations = Groups[group].Declarations;
      if (!declarations.TryGetValue(declaration, out var result)) {
        result = new ConcreteSyntaxTree();
        declarations.Add(declaration, result);
      }
      return result;
    }

    // Declaration writers exist only for generated members of this group. A
    // foreign module (including one with extern members) has no such writers.
    // Generated class/trait bodies install methods and properties, not native
    // metaclasses or __init_subclass__ hooks. Check the entire ancestor DAG before
    // letting its definitions precede imports that can execute foreign code.
    internal static IReadOnlySet<TopLevelDecl> EarlyGroupDeclarations(IEnumerable<TopLevelDecl> declarations) {
      var generated = declarations.ToHashSet();
      var eligible = new Dictionary<TopLevelDecl, bool>();
      bool CanComplete(TopLevelDecl declaration) {
        if (eligible.TryGetValue(declaration, out var result)) {
          return result;
        }
        // A back edge must not turn an uncompleted ancestor into a permission.
        eligible[declaration] = false;
        return eligible[declaration] = generated.Contains(declaration) && declaration is ClassLikeDecl type &&
          type.ParentTraitHeads.All(parent => parent.IsObjectTrait || CanComplete(parent));
      }
      return generated.Where(CanComplete).ToHashSet();
    }

    protected override void EmitFooter(Program program, ConcreteSyntaxTree wr) {
      foreach (var (group, emission) in Groups) {
        var foreign = GroupMembers(group).Any(IsForeignGroupModule);
        var exports = emission.Modules.Keys.ToDictionary(module => module,
          _ => new List<(string Public, string Implementation)>());
        var early = foreign ? EarlyGroupDeclarations(emission.Declarations.Keys) : new HashSet<TopLevelDecl>();
        var emitted = new HashSet<TopLevelDecl>();
        void Emit(TopLevelDecl declaration) {
          if (!emission.Declarations.ContainsKey(declaration) || !emitted.Add(declaration)) {
            return;
          }
          if (declaration is TopLevelDeclWithMembers type) {
            foreach (var parent in type.ParentTraitHeads) {
              Emit(parent);
            }
          }
          emission.File.Append(emission.Declarations[declaration]);
          emission.File.WriteLine();

          // Keep ordinary module-qualified names available to clients and separate compilation.
          var wrapper = emission.Modules[declaration.EnclosingModuleDefinition];
          var modulePrefix = PythonModuleMode ? PythonModuleName + "." : "";
          var import = $"from {modulePrefix}{GroupFileName(group)} import ";
          void Export(string implementation, string name) {
            if (foreign) {
              exports[declaration.EnclosingModuleDefinition].Add((name, implementation));
            } else {
              wrapper.WriteLine($"{import}{implementation} as {name}");
            }
          }
          Export(IdName(declaration), base.IdName(declaration));
          if (declaration is DatatypeDecl datatype) {
            foreach (var ctor in datatype.Ctors.Where(ctor => !ctor.IsGhost)) {
              Export($"{IdName(datatype)}_{ctor.GetCompileName(Options)}", $"{base.IdName(datatype)}_{ctor.GetCompileName(Options)}");
            }
          }
        }
        foreach (var declaration in emission.Declarations.Keys
                   // Complete checked generated ancestor DAGs before any foreign-base
                   // import. Emit recursively defines their parents first; native or
                   // out-of-group ancestry retains the ordinary late emission path.
                   .OrderBy(declaration => !foreign || declaration is DefaultClassDecl ? 0 :
                     early.Contains(declaration) ? 1 : 2)
                   .ThenBy(declaration => declaration.EnclosingModuleDefinition.FullDafnyName, StringComparer.Ordinal)
                   .ThenBy(declaration => declaration.GetCompileName(Options), StringComparer.Ordinal)) {
          Emit(declaration);
        }
        if (foreign) {
          foreach (var (module, names) in exports) {
            EmitEarlyGroupExports(group, names, emission.Modules[module]);
          }
          // Wrappers imported reentrantly took a snapshot of a partial group.
          // Complete their ordinary namespaces without importing new wrappers.
          var modules = ProtectedFreshId("_dafny_modules");
          emission.File.WriteLine("from sys import modules as {0}", modules);
          foreach (var (module, names) in exports) {
            if (names.Count == 0) {
              continue;
            }
            var path = (PythonModuleMode ? PythonModuleName + "." : "") + FileName(module, PythonModuleMode);
            var bindings = emission.File.NewBlockPy($"if \"{path}\" in {modules}:");
            foreach (var (name, implementation) in names) {
              bindings.WriteLine("{0}[\"{1}\"].__dict__[\"{2}\"] = {3}", modules, path, name, implementation);
            }
          }
          emission.File.WriteLine("del {0}", modules);
        }
      }
    }

    private void EmitEarlyGroupExports(RecursiveModuleGroup group,
      List<(string Public, string Implementation)> names, ConcreteSyntaxTree wrapper) {
      var path = (PythonModuleMode ? PythonModuleName + "." : "") + GroupFileName(group);
      // Install lookup before entering the implementation. Reentrant foreign imports
      // may ask for declarations that have finished, but never receive placeholders.
      var lookup = wrapper.NewBlockPy("def __getattr__(name):");
      lookup.WriteLine("import builtins");
      lookup.WriteLine("from importlib import import_module");
      lookup.WriteLine("exports = {{{0}}}", names.Comma(pair => $"\"{pair.Public}\": \"{pair.Implementation}\""));
      lookup.NewBlockPy("if name not in exports:").WriteLine("raise builtins.AttributeError(name)");
      var implementationModule = ProtectedFreshId("_dafny_module");
      lookup.WriteLine("{0} = import_module(\"{1}\")", implementationModule, path);
      var unavailable = lookup.NewBlockPy($"if exports[name] not in {implementationModule}.__dict__:");
      unavailable.WriteLine("raise builtins.AttributeError(\"Python recursive-group initialization needs an unfinished generated declaration: \" + name + \"; foreign initialization must defer this callback\")");
      lookup.WriteLine("return builtins.getattr({0}, exports[name])", implementationModule);
      // Preserve eager group initialization and ordinary bindings where available.
      // A wrapper imported during class creation must not demand unfinished exports.
      var importer = ProtectedFreshId("_dafny_import");
      var implementation = ProtectedFreshId("_dafny_implementation");
      wrapper.WriteLine("from importlib import import_module as {0}", importer);
      wrapper.WriteLine("{0} = {1}(\"{2}\")", implementation, importer, path);
      foreach (var (name, internalName) in names) {
        wrapper.NewBlockPy($"if \"{internalName}\" in {implementation}.__dict__:")
          .WriteLine("{0} = {1}.{2}", name, implementation, internalName);
      }
      wrapper.WriteLine("del {0}, {1}", importer, implementation);
    }

    public override IReadOnlySet<Feature> UnsupportedFeatures => new HashSet<Feature> {
      Feature.SubsetTypeTests,
      Feature.MethodSynthesis,
      Feature.RuntimeCoverageReport,
      Feature.StandardLibrariesActionsExterns
    };

    public override string ModuleSeparator => "_";

    private const string DafnyRuntimeModule = "_dafny";
    private const string DafnyDefaultModule = "module_";
    private const string DafnySystemModule = "System_";
    private static readonly ISet<string> DafnyRuntimeGeneratedModuleNames = new HashSet<string> { DafnySystemModule, };
    const string DafnySetClass = $"{DafnyRuntimeModule}.Set";
    const string DafnyMultiSetClass = $"{DafnyRuntimeModule}.MultiSet";
    const string DafnySeqClass = $"{DafnyRuntimeModule}.Seq";
    private string DafnySeqMakerFunction => UnicodeCharEnabled ? $"{DafnyRuntimeModule}.SeqWithoutIsStrInference" : DafnySeqClass;
    const string DafnyArrayClass = $"{DafnyRuntimeModule}.Array";
    const string DafnyMapClass = $"{DafnyRuntimeModule}.Map";
    const string DafnyDefaults = $"{DafnyRuntimeModule}.defaults";
    string FormatDefaultTypeParameterValue(TopLevelDecl tp) {
      Contract.Requires(tp is TypeParameter or AbstractTypeDecl);
      return $"default_{tp.GetCompileName(Options)}";
    }
    protected override string StmtTerminator { get => ""; }
    protected override string True { get => "True"; }
    protected override string False { get => "False"; }
    protected override string Conj { get => "and"; }
    private static readonly IEnumerable<string> ReservedNames = new HashSet<string> {
      // Keywords
        "False", "None", "True", "and", "as"
      , "assert", "async", "await", "break", "class", "continue", "def", "del", "enum", "elif", "else", "except"
      , "finally", "for", "from", "global", "if", "import", "in", "is", "lambda", "nonlocal", "not", "or", "pass"
      , "raise", "return", "try", "while", "with", "yield"
      ,
     // Built-in functions
        "abs", "aiter", "all", "anext", "any", "ascii"
      , "bin", "bool", "breakpoint", "bytearray", "bytes"
      , "callable", "chr", "classmethod", "compile", "complex"
      , "delattr", "dict", "dir", "divmod"
      , "enumerate", "eval", "exec"
      , "filter", "float", "format", "frozenset"
      , "getattr", "globals"
      , "hasattr", "hash", "help", "hex"
      , "id", "input", "int", "isinstance", "issubclass", "iter"
      , "len", "list", "locals"
      , "map", "max", "memoryview", "min"
      , "next"
      , "object", "oct", "open", "ord"
      , "pow", "print", "property"
      , "range", "repr", "reversed", "round"
      , "set", "setattr", "slice", "sorted", "staticmethod", "str", "sum", "super"
      , "tuple", "type"
      , "vars"
      , "zip"
    };
    protected override void EmitHeader(Program program, ConcreteSyntaxTree wr) {
      HasRecursiveGroups = program.RawModules().Any(module => module.RecursiveGroup != null);
      wr.WriteLine($"# Dafny program {program.Name} compiled into Python");
      if (Options.IncludeRuntime) {
        EmitRuntimeSource("DafnyRuntimePython", wr);
      }
      if (Options.Get(CommonOptionBag.UseStandardLibraries) && Options.Get(CommonOptionBag.TranslateStandardLibrary)) {
        EmitRuntimeSource("DafnyStandardLibraries_py", wr);
      }

      Imports.Add(DafnyRuntimeModule, DafnyRuntimeModule);
      EmitImports(null, null, wr);
      wr.WriteLine();
    }

    public override void EmitCallToMain(Method mainMethod, string baseName, ConcreteSyntaxTree wr) {
      Coverage.EmitSetup(wr);
      var mainModule = mainMethod.EnclosingClass.EnclosingModuleDefinition;
      var moduleName = NameOfImport(mainModule);
      if (moduleName != DafnyDefaultModule) {
        var fileName = FileName(mainModule, PythonModuleMode);
        var importName = NameInFile(moduleName, null);
        wr.WriteLine($"import {fileName}{(fileName == importName ? "" : $" as {importName}")}");
      }
      var mainClass = QualifiedName(mainMethod.EnclosingClass);
      if (UnicodeCharEnabled) {
        wr.NewBlockPy("try:")
          .WriteLine($"dafnyArgs = [{DafnyRuntimeModule}.SeqWithoutIsStrInference(map({DafnyRuntimeModule}.CodePoint, a)) for a in sys.argv]")
          .WriteLine($"{mainClass}.{(IssueCreateStaticMain(mainMethod) ? "StaticMain" : IdName(mainMethod))}(dafnyArgs)");
      } else {
        wr.NewBlockPy("try:")
        .WriteLine($"dafnyArgs = [{DafnyRuntimeModule}.Seq(a) for a in sys.argv]")
        .WriteLine($"{mainClass}.{(IssueCreateStaticMain(mainMethod) ? "StaticMain" : IdName(mainMethod))}(dafnyArgs)");
      }
      wr.NewBlockPy($"except {DafnyRuntimeModule}.HaltException as e:")
        .WriteLine($"{DafnyRuntimeModule}.print(\"[Program halted] \" + e.message + \"\\n\")")
        .WriteLine("sys.exit(1)");
      Coverage.EmitTearDown(wr);
    }

    protected override ConcreteSyntaxTree CreateStaticMain(IClassWriter cw, string argsParameterName) {
      var mw = ((ClassWriter)cw).MethodWriter.WriteLine("@staticmethod");
      return mw.NewBlockPy($"def StaticMain({argsParameterName}):");
    }

    protected override void OrganizeModules(Program program, out List<ModuleDefinition> modules) {
      base.OrganizeModules(program, out modules);
      if (!Options.Get(CommonOptionBag.PythonReorderReplacements) || program.Replacements.Count == 0) {
        return;
      }

      if (OrderReplacementsBeforeClients(program, modules, out var ordered) is { } moduleOnCycle) {
        Reporter.Error(MessageSource.Compiler, moduleOnCycle.Origin,
          "Python compilation dependencies contain a cycle through module '{0}' after applying replacements", moduleOnCycle.Name);
        ordered = new List<ModuleDefinition>();
      }
      modules = ordered;
    }

    protected override ConcreteSyntaxTree CreateModule(ModuleDefinition module, string moduleName, bool isDefault,
      ModuleDefinition externModule,
      string libraryName, Attributes moduleAttributes, ConcreteSyntaxTree wr) {
      var pythonModuleName = PythonModuleMode ? PythonModuleName + "." : "";

      moduleName = FileName(module, PythonModuleMode);
      if (module.RecursiveGroup is { } group) {
        if (!Groups.TryGetValue(group, out var emission)) {
          emission = new GroupEmission { File = wr.NewFile($"{GroupFileName(group)}.py") };
          Groups.Add(group, emission);
          // Import dependencies below the group, before registering its members. Siblings
          // share this file and use its local names, so they never import each other.
          EmitImports(null, null, emission.File, includeDefaultModule: false, module);
          foreach (var sibling in GroupMembers(group).Where(sibling => !IsForeignGroupModule(sibling))) {
            Imports.Add(pythonModuleName + FileName(sibling, PythonModuleMode), NameOfImport(sibling));
          }
        }
        emission.Modules.Add(module, wr.NewFile($"{moduleName}.py"));
        // Declarations are collected separately and emitted in parent-before-child order.
        return new ConcreteSyntaxTree();
      }
      // Nested extern modules should be written inside a folder
      var file = wr.NewFile($"{moduleName.Replace(".", "/")}.py");
      EmitImports(moduleName, pythonModuleName, file, includeDefaultModule: !HasRecursiveGroups, module);
      return file;
    }

    protected override void DependOnModule(Program program, ModuleDefinition module, ModuleDefinition externModule,
      string libraryName) {
      var dependencyPythonModuleName = "";

      // If the module being depended on was compiled using module mode,
      // this module needs to rely on it using the dependency's translation record,
      // even if this module is not using module mode
      var translatedRecord = program.Compilation.AlreadyTranslatedRecord;
      translatedRecord.OptionsByModule.TryGetValue(module.FullDafnyName, out var moduleOptions);
      if (moduleOptions == null && IsForeignGroupModule(module)) {
        // Older producer records omit wholly foreign members. Recover their package
        // from a compiled sibling when that record has no dedicated row.
        moduleOptions = GroupMembers(module.RecursiveGroup)
          .Select(sibling => translatedRecord.OptionsByModule.GetValueOrDefault(sibling.FullDafnyName))
          .FirstOrDefault(options => options != null);
      }
      object dependencyModuleName = null;
      moduleOptions?.TryGetValue(PythonBackend.PythonModuleNameCliOption.Name, out dependencyModuleName);
      if (dependencyModuleName is string && !string.IsNullOrEmpty((string)dependencyModuleName)) {
        dependencyPythonModuleName = dependencyModuleName is string name ? (string)dependencyModuleName + "." : "";
        if (String.IsNullOrEmpty(dependencyPythonModuleName)) {
          Reporter.Warning(MessageSource.Compiler, ResolutionErrors.ErrorId.none, Token.Cli,
            $"Python Module Name not found for the module {module.GetCompileName(Options)}");
        }
      }

      if (IsForeignGroupModule(module)) {
        // Populate UrisToCompile even for a module carrying {:compile false}.
        base.ShouldCompileModule(program, module);
        if (program.Compilation.UrisToCompile.Contains(module.Origin.Uri)) {
          dependencyPythonModuleName = PythonModuleMode ? PythonModuleName + "." : "";
        }
        var importPath = dependencyPythonModuleName + module.GetCompileName(Options);
        var localName = string.Join('.', module.GetCompileName(Options).Split('.').Select(PublicModuleIdProtect));
        Imports.TryAdd(importPath, localName);
        ForeignImports.Add(importPath);
        return;
      }
      // Don't import an empty module.
      // Empty modules aren't generated, so their imports aren't valid.
      if (!TranslationRecord.ModuleEmptyForCompilation(module)) {
        // The name that an extern declaration gives is also used in the names of other extern declarations
        var (fileName, importName) = module.IsExtern(Options) && IdProtect(module.GetCompileName(Options)) is var externName
          ? (externName, externName)
          : (FileName(module, dependencyPythonModuleName != ""), NameOfImport(module));
        Imports.Add(dependencyPythonModuleName + fileName, importName);
      }
    }

    private void EmitImports(string moduleName, string pythonModuleName, ConcreteSyntaxTree wr, bool includeDefaultModule = true,
      ModuleDefinition module = null) {
      wr.WriteLine("import sys");
      wr.WriteLine("from typing import Callable, Any, TypeVar, NamedTuple");
      wr.WriteLine("from math import floor");
      wr.WriteLine("from itertools import count");
      foreach (var (origin, name) in ImportedHelpers.Where(helper => IsHidden(helper.Name, module))) {
        wr.WriteLine($"from {origin} import {name} as {AliasPrefix}{name}");
      }
      wr.WriteLine();
      // Don't emit `import module_` for generated modules in the DafnyRuntimePython.
      // The DafnyRuntimePython doesn't have a module.py file, so the import isn't valid.
      // In a program with groups the default module can import the group's wrappers.
      // Import it only in the entry point, so dependencies cannot re-enter those wrappers
      // before the implementation file has defined their exported classes.
      if (includeDefaultModule && !(DafnyRuntimeGeneratedModuleNames.Contains(moduleName))) {
        wr.WriteLine($"import {(PythonModuleMode ? PythonModuleName + "." + DafnyDefaultModule : DafnyDefaultModule)} as {DafnyDefaultModule}");
      }
      foreach (var import in Imports) {
        if (ForeignImports.Contains(import.Key)) {
          continue;
        }
        if (import.Value.Contains(".")) {
          // This code branch only applies to extern modules. (ex. module {:extern "a.b.c"})
          // If import.Value has `.`s in it, it is a nested extern module.
          // (Non-extern nested modules with `.`s in their names
          // will have their `.`s replaced with `_` before this code is executed,
          // ex. module M.N --> "M_N", and will not hit this branch.)
          // 
          // Nested externs currently CANNOT be used with python-module-name:
          //
          // 1. (Python behavior; not able to be changed)
          // Aliased Python modules cannot have `.`s in their name.
          // ex. with `import X as Y`, `Y` cannot have `.`s.
          //
          // 2. (Dafny behavior; able to be changed, but don't need to change)
          // Inside Dafny-generated Python modules,
          // references to modules do not contain the python-module-name prefix.
          // ex. If python-module-name=X.Y, and we have nested extern module "a.b.c",
          //     code generation ignores the prefix and writes `a.b.c`.
          //     Similarly, an extern non-nested module `E` is not prefixed and is generated as `E`,
          //     and a non-extern nested module `M.N` is prefixed and generated as `X.Y.M_N`.
          // (Similarly, extern modules do not contain the outer-module prefix).
          // 
          // 1. and 2. taken together prevent nested extern modules from being used with python-module-name.
          // The reference to the nested extern inside generated code MUST be `a.b.c` due to 1).
          // However, the aliased import cannot have `.`s in it due to 2).
          // So nested externs cannot be aliased.
          // Nested non-externs can be aliased (since, in 2., any nested `.`s are replaced with `_`s).
          // Non-nested externs can be aliased (since, in 2., `Y` does not have `.`s).
          //
          // There are several possible paths to supporting these features together:
          // - Modify behavior in 1 to apply prefixe (python-module-name/outer-module) to externs.
          //   This is out of scope for python-module-name, since the outer-module prefix also does not apply to externs.
          //   These are both "prefixes", and I expect any solution for python-module-name should also apply to outer-module.
          // - Modify nested extern behavior to replace `.`s with `_`s, similar to nested non-externs.
          if (!import.Value.Equals(import.Key)) {
            throw new NotSupportedException($"Nested extern modules cannot be used with python-module-name. Nested extern: {import.Value}");
          }
          // Import the nested extern module directly.
          // ex. module {:extern "a.b.c"} ==> `import a.b.c`
          wr.WriteLine($"import {import.Value}");
        } else {
          // Here, import.Key == [python-module-name][outer-module][module.Value].
          // However, in the body of the generated module, Dafny-generated code only references import.Value.
          // Alias the import to import.Value so generated code can use the module.
          //
          // ex. python-module-name `X.Y`, outer-module=`A.B`:
          // module `M` ==> `import X.Y.A_B_M as M`
          // module `M.N` ==> `import X.Y.A_B_M_N as M_N`
          // non-nested extern module `E` ==> `import X.Y.E as E` (outer-module prefix not applied to externs)
          // nested extern modules not supported with python-module-name/outer-module prefixes.
          wr.WriteLine($"import {import.Key} as {NameInFile(import.Value, module)}");
        }
      }
      var foreignRoots = new ForeignImport();
      foreach (var import in Imports.Where(import => ForeignImports.Contains(import.Key))) {
        var node = foreignRoots;
        foreach (var segment in import.Value.Split('.')) {
          if (!node.Children.TryGetValue(segment, out var child)) {
            child = new ForeignImport();
            node.Children.Add(segment, child);
          }
          node = child;
        }
        node.Path = import.Key;
      }
      // An ordinary acyclic owner can share a namespace prefix with foreign
      // group children. Preserve its exports when replacing that prefix binding.
      foreach (var import in Imports.Where(import => !ForeignImports.Contains(import.Key))) {
        var node = foreignRoots;
        foreach (var segment in import.Value.Split('.')) {
          if (!node.Children.TryGetValue(segment, out node)) {
            break;
          }
        }
        if (node != null) {
          node.Path ??= import.Key;
        }
      }
      if (foreignRoots.Children.Count > 0) {
        // Resolve foreign exports on first use, after generated class definitions
        // and wrapper exports are available. Native module objects remain cached by
        // Python's ordinary importer; exported classes and callables are not copied.
        var factory = wr.NewBlockPy("def _dafny_lazy_module(path, children):");
        var proxy = factory.NewBlockPy("class Module:");
        var lookup = proxy.NewBlockPy("def __getattribute__(self, name):");
        lookup.NewBlockPy("if name in children:").WriteLine("return children[name]");
        lookup.NewBlockPy("if path is None:").WriteLine("raise AttributeError(name)");
        lookup.WriteLine("from importlib import import_module");
        lookup.WriteLine("return getattr(import_module(path), name)");
        factory.WriteLine("return Module()");
        foreach (var root in foreignRoots.Children) {
          wr.WriteLine($"{root.Key} = {root.Value.Expression()}");
        }
      }
      if (moduleName != null) {
        wr.WriteLine();
        wr.WriteLine($"# Module: {moduleName}");
        Imports.Add(pythonModuleName + moduleName, NameOfImport(module));
      }
    }

    protected override string GetHelperModuleName() => DafnyRuntimeModule;

    private static string MangleName(string name) {
      if (ReservedNames.Contains(name)) {
        name = $"{name}_";
      } else {
        while (name.StartsWith("_")) {
          name = $"{name[1..]}_";
        }
        if (name.Length > 0 && char.IsDigit(name[0])) {
          name = $"d_{name}";
        }
      }
      return name;
    }

    // Python evaluates the base classes of a class when it reaches the class statement, so the traits that a type extends
    // come before it. A trait is emitted without base classes, so a declaration moves only where the program would fail.
    protected override IEnumerable<TopLevelDecl> DeclarationsInEmissionOrder(ModuleDefinition module) {
      var emitted = new HashSet<TopLevelDecl>();
      foreach (var declaration in module.TopLevelDecls) {
        if (declaration is TopLevelDeclWithMembers type and not TraitDecl) {
          foreach (var parent in type.ParentTypeInformation?.UniqueParentTraits() ?? []) {
            if (parent.AsTraitType is { IsObjectTrait: false } trait && trait.EnclosingModuleDefinition == module && emitted.Add(trait)) {
              yield return trait;
            }
          }
        }
        if (emitted.Add(declaration)) {
          yield return declaration;
        }
      }
    }

    protected override IClassWriter CreateClass(string moduleName, bool isExtern, string/*?*/ fullPrintName,
      List<TypeParameter> typeParameters, TopLevelDecl cls, List<Type> superClasses, IOrigin tok, ConcreteSyntaxTree wr) {
      wr = DeclarationWriter(cls, wr);
      var realSuperClasses = superClasses?.Where(trait => !trait.IsObject).ToList() ?? [];
      var baseClasses = realSuperClasses.Any()
        ? $"({realSuperClasses.Comma(trait => TypeName(trait, wr, tok))})"
        : "";
      var name = IdName(cls);
      var methodWriter = wr.NewBlockPy(header: $"class {name}{baseClasses}:");

      var relevantTypeParameters = typeParameters.Where(NeedsTypeDescriptor).ToList();
      var args = relevantTypeParameters.Comma(tp => tp.GetCompileName(Options));
      if (!string.IsNullOrEmpty(args)) { args = $", {args}"; }
      var isNewtypeWithTraits = cls is NewtypeDecl { Traits: { Count: > 0 } };
      if (isNewtypeWithTraits) {
        args += ", value";
      }
      var block = methodWriter.NewBlockPy(header: $"def  __init__(self{args}):", close: BlockStyle.Newline);
      foreach (var tp in relevantTypeParameters) {
        block.WriteLine("self.{0} = {0}", tp.GetCompileName(Options));
      }
      var constructorWriter = block.Fork();
      block.WriteLine("pass");

      if (cls is not DefaultClassDecl && (fullPrintName != null || isNewtypeWithTraits)) {
        var wBody = methodWriter.NewBlockPy("def __dafnystr__(self) -> str:");
        if (isNewtypeWithTraits) {
          wBody.WriteLine("return _dafny.string_of(self._value)");
        } else {
          wBody.WriteLine($"return \"{fullPrintName}\"");
        }
      }

      return new ClassWriter(this, constructorWriter, methodWriter);
    }

    protected override IClassWriter CreateTrait(string name, bool isExtern, List<TypeParameter> typeParameters,
      TraitDecl trait, List<Type> superClasses, IOrigin tok, ConcreteSyntaxTree wr) {
      wr = DeclarationWriter(trait, wr);
      var methodWriter = wr.NewBlockPy(header: $"class {IdName(trait)}:");
      // Avoids problems with member-less traits 
      if (trait is TraitDecl tr && tr.Members.All(m => m.IsGhost || !m.IsStatic)) {
        methodWriter.WriteLine("pass");
      }
      return new ClassWriter(this, methodWriter, methodWriter);
    }

    protected override ConcreteSyntaxTree CreateIterator(IteratorDecl iter, ConcreteSyntaxTree wr) {
      var cw = (ClassWriter)CreateClass(NameOfImport(iter.EnclosingModuleDefinition), false,
        iter.FullName, iter.TypeArgs, iter, null, iter.Origin, wr);
      var constructorWriter = cw.ConstructorWriter;
      var w = cw.MethodWriter;
      // here come the fields
      Constructor ct = null;
      foreach (var member in iter.Members) {
        switch (member) {
          case Field { IsGhost: false } f:
            DeclareField(IdName(f), false, false, f.Type, f.Origin, PlaceboValue(f.Type, constructorWriter, f.Origin, true), constructorWriter);
            break;
          case Constructor constructor:
            Contract.Assert(ct == null);  // we're expecting just one constructor
            ct = constructor;
            break;
        }
      }
      Contract.Assert(ct != null);  // we do expect a constructor
      constructorWriter.WriteLine("self._iter = None");

      var nonNullIns = ct.Ins.Where(f => !f.IsGhost).ToList();
      var args = nonNullIns.Select(IdName).Prepend("self").Comma();
      var wCtor = w.NewBlockPy($"def {IdName(ct)}({args}):");
      foreach (var p in nonNullIns) {
        wCtor.WriteLine("self.{0} = {1}", FormalName(p, 0), IdName(p));
      }
      wCtor.WriteLine("self._iter = self.TheIterator()");

      var wMoveNext = w.NewBlockPy("def MoveNext(self):");
      wMoveNext.NewBlockPy("try:")
        .WriteLine("next(self._iter)")
        .WriteLine("return True");
      wMoveNext.NewBlockPy("except StopIteration:")
        .WriteLine("return False");

      // A Python function is a generator only if it contains a "yield", which the body of the iterator may not
      return w.NewBlockPy("def TheIterator(self):").WriteLine("if False: yield");
    }

    protected override IClassWriter DeclareDatatype(DatatypeDecl dt, ConcreteSyntaxTree wr) {

      if (dt is TupleTypeDecl) {
        return null;
      }

      wr = DeclarationWriter(dt, wr);
      var DtT = IdName(dt);

      var baseClasses = dt.ParentTypeInformation.UniqueParentTraits().Any()
        ? $"({dt.ParentTypeInformation.UniqueParentTraits().Comma(trait => TypeName(trait, wr, dt.Origin))})"
        : "";
      var btw = wr.NewBlockPy($"class {DtT}{baseClasses}:", close: BlockStyle.Newline);

      if (dt.HasFinitePossibleValues) {
        btw.WriteLine($"@{DafnyRuntimeModule}.classproperty");
        var w = btw.NewBlockPy(
          $"def {AllSingletonConstructorsName(dt)}(cls):");
        var values = dt.Ctors.Select(ctor =>
          ctor.IsGhost
          ? ForcePlaceboValue(UserDefinedType.FromTopLevelDecl(dt.Origin, dt), w, dt.Origin)
          : $"{DtCtorDeclarationName(ctor)}()");
        w.WriteLine($"return [{values.Comma()}]");
      }

      btw.WriteLine($"@classmethod");
      var wDefault = btw.NewBlockPy($"def {DefaultName(dt)}(cls, {UsedTypeParameters(dt, true).Comma(FormatDefaultTypeParameterValue)}):");
      var groundingCtor = dt.GetGroundingCtor();
      if (groundingCtor.IsGhost) {
        wDefault.WriteLine($"return lambda: {ForcePlaceboValue(UserDefinedType.FromTopLevelDecl(dt.Origin, dt), wDefault, dt.Origin)}");
      } else if (DatatypeWrapperEraser.GetInnerTypeOfErasableDatatypeWrapper(Options, dt, out var innerType)) {
        wDefault.WriteLine($"return lambda: {DefaultValue(innerType, wDefault, dt.Origin)}");
      } else {
        var wTypeDescriptors = new ConcreteSyntaxTree();
        var typeDescriptorComma = "";
        WriteRuntimeTypeDescriptorsFormals(TypeArgumentInstantiation.ListFromFormals(dt.TypeArgs),
          wTypeDescriptors, ref typeDescriptorComma, FormatDefaultTypeParameterValue);
        var typeDescriptorUses = wTypeDescriptors.ToString();

        var nonGhostFormals = groundingCtor.Formals.Where(f => !f.IsGhost).ToList();
        var arguments = nonGhostFormals.Comma(f => DefaultValue(f.Type, wDefault, f.Origin));
        wDefault.Write("return lambda: ");
        EmitDatatypeValue(dt, groundingCtor, dt is CoDatatypeDecl, typeDescriptorUses, arguments, wDefault, false);
        wDefault.WriteLine();
      }

      // Ensures the inequality is based on equality defined in the constructor
      btw.NewBlockPy("def __ne__(self, __o: object) -> bool:")
        .WriteLine("return not self.__eq__(__o)");

      if (dt is CoDatatypeDecl) {
        var w = wr.NewBlockPy($"class {dt.GetCompileName(Options)}__Lazy({IdName(dt)}):");
        w.NewBlockPy("def __init__(self, _c):")
          .WriteLine("self._c = _c")
          .WriteLine("self._d = None");
        var get = w.NewBlockPy($"def _get(self):");
        get.NewBlockPy("if self._c is not None:")
          .WriteLine("self._d = self._c()")
          .WriteLine("self._c = None");
        get.WriteLine("return self._d");
        w.NewBlockPy("def __dafnystr__(self) -> str:")
          .WriteLine($"return {DafnyRuntimeModule}.string_of(self._get())");
        foreach (var destructor in from ctor in dt.Ctors
                                   let index = 0
                                   from dtor in ctor.Destructors
                                   where dtor.EnclosingCtors[0] == ctor
                                   select dtor.CorrespondingFormals[0] into arg
                                   where !arg.IsGhost
                                   select IdProtect(arg.GetOrCreateCompileName(dt.CodeGenIdGenerator))) {
          w.WriteLine("@property");
          w.NewBlockPy($"def {destructor}(self):")
            .WriteLine($"return self._get().{destructor}");
        }
        foreach (var ctor in dt.Ctors.Where(ctor => !ctor.IsGhost)) {
          w.WriteLine("@property");
          w.NewBlockPy($"def {ConstructorCheckName(ctor)}(self) -> bool:")
            .WriteLine($"return self._get().{ConstructorCheckName(ctor)}");
        }
      }

      foreach (var ctor in dt.Ctors.Where(ctor => !ctor.IsGhost)) {
        // Class-level fields don't work in all python version due to metaclasses.
        // Adding a more restrictive type would be desirable, but Python expects their definition to precede this.
        var argListX = dt.TypeArgs.Where(NeedsTypeDescriptor)
          .Select(tp => $"('{IdProtect(tp.GetCompileName(Options))}', {Helper("Any")})");
        var argListY = ctor.Destructors.Where(d => !d.IsGhost)
          .Select(d => $"('{IdProtect(d.CorrespondingFormals[0].CompileName)}', {Helper("Any")})");
        var argList = argListX.Concat(argListY).Comma();
        var namedtuple = $"{Helper("NamedTuple")}('{IdProtect(ctor.GetCompileName(Options))}', [{argList}])";
        var header = $"class {DtCtorDeclarationName(ctor)}({DtT}, {namedtuple}):";
        var constructor = wr.NewBlockPy(header, close: BlockStyle.Newline);
        DatatypeFieldsAndConstructor(ctor, constructor);

        // @property
        // def is_Ctor0(self) -> bool:
        //   return isinstance(self, Dt_Ctor0) }
        btw.WriteLine("@property");
        btw.NewBlockPy($"def {ConstructorCheckName(ctor)}(self) -> bool:")
          .WriteLine($"return isinstance(self, {DtCtorDeclarationName(ctor)})");
      }

      return new ClassWriter(this, btw, btw);
    }

    private void DatatypeFieldsAndConstructor(DatatypeCtor ctor, ConcreteSyntaxTree wr) {
      var dt = ctor.EnclosingDatatype;

      // Dt.Ctor
      var fString = (dt.EnclosingModuleDefinition.TryToAvoidName ? "" : dt.EnclosingModuleDefinition.Name + ".") +
                dt.Name + "." + ctor.Name;

      // {self.Dtor0}, {self.Dtor1}, ..., {self.DtorN}
      var args = ctor.Formals
        .Where(f => !f.IsGhost)
        .Select(f => {
          if (f.Type.IsStringType && UnicodeCharEnabled) {
            return $"{{self.{IdProtect(f.CompileName)}.VerbatimString(True)}}";
          } else {
            return $"{{{DafnyRuntimeModule}.string_of(self.{IdProtect(f.CompileName)})}}";
          }
        })
        .Comma();

      if (args.Length > 0 && dt is not CoDatatypeDecl) {
        fString += $"({args})";
      }

      wr.NewBlockPy("def __dafnystr__(self) -> str:")
        .WriteLine($"return f\'{fString.Replace("\'", "\\\'")}\'");

      var argList = ctor.Formals
        .Where(f => !f.IsGhost)
        .Select(f => $"self.{IdProtect(f.CompileName)} == __o.{IdProtect(f.CompileName)}");
      var suffix = args.Length > 0 ? $" and {string.Join(" and ", argList)}" : "";

      wr.NewBlockPy("def __eq__(self, __o: object) -> bool:")
        .WriteLine($"return isinstance(__o, {DtCtorDeclarationName(ctor)}){suffix}");

      // The named tuple also contains the type descriptors, which are not part of the value. Equal type descriptors can be
      // different objects, so they must not take part in the hash.
      var hash = dt.TypeArgs.Any(NeedsTypeDescriptor)
        ? $"hash(({string.Concat(ctor.Formals.Where(f => !f.IsGhost).Select(f => $"self.{IdProtect(f.CompileName)}, "))}))"
        : "super().__hash__()";
      wr.NewBlockPy("def __hash__(self) -> int:")
        .WriteLine($"return {hash}");
    }

    private string DtCtorDeclarationName(DatatypeCtor ctor, bool full = false) {
      var dt = ctor.EnclosingDatatype;
      var local = !IsForeignGroupModule(dt.EnclosingModuleDefinition) &&
        (!full || dt.EnclosingModuleDefinition.RecursiveGroup is { } group && group == enclosingModule?.RecursiveGroup);
      return local ? $"{IdName(dt)}_{ctor.GetCompileName(Options)}" : QualifiedName(dt, "_" + ctor.GetCompileName(Options));
    }

    protected IClassWriter DeclareType(TopLevelDecl d, SubsetTypeDecl.WKind witnessKind, Expression witness, ConcreteSyntaxTree wr) {
      Contract.Requires(d is SubsetTypeDecl or NewtypeDecl);

      var cw = (ClassWriter)CreateClass(IdProtect(d.EnclosingModuleDefinition.GetCompileName(Options)), d, wr);
      var w = cw.MethodWriter;
      var udt = UserDefinedType.FromTopLevelDecl(d.Origin, d);
      var genericNewtype = d is NewtypeDecl && Options.Get(CommonOptionBag.ExtendedNewtypeBases) && d.TypeArgs.Count != 0;
      var hasDescriptors = genericNewtype || (d is SubsetTypeDecl subsetType && DefaultHasTypeDescriptors(subsetType));
      var parameters = hasDescriptors ? d.TypeArgs.Where(NeedsTypeDescriptor).Comma(FormatDefaultTypeParameterValue) : "";
      w.WriteLine("@staticmethod");
      var block = w.NewBlockPy($"def {DefaultName(d)}({parameters}):");
      var wStmts = block.Fork();
      block.Write(hasDescriptors ? "return lambda: " : "return ");
      if (witnessKind == SubsetTypeDecl.WKind.Compiled) {
        block.Append(Expr(witness, false, wStmts));
      } else {
        block.Write(TypeInitializationValue(udt, block, d.Origin, false, hasDescriptors));
      }
      block.WriteLine();

      GenerateIsMethod((RedirectingTypeDecl)d, w);

      if (d is NewtypeDecl newtypeDecl && newtypeDecl.Traits.Count != 0) {
        // in constructor:
        //   self._value = value
        cw.ConstructorWriter.WriteLine("self._value = value");
      }

      return cw;
    }

    protected override IClassWriter DeclareNewtype(NewtypeDecl nt, ConcreteSyntaxTree wr) {
      return DeclareType(nt, nt.WitnessKind, nt.Witness, wr);
    }

    protected override void DeclareSubsetType(SubsetTypeDecl sst, ConcreteSyntaxTree wr) {
      DeclareType(sst, sst.WitnessKind, sst.Witness, wr);
    }

    void GenerateIsMethod(RedirectingTypeDecl declWithConstraints, ConcreteSyntaxTree wr) {
      Contract.Requires(declWithConstraints is SubsetTypeDecl or NewtypeDecl);

      if (declWithConstraints.ConstraintIsCompilable) {
        var type = UserDefinedType.FromTopLevelDecl(declWithConstraints.Tok, (TopLevelDecl)declWithConstraints);

        wr.Write($"def {IsMethodName}(");

        var sep = "";
        var count = WriteRuntimeTypeDescriptorsFormals(TypeArgumentInstantiation.ListFromFormals(declWithConstraints.TypeArgs), wr, ref sep,
          FormatDefaultTypeParameterValue);
        wr.Write(sep);

        var sourceFormal = new Formal(declWithConstraints.Tok, "_source", type, true, false, null);
        var wrBody = wr.NewBlockPy($"{IdName(sourceFormal)}):");
        GenerateIsMethodBody(declWithConstraints, sourceFormal, wrBody);
      }
    }

    protected override void GetNativeInfo(NativeType.Selection sel, out string name, out string literalSuffix, out bool needsCastAfterArithmetic) {
      literalSuffix = "";
      needsCastAfterArithmetic = false;
      switch (sel) {
        case NativeType.Selection.Byte:
        case NativeType.Selection.SByte:
        case NativeType.Selection.UShort:
        case NativeType.Selection.Short:
        case NativeType.Selection.UInt:
        case NativeType.Selection.Int:
        case NativeType.Selection.Number:
        case NativeType.Selection.ULong:
        case NativeType.Selection.Long:
          name = "int"; break;
        default:
          Contract.Assert(false); // unexpected native type
          throw new Cce.UnreachableException(); // to please the compiler
      }
    }

    private class ClassWriter : IClassWriter {
      private readonly PythonCodeGenerator Compiler;
      public readonly ConcreteSyntaxTree ConstructorWriter;
      public readonly ConcreteSyntaxTree MethodWriter;

      public ClassWriter(PythonCodeGenerator compiler, ConcreteSyntaxTree constructorWriter, ConcreteSyntaxTree methodWriter) {
        Contract.Requires(compiler != null);
        Contract.Requires(methodWriter != null);
        Contract.Requires(constructorWriter != null);
        Compiler = compiler;
        ConstructorWriter = constructorWriter;
        MethodWriter = methodWriter;
      }

      public ConcreteSyntaxTree CreateMethod(MethodOrConstructor m, List<TypeArgumentInstantiation> typeArgs, bool createBody,
        bool forBodyInheritance, bool lookasideBody) {
        return Compiler.CreateMethod(m, typeArgs, createBody, MethodWriter, forBodyInheritance, lookasideBody);
      }

      public ConcreteSyntaxTree SynthesizeMethod(Method m, List<TypeArgumentInstantiation> typeArgs, bool createBody, bool forBodyInheritance, bool lookasideBody) {
        throw new UnsupportedFeatureException(Token.NoToken, Feature.MethodSynthesis);
      }

      public ConcreteSyntaxTree CreateFunction(string name, List<TypeArgumentInstantiation> typeArgs,
          List<Formal> formals, Type resultType, IOrigin tok, bool isStatic, bool createBody, MemberDecl member,
          bool forBodyInheritance, bool lookasideBody) {
        return Compiler.CreateFunction(name, typeArgs, formals, resultType, tok, isStatic, createBody, member,
          MethodWriter, forBodyInheritance, lookasideBody);
      }

      public ConcreteSyntaxTree CreateGetter(string name, TopLevelDecl enclosingDecl, Type resultType, IOrigin tok,
          bool isStatic, bool isConst, bool createBody, MemberDecl member, bool forBodyInheritance) {
        return Compiler.CreateGetter(name, resultType, tok, isStatic, createBody, MethodWriter);
      }

      public ConcreteSyntaxTree CreateGetterSetter(string name, Type resultType, IOrigin tok,
          bool createBody, MemberDecl member, out ConcreteSyntaxTree setterWriter, bool forBodyInheritance) {
        return Compiler.CreateGetterSetter(name, createBody, out setterWriter, methodWriter: MethodWriter);
      }

      public void DeclareField(string name, TopLevelDecl enclosingDecl, bool isStatic, bool isConst, Type type,
          IOrigin tok, string rhs, Field field) {
        Compiler.DeclareField(name, isStatic, isConst, type, tok, rhs, ConstructorWriter);
      }

      public void InitializeField(Field field, Type instantiatedFieldType, TopLevelDeclWithMembers enclosingClass) {
        throw new Cce.UnreachableException();
      }

      public ConcreteSyntaxTree ErrorWriter() => MethodWriter;

      public void Finish() {

      }
    }

    protected override bool DestructorsAreFields => true;

    private string DefaultName(TopLevelDecl type) => HelperName(type, "default", true);

    protected override string CompanionMemberIdName(MemberDecl member) {
      if (member is Method { FunctionFromWhichThisIsByMethodDecl: { } function }) {
        // This is the body of the function, so callers use the name of the function
        return CompanionMemberIdName(function);
      }
      if (member is { OverriddenMember: not null, EnclosingClass: NewtypeDecl } || NeedsInstanceForwarder(member)) {
        // The type also has an instance member with the ordinary name
        return "_Companion_" + IdName(member);
      }
      return base.CompanionMemberIdName(member);
    }

    private void DeclareField(string name, bool isStatic, bool isConst, Type type, IOrigin tok, string rhs,
        ConcreteSyntaxTree fieldWriter) {
      fieldWriter.Write($"self.{name}: {TypeName(type, fieldWriter, tok)}");
      if (rhs != null) {
        fieldWriter.Write($" = {rhs}");
      }
      fieldWriter.WriteLine();
    }

    private ConcreteSyntaxTree CreateGetterSetter(string name, bool createBody, out ConcreteSyntaxTree setterWriter, ConcreteSyntaxTree methodWriter) {
      methodWriter.WriteLine("@property");
      var getterWriter = methodWriter.NewBlockPy(header: $"def {name}(self):");
      methodWriter.WriteLine($"@{name}.setter");
      setterWriter = methodWriter.NewBlockPy(header: $"def {name}(self, value):");
      if (createBody) {
        return getterWriter;
      }
      getterWriter.WriteLine($"return self.{InternalFieldPrefix}{name}");
      setterWriter.WriteLine($"self.{InternalFieldPrefix}{name} = value");
      setterWriter = null;
      return null;
    }

    private ConcreteSyntaxTree CreateGetter(string name, Type resultType, IOrigin tok, bool isStatic, bool createBody, ConcreteSyntaxTree methodWriter) {
      if (!createBody) { return null; }
      methodWriter.WriteLine(isStatic ? $"@{DafnyRuntimeModule}.classproperty" : "@property");
      return methodWriter.NewBlockPy(header: $"def {name}({(isStatic ? "instance" : "self")}):");
    }

    private ConcreteSyntaxTree CreateMethod(MethodOrConstructor m, List<TypeArgumentInstantiation> typeArgs, bool createBody,
        ConcreteSyntaxTree wr, bool forBodyInheritance, bool lookasideBody) {
      var customReceiver = !forBodyInheritance && NeedsCustomReceiver(m);
      if (m.IsStatic || customReceiver) { wr.WriteLine("@staticmethod"); }
      var protectedName = !forBodyInheritance ? CompanionMemberIdName(m) : IdName(m);
      wr.Write($"def {protectedName}(");
      var sep = "";
      WriteFormals(ForTypeDescriptors(typeArgs, m.EnclosingClass, m, lookasideBody), m.Ins, m.IsStatic, customReceiver, ref sep, wr);
      var body = wr.NewBlockPy("):", close: BlockStyle.Newline);
      if (createBody) {
        if (m.Body.Body.All(s => s.IsGhost)) {
          body.WriteLine("pass");
        }
        return body;
      }
      body.WriteLine("pass");
      return null;
    }

    protected override ConcreteSyntaxTree EmitMethodReturns(MethodOrConstructor m, ConcreteSyntaxTree wr) {
      if (m.Outs.Any(f => !f.IsGhost)) {
        var beforeReturnBlock = wr.Fork();
        EmitReturn(m.Outs, wr);
        return beforeReturnBlock;
      }
      return wr;
    }

    private void WriteFormals(List<TypeArgumentInstantiation> typeParams, List<Formal> formals, bool isStatic,
      bool customReceiver, ref string sep, ConcreteSyntaxTree wr) {
      if (!isStatic && !customReceiver) {
        wr.Write(sep + "self");
        sep = ", ";
      }
      WriteRuntimeTypeDescriptorsFormals(typeParams, wr, ref sep, FormatDefaultTypeParameterValue);
      if (customReceiver) {
        wr.Write(sep + "self");
        sep = ", ";
      }
      hasReceiver = !isStatic;
      WriteFormals(sep, formals, wr);
      hasReceiver = false;
    }

    private ConcreteSyntaxTree CreateFunction(string name, List<TypeArgumentInstantiation> typeArgs,
      List<Formal> formals, Type resultType, IOrigin tok, bool isStatic, bool createBody, MemberDecl member,
      ConcreteSyntaxTree wr, bool forBodyInheritance, bool lookasideBody) {
      if (!createBody) { return null; }
      var customReceiver = !forBodyInheritance && NeedsCustomReceiver(member);
      if (isStatic || customReceiver) { wr.WriteLine("@staticmethod"); }
      var protectedName = !forBodyInheritance ? CompanionMemberIdName(member) : IdName(member);
      wr.Write($"def {protectedName}(");
      var sep = "";
      WriteFormals(ForTypeDescriptors(typeArgs, member.EnclosingClass, member, lookasideBody), formals, isStatic, customReceiver, ref sep, wr);
      return wr.NewBlockPy("):", close: BlockStyle.Newline);
    }

    // Unlike the other compilers, we use lambdas to model type descriptors here.
    protected override bool KeepsConstantDefaults => true;

    protected override string ConstantDefaultOnce(TopLevelDeclWithMembers enclosingType, Type type, string key, string value, ConcreteSyntaxTree wr, IOrigin tok) {
      return $"{DafnyRuntimeModule}.constant_default({key}, lambda: {value})";
    }

    protected override string WithTypeKey(string descriptor, string key) => $"{DafnyRuntimeModule}.KeyedTypeDescriptor({descriptor}, {key})";
    protected override string TypeKeyOfDescriptor(string descriptor) => $"{DafnyRuntimeModule}.type_key({descriptor})";

    protected override string TypeDescriptorWithoutKey(Type type, ConcreteSyntaxTree wr, IOrigin tok) {
      Contract.Requires(type != null);
      Contract.Requires(tok != null);
      Contract.Requires(wr != null);

      var simplifiedType = DatatypeWrapperEraser.SimplifyTypeAndTrimSubsetTypes(Options, type);
      return simplifiedType switch {
        // the default of a total arrow type is a function that returns the default of the result type
        UserDefinedType { ResolvedClass: SubsetTypeDecl } arrow when ArrowType.IsTotalArrowTypeName(arrow.Name) =>
          $"{DafnyDefaults}.function({TypeDescriptor(arrow.TypeArgs.Last(), wr, tok)})",
        var x when x.IsBuiltinArrowType => $"{DafnyDefaults}.pointer",
        // unresolved proxy; just treat as bool, since no particular type information is apparently needed for this type
        BoolType or TypeProxy => $"{DafnyDefaults}.bool",
        CharType => UnicodeCharEnabled ? $"{DafnyDefaults}.codepoint" : $"{DafnyDefaults}.char",
        IntType or BitvectorType => $"{DafnyDefaults}.int",
        RealType => $"{DafnyDefaults}.real",
        SeqType or SetType or MultiSetType or MapType => TypeHelperName(simplifiedType.NormalizeExpandKeepConstraints()),
        UserDefinedType udt => udt.ResolvedClass switch {
          TypeParameter tp => TypeParameterDescriptor(tp),
          // the default is an empty array
          NonNullTypeDecl { Class: ArrayClassDecl } => $"(lambda: {TypeInitializationValue(simplifiedType, wr, tok, false, true)})",
          ClassLikeDecl or NonNullTypeDecl => $"{DafnyDefaults}.pointer",
          DatatypeDecl => DatatypeDescriptor(udt, udt.TypeArgs, udt.Origin),
          NewtypeDecl or SubsetTypeDecl => CustomDescriptor(udt),
          _ => throw new Cce.UnreachableException()
        },
        _ => throw new Cce.UnreachableException()
      };

      string TypeParameterDescriptor(TypeParameter typeParameter) {
        if (TypeDescriptorIsInReceiver(typeParameter) || typeParameter.Parent is IteratorDecl) {
          return $"self.{typeParameter.GetCompileName(Options)}";
        }
        if (thisContext != null && thisContext.ParentFormalTypeParametersToActuals.TryGetValue(typeParameter, out var instantiatedTypeParameter)) {
          return TypeDescriptor(instantiatedTypeParameter, wr, tok);
        }
        return FormatDefaultTypeParameterValue(type.AsTypeParameter);
      }

      string CustomDescriptor(UserDefinedType userDefinedType) {
        var descriptor = $"{TypeName_UDT(FullTypeName(userDefinedType), userDefinedType, wr, userDefinedType.Origin)}.{DefaultName(userDefinedType.ResolvedClass)}";
        if (userDefinedType.ResolvedClass is NewtypeDecl declaration &&
            Options.Get(CommonOptionBag.ExtendedNewtypeBases) && declaration.TypeArgs.Count != 0) {
          var arguments = TypeArgumentInstantiation.ListFromClass(declaration, userDefinedType.TypeArgs)
            .Where(ta => NeedsTypeDescriptor(ta.Formal)).Comma(ta => TypeDescriptorForFormal(ta.Formal, ta.Actual, wr, tok));
          return $"{descriptor}({arguments})";
        }
        return userDefinedType.ResolvedClass is SubsetTypeDecl subsetType && DefaultHasTypeDescriptors(subsetType)
          ? $"{descriptor}({DefaultTypeDescriptorArguments(userDefinedType, wr, tok)})"
          : descriptor;
      }

      string DatatypeDescriptor(UserDefinedType udt, List<Type> typeArgs, IOrigin tok) {
        var dt = (DatatypeDecl)udt.ResolvedClass;
        var w = new ConcreteSyntaxTree();
        if (dt is TupleTypeDecl) {
          w.Write($"{DafnyDefaults}.tuple(");
        } else {
          w.Write($"{TypeName_UDT(FullTypeName(udt), udt, wr, tok)}.{DefaultName(dt)}(");
        }
        EmitTypeDescriptorsActuals(UsedTypeParameters(dt, typeArgs, true), tok, w, true);
        w.Write(")");
        return w.ToString();
      }
    }

    protected override ConcreteSyntaxTree EmitNullTest(bool testIsNull, ConcreteSyntaxTree wr) {
      var wrTarget = wr.ForkInParens();
      wr.Write(testIsNull ? " == None" : " != None");
      return wrTarget;
    }

    protected override ConcreteSyntaxTree EmitTailCallStructure(MemberDecl member, ConcreteSyntaxTree wr) {
      if (!member.IsStatic) {
        wr.WriteLine("_this = self");
      }
      wr = wr.NewBlockPy($"while True:").NewBlockPy($"with {DafnyRuntimeModule}.label():");
      var body = wr.Fork();
      wr.WriteLine("break");
      return body;
    }

    protected override void EmitJumpToTailCallStart(ConcreteSyntaxTree wr) {
      wr.WriteLine($"raise {DafnyRuntimeModule}.TailCall()");
    }

    internal override string TypeName(Type type, ConcreteSyntaxTree wr, IOrigin tok, MemberDecl/*?*/ member = null) {
      Contract.Ensures(Contract.Result<string>() != null);
      Contract.Assume(type != null);  // precondition; this ought to be declared as a Requires in the superclass

      var xType = DatatypeWrapperEraser.SimplifyType(Options, type);

      if (xType.IsObjectQ) {
        return "object";
      }

      if (xType.AsNewtype != null && member == null) {
        // when member is given, use UserDefinedType case below
        var newtypeDecl = xType.AsNewtype;
        if (newtypeDecl.NativeType is { } nativeType) {
          return GetNativeTypeName(nativeType);
        }
        return TypeName(newtypeDecl.ConcreteBaseType(xType.TypeArgs), wr, tok);
      }

      switch (xType) {
        case BoolType:
          return "bool";
        case CharType:
          return "str";
        case IntType or BigOrdinalType or BitvectorType:
          return "int";
        case RealType:
          return $"{DafnyRuntimeModule}.BigRational";
        case UserDefinedType udt: {
            var s = FullTypeName(udt, member);
            return TypeName_UDT(s, udt, wr, udt.Origin);
          }
        case CollectionType:
          return TypeHelperName(xType);
      }

      // TODO: I'm not 100% sure this is exhaustive yet
      Contract.Assert(false);
      throw new Cce.UnreachableException();
    }

    private string FullName(TopLevelDecl decl, string suffix = "") {
      if (IsForeignGroupModule(decl.EnclosingModuleDefinition)) {
        return string.Join('.', decl.EnclosingModuleDefinition.GetCompileName(Options).Split('.').Select(PublicModuleIdProtect)
          .Append(base.IdName(decl) + suffix));
      }
      if (decl.EnclosingModuleDefinition.RecursiveGroup is { } group && group == enclosingModule?.RecursiveGroup) {
        return IdName(decl) + suffix;
      }
      var name = IdProtect(decl.GetCompileName(Options)) + suffix;
      if (decl.EnclosingModuleDefinition != enclosingModule) {
        return $"{NameInFile(NameOfImport(decl.EnclosingModuleDefinition), enclosingModule)}.{name}";
      }
      return LocalDeclarationName(name);
    }

    protected override string NativeZero(NativeType nativeType) {
      return "int(0)";
    }

    protected override string TypeInitializationValue(Type type, ConcreteSyntaxTree wr, IOrigin tok,
        bool usePlaceboValue, bool constructTypeParameterDefaultsFromTypeDescriptors) {

      if (usePlaceboValue) {
        return "None";
      }

      var xType = type.NormalizeExpandKeepConstraints();

      if (xType.IsObjectQ) {
        return "None";
      }

      switch (xType) {
        case BoolType:
          return "False";
        case CharType:
          return UnicodeCharEnabled ? $"{DafnyRuntimeModule}.CodePoint({CharType.DefaultValueAsString})" : CharType.DefaultValueAsString;
        case IntType or BigOrdinalType or BitvectorType:
          return "int(0)";
        case RealType:
          return $"{DafnyRuntimeModule}.BigRational()";
        case CollectionType:
          if (xType is SeqType { Arg: { IsCharType: true } }) {
            var wrString = new ConcreteSyntaxTree();
            StringLiteralWrapper(wrString).Write("\"\"");
            return wrString.ToString();
          } else {
            return $"{TypeHelperName(xType)}({{}})";
          }
        case UserDefinedType udt: {
            var cl = udt.ResolvedClass;
            Contract.Assert(cl != null);
            switch (cl) {
              case SubsetTypeDecl td:
                switch (td.WitnessKind) {
                  case SubsetTypeDecl.WKind.Compiled:
                    return TypeName_UDT(FullName(cl), udt, wr, udt.Origin) +
                           (DefaultHasTypeDescriptors(td) ? $".default({DefaultTypeDescriptorArguments(udt, wr, tok)})()" : ".default()");
                  case SubsetTypeDecl.WKind.Special:
                    if (ArrowType.IsPartialArrowTypeName(td.Name)) {
                      return "None";
                    }
                    if (td is NonNullTypeDecl decl) {
                      if (decl.Class is ArrayClassDecl arr) {
                        return $"{DafnyArrayClass}(None, {Enumerable.Repeat("0", arr.Dims).Comma()})";
                      }
                      return "None";
                    }
                    Contract.Assert(udt.TypeArgs.Any() && ArrowType.IsTotalArrowTypeName(td.Name));
                    var rangeDefaultValue = TypeInitializationValue(udt.TypeArgs.Last(), wr, tok, usePlaceboValue,
                      constructTypeParameterDefaultsFromTypeDescriptors);
                    // The final TypeArg contains the result type
                    var arguments = udt.TypeArgs.SkipLast(1).Comma((_, i) => idGenerator.FreshId("x"));
                    // Evaluate the default result once, outside the function, because it can allocate and a function gives
                    // equal results for equal arguments.
                    var result = idGenerator.FreshId("_result");
                    return $"(lambda {result}: lambda {arguments}: {result})({rangeDefaultValue})";
                  default:
                    return WitnessLessInitializationValue(udt, wr, tok, usePlaceboValue, constructTypeParameterDefaultsFromTypeDescriptors);
                }

              case NewtypeDecl td:
                if (td.WitnessKind == SubsetTypeDecl.WKind.Compiled) {
                  var name = TypeName_UDT(FullName(cl), udt, wr, udt.Origin);
                  if (Options.Get(CommonOptionBag.ExtendedNewtypeBases) && td.TypeArgs.Count != 0) {
                    var arguments = TypeArgumentInstantiation.ListFromClass(td, udt.TypeArgs)
                      .Where(ta => NeedsTypeDescriptor(ta.Formal)).Comma(ta => TypeDescriptorForFormal(ta.Formal, ta.Actual, wr, tok));
                    return $"{name}.{DefaultName(td)}({arguments})()";
                  }
                  return $"{name}.{DefaultName(td)}()";
                } else {
                  return WitnessLessInitializationValue(udt, wr, tok, usePlaceboValue, constructTypeParameterDefaultsFromTypeDescriptors);
                }

              case DatatypeDecl dt:
                var relevantTypeArgs = UsedTypeParameters(dt, udt.TypeArgs, true).ConvertAll(ta => ta.Actual);
                return dt is TupleTypeDecl
                  ? $"({relevantTypeArgs.Comma(arg => DefaultValue(arg, wr, tok, constructTypeParameterDefaultsFromTypeDescriptors))}{(relevantTypeArgs.Count == 1 ? "," : "")})"
                  : $"{FullName(cl)}.{DefaultName(dt)}({relevantTypeArgs.Comma(arg => TypeDescriptor(arg, wr, tok))})()";

              case TypeParameter tp:
                return constructTypeParameterDefaultsFromTypeDescriptors
                  ? $"{TypeDescriptor(udt, wr, tok)}()"
                  : $"{FormatDefaultTypeParameterValue(tp)}()";

              case AbstractTypeDecl opaque:
                return FormatDefaultTypeParameterValue(opaque);

              case ClassDecl:
              case TraitDecl:
              case ArrowTypeDecl:
                return "None";
            }
            break;
          }
      }

      Contract.Assert(false);
      throw new Cce.UnreachableException();  // unexpected type
    }

    protected override string TypeName_UDT(string fullCompileName, List<TypeParameter.TPVariance> variance,
        List<Type> typeArgs, ConcreteSyntaxTree wr, IOrigin tok, bool omitTypeArguments) {
      return fullCompileName;
    }

    internal override string TypeName_Companion(Type type, ConcreteSyntaxTree wr, IOrigin tok, MemberDecl member) {
      type = UserDefinedType.UpcastToMemberEnclosingType(type, member);

      if (type.NormalizeExpandKeepConstraints() is UserDefinedType udt) {
        if ((udt.ResolvedClass is DatatypeDecl dt && DatatypeWrapperEraser.IsErasableDatatypeWrapper(Options, dt, out _)) ||
            udt.ResolvedClass is SubsetTypeDecl or NewtypeDecl) {
          var s = FullTypeName(udt, member);
          return TypeName_UDT(s, udt, wr, udt.Origin);
        }
      }
      return TypeName(type, wr, tok, member);
    }

    protected override void TypeArgDescriptorUse(bool isStatic, bool lookasideBody, TopLevelDeclWithMembers cl, out bool needsTypeParameter, out bool needsTypeDescriptor) {
      needsTypeDescriptor = false;
      needsTypeParameter = false;
      switch (cl) {
        case DatatypeDecl or NewtypeDecl:
          needsTypeDescriptor = true;
          break;
        case TraitDecl:
          needsTypeDescriptor = isStatic || lookasideBody;
          break;
        case ClassDecl:
          needsTypeDescriptor = isStatic;
          break;
      }
    }

    protected override bool DeclareFormal(string prefix, string name, Type type, IOrigin tok, bool isInParam, ConcreteSyntaxTree wr) {
      if (isInParam) {
        wr.Write($"{prefix}{(hasReceiver ? NameBesideSelf(name) : name)}");
        return true;
      } else {
        return false;
      }
    }

    protected override void DeclareLocalVar(string name, Type type, IOrigin tok, bool leaveRoomForRhs, string rhs,
        ConcreteSyntaxTree wr) {
      wr.Write(name);
      if (type != null) { wr.Write($": {TypeName(type, wr, tok)}"); }
      if (rhs != null) { wr.Write($" = {rhs}"); }
      if (!leaveRoomForRhs) {
        wr.WriteLine();
      }
    }

    protected override ConcreteSyntaxTree DeclareLocalVar(string name, Type type, IOrigin tok, ConcreteSyntaxTree wr) {
      var w = new ConcreteSyntaxTree();
      wr.FormatLine($"{name} = {w}");
      return w;
    }

    protected override bool UseReturnStyleOuts(MethodOrConstructor m, int nonGhostOutCount) => true;
    protected override bool SupportsMultipleReturns => true;

    protected override void DeclareLocalOutVar(string name, Type type, IOrigin tok, string rhs, bool useReturnStyleOuts,
        ConcreteSyntaxTree wr) {
      DeclareLocalVar(name, type, tok, false, rhs, wr);
    }

    protected override void EmitActualTypeArgs(List<Type> typeArgs, IOrigin tok, ConcreteSyntaxTree wr) {
      // emit nothing
    }

    protected override void EmitPrintStmt(ConcreteSyntaxTree wr, Expression arg) {
      var wStmts = wr.Fork();
      wr.Write($"{DafnyRuntimeModule}.print(");
      EmitToString(wr, arg, wStmts);
      wr.WriteLine(")");
    }

    private void EmitToString(ConcreteSyntaxTree wr, Expression arg, ConcreteSyntaxTree wStmts) {
      if (UnicodeCharEnabled && DatatypeWrapperEraser.SimplifyTypeAndTrimNewtypes(Options, arg.Type).IsStringType) {
        TrParenExpr(arg, wr, false, wStmts);
        wr.Write(".VerbatimString(False)");
      } else {
        wr.Write($"{DafnyRuntimeModule}.string_of(");
        wr.Append(Expr(arg, false, wStmts));
        wr.Write(")");
      }
    }

    protected override void EmitReturn(List<Formal> outParams, ConcreteSyntaxTree wr) {
      outParams = outParams.Where(f => !f.IsGhost).ToList();
      wr.Write("return");
      if (outParams.Count > 0) {
        wr.Write($" {outParams.Comma(IdName)}");
      }
      wr.WriteLine();
    }

    protected override ConcreteSyntaxTree CreateLabeledCode(string label, bool createContinueLabel, ConcreteSyntaxTree wr) {
      var manager = createContinueLabel ? "c_label" : "label";
      var block = wr.NewBlockPy($"with {DafnyRuntimeModule}.{manager}(\"{label}\"):");
      var core = block.Fork();
      block.WriteLine("pass");
      return core;
    }

    protected override void EmitBreak(string label, ConcreteSyntaxTree wr) {
      wr.WriteLine(label != null ? $"raise {DafnyRuntimeModule}.Break(\"{label}\")" : "break");
    }

    protected override void EmitContinue(string label, ConcreteSyntaxTree wr) {
      wr.WriteLine($"raise {DafnyRuntimeModule}.Continue(\"{label}\")");
    }

    protected override void EmitYield(ConcreteSyntaxTree wr) {
      wr.WriteLine("yield");
    }

    protected override void EmitAbsurd(string message, ConcreteSyntaxTree wr) {
      if (message == null) {
        message = "unexpected control point";
      }
      wr.WriteLine($"raise Exception(\"{message}\")");
    }

    protected override void EmitHalt(IOrigin tok, Expression messageExpr, ConcreteSyntaxTree wr) {
      Contract.Requires(tok != null);
      var wStmts = wr.Fork();
      wr.Write($"raise {DafnyRuntimeModule}.HaltException(");
      wr.Write($"\"{tok.OriginToString(Options)}: \" + ");
      EmitToString(wr, messageExpr, wStmts);
      wr.WriteLine(")");
    }

    protected override ConcreteSyntaxTree EmitIf(out ConcreteSyntaxTree guardWriter, bool hasElse, ConcreteSyntaxTree wr) {
      wr.Write("if ");
      guardWriter = wr.Fork();
      return wr.NewBlockPy(":", hasElse ? "el" : "");
    }

    protected override ConcreteSyntaxTree EmitBlock(ConcreteSyntaxTree wr) {
      //This encoding does not provide a new scope
      return wr.NewBlockPy("if True:");
    }

    protected override ConcreteSyntaxTree EmitForStmt(IOrigin tok, IVariable loopIndex, bool goingUp, string endVarName,
      List<Statement> body, List<Label> labels, ConcreteSyntaxTree wr) {
      string iterator;
      var lowWr = new ConcreteSyntaxTree();
      string argumentRemainder;
      if (endVarName == null) {
        iterator = Helper("count");
        argumentRemainder = goingUp ? "" : "-1, -1";
      } else {
        iterator = "range";
        argumentRemainder = goingUp ? $", {endVarName}" : $"-1, {endVarName}-1, -1";
      }
      wr.Format($"for {IdName(loopIndex)} in {iterator}({lowWr}{argumentRemainder})");
      var bodyWr = wr.NewBlockPy($":");
      bodyWr = EmitContinueLabel(labels, bodyWr);
      TrStmtList(body, bodyWr);

      // Going down, "-1" follows the expression, which may have operators that bind less tightly than "-"
      return goingUp ? lowWr : lowWr.ForkInParens();
    }

    protected override string BooleanNegationOperator => "not ";

    protected override ConcreteSyntaxTree CreateWhileLoop(out ConcreteSyntaxTree guardWriter, ConcreteSyntaxTree wr) {
      wr.Write("while ");
      guardWriter = wr.Fork();
      var wBody = wr.NewBlockPy(":");
      return wBody;
    }

    protected override ConcreteSyntaxTree CreateForLoop(string indexVar, Action<ConcreteSyntaxTree> boundAction, ConcreteSyntaxTree wr, string start = null) {
      var lowerBound = start == null ? "" : start + ", ";
      var boundWriter = new ConcreteSyntaxTree();
      boundAction(boundWriter);
      var bound = boundWriter.ToString();
      return wr.NewBlockPy($"for {indexVar} in range({lowerBound}{bound}):");
    }

    protected override ConcreteSyntaxTree CreateDoublingForLoop(string indexVar, int start, ConcreteSyntaxTree wr) {
      return wr.NewBlockPy($"for {indexVar} in {DafnyRuntimeModule}.Doubler({start}):");
    }

    protected override void EmitIncrementVar(string varName, ConcreteSyntaxTree wr) {
      wr.WriteLine($"{varName} += 1");
    }

    protected override void EmitDecrementVar(string varName, ConcreteSyntaxTree wr) {
      wr.WriteLine($"{varName} -= 1");
    }

    protected override string GetQuantifierName(string bvType) {
      return $"{DafnyRuntimeModule}.quantifier";
    }

    protected override ConcreteSyntaxTree CreateForeachLoop(string tmpVarName, Type collectionElementType, IOrigin tok,
      out ConcreteSyntaxTree collectionWriter, ConcreteSyntaxTree wr) {
      collectionWriter = new ConcreteSyntaxTree();
      wr.WriteLine($"{tmpVarName}: {TypeName(collectionElementType, wr, tok)}")
        .Format($"for {tmpVarName} in {collectionWriter}:");
      return wr.NewBlockPy();
    }

    protected override void EmitDowncastVariableAssignment(string boundVarName, Type boundVarType, string tmpVarName,
      Type sourceType, bool introduceBoundVar, IOrigin tok, ConcreteSyntaxTree wr) {
      wr.WriteLine($"{boundVarName}{(introduceBoundVar ? $": {TypeName(boundVarType, wr, tok)}" : "")} = {tmpVarName}");
    }

    protected override ConcreteSyntaxTree CreateForeachIngredientLoop(string boundVarName, int L, string tupleTypeArgs,
        out ConcreteSyntaxTree collectionWriter, ConcreteSyntaxTree wr) {
      collectionWriter = new ConcreteSyntaxTree();
      return wr.Format($"for {boundVarName} in {collectionWriter}:").NewBlockPy();
    }

    protected override void EmitNew(Type type, IOrigin tok, CallStmt initCall, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      var cl = ((UserDefinedType)type.NormalizeExpand()).ResolvedClass;
      var ctor = (Constructor)initCall?.Method;  // correctness of cast follows from precondition of "EmitNew"
      var sep = "";
      wr.Write($"{TypeName(type, wr, tok)}(");
      EmitTypeDescriptorsActuals(TypeArgumentInstantiation.ListFromClass(cl, type.TypeArgs), tok, wr, ref sep);
      wr.Write(ConstructorArguments(initCall, wStmts, ctor, sep));
      wr.Write(")");
    }

    protected override void EmitNewArray(Type elementType, IOrigin tok, List<string> dimensions,
      bool mustInitialize, [CanBeNull] string exampleElement, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      var initValue = mustInitialize ? DefaultValue(elementType, wr, tok, true) : "None";
      wr.Write($"{DafnyArrayClass}({initValue}, {dimensions.Comma(s => s)})");
    }

    protected static string TranslateEscapes(string s) {
      s = Util.ReplaceNullEscapesWithCharacterEscapes(s);

      s = Util.ExpandUnicodeEscapes(s, false);

      return s;
    }

    protected override void EmitLiteralExpr(ConcreteSyntaxTree wr, LiteralExpr e) {
      switch (e) {
        case CharLiteralExpr:
          var escaped = TranslateEscapes((string)e.Value);
          if (UnicodeCharEnabled) {
            wr.Write($"{DafnyRuntimeModule}.CodePoint('{escaped}')");
          } else {
            wr.Write($"'{escaped}'");
          }
          break;
        case StringLiteralExpr str:
          TrStringLiteral(str, StringLiteralWrapper(wr));
          break;
        case StaticReceiverExpr:
          wr.Write(TypeName(e.Type, wr, e.Origin));
          break;
        default:
          switch (e.Value) {
            case null:
              wr.Write("None");
              break;
            case bool value:
              wr.Write($"{value}");
              break;
            case BigInteger integer:
              wr.Write($"{integer}");
              break;
            case BigDec n:
              wr.Write($"{DafnyRuntimeModule}.BigRational('{n.Mantissa}e{n.Exponent}')");
              break;
            default:
              // TODO: This may not be exhaustive
              throw new Cce.UnreachableException();
          }
          break;
      }
    }

    private ConcreteSyntaxTree StringLiteralWrapper(ConcreteSyntaxTree wr) {
      ConcreteSyntaxTree wrStringGoesHere;
      if (UnicodeCharEnabled) {
        wr.Write($"{DafnySeqMakerFunction}(map({DafnyRuntimeModule}.CodePoint, ");
        wrStringGoesHere = wr.Fork();
        wr.Write("))");
      } else {
        wr.Write($"{DafnySeqMakerFunction}(");
        wrStringGoesHere = wr.Fork();
        wr.Write(")");
      }
      return wrStringGoesHere;
    }

    protected override void EmitStringLiteral(string str, bool isVerbatim, ConcreteSyntaxTree wr) {
      if (!isVerbatim) {
        wr.Write($"\"{TranslateEscapes(str)}\"");
      } else {
        var n = str.Length;
        wr.Write("\"");
        for (var i = 0; i < n; i++) {
          if (str[i] == '\"' && i + 1 < n && str[i + 1] == '\"') {
            wr.Write("\\\"");
            i++;
          } else if (str[i] == '\\') {
            wr.Write("\\\\");
          } else if (str[i] == '\n') {
            wr.Write("\\n");
          } else if (str[i] == '\r') {
            wr.Write("\\r");
          } else {
            wr.Write(str[i]);
          }
        }
        wr.Write("\"");
      }
    }

    protected override ConcreteSyntaxTree EmitBitvectorTruncation(BitvectorType bvType, [CanBeNull] NativeType nativeType,
      bool surroundByUnchecked, ConcreteSyntaxTree wr) {
      var vec = wr.ForkInParens();
      wr.Write($" & ((1 << {bvType.Width}) - 1)");
      return vec;
    }

    protected override void EmitRotate(Expression e0, Expression e1, bool isRotateLeft, ConcreteSyntaxTree wr,
        bool inLetExprBody, ConcreteSyntaxTree wStmts, FCE_Arg_Translator tr) {
      // (( e0 op1 e1) | (e0 op2 (width - e1)))
      wr = wr.ForkInParens();
      EmitShift(e0, e1, isRotateLeft ? "<<" : ">>", isRotateLeft, true, wr.ForkInParens(), inLetExprBody, wStmts, tr);
      wr.Write(" | ");
      EmitShift(e0, e1, isRotateLeft ? ">>" : "<<", !isRotateLeft, false, wr.ForkInParens(), inLetExprBody, wStmts, tr);
    }

    void EmitShift(Expression e0, Expression e1, string op, bool truncate, bool firstOp, ConcreteSyntaxTree wr,
        bool inLetExprBody, ConcreteSyntaxTree wStmts, FCE_Arg_Translator tr) {
      var bv = e0.Type.NormalizeToAncestorType().AsBitVectorType;
      if (truncate) {
        wr = EmitBitvectorTruncation(bv, null, true, wr);
      }
      tr(e0, wr.ForkInParens(), inLetExprBody, wStmts);
      wr.Write($" {op} ");
      if (!firstOp) {
        wr = wr.ForkInParens().Write($"{bv.Width} - ");
      }

      tr(e1, wr.ForkInParens(), inLetExprBody, wStmts);
    }

    protected override void EmitEmptyTupleList(string tupleTypeArgs, ConcreteSyntaxTree wr) {
      wr.Write("[]");
    }

    protected override ConcreteSyntaxTree EmitAddTupleToList(string ingredients, string tupleTypeArgs, ConcreteSyntaxTree wr) {
      var wrTuple = new ConcreteSyntaxTree();
      wr.FormatLine($"{ingredients}.append(({wrTuple}))");
      return wrTuple;
    }

    protected override void EmitTupleSelect(string prefix, int i, ConcreteSyntaxTree wr) {
      wr.Write("{0}[{1}]", prefix, i);
    }

    protected override string IdProtect(string name) {
      return PublicIdProtect(name);
    }

    public override string PublicIdProtect(string name) {
      Contract.Requires(name != null);
      return name switch {
        _ => MangleName(name)
      };
    }

    protected override string FullTypeName(UserDefinedType udt, MemberDecl member = null) {
      if (udt is ArrowType) {
        //TODO: Add deeper types
        return Helper("Callable");
      }

      var cl = udt.ResolvedClass;
      return cl switch {
        TypeParameter => $"{Helper("TypeVar")}(\'{IdProtect(cl.GetCompileName(Options))}\')",
        ArrayClassDecl => DafnyArrayClass,
        TupleTypeDecl => "tuple",
        _ => FullName(cl)
      };
    }

    protected override void EmitThis(ConcreteSyntaxTree wr, bool _ = false) {
      var isTailRecursive = enclosingMethod is { IsTailRecursive: true } || enclosingFunction is { IsTailRecursive: true };
      wr.Write(isTailRecursive ? "_this" : "self");
    }

    protected override void EmitNull(Type _, ConcreteSyntaxTree wr) {
      wr.Write("None");
    }

    protected override void EmitDatatypeValue(DatatypeValue dtv, string typeDescriptorArguments, string arguments, ConcreteSyntaxTree wr) {
      EmitDatatypeValue(dtv.Ctor.EnclosingDatatype, dtv.Ctor, dtv.IsCoCall, typeDescriptorArguments, arguments, wr);
    }

    void EmitDatatypeValue(DatatypeDecl dt, DatatypeCtor ctor, bool isCoCall, string typeDescriptorArguments, string arguments,
      ConcreteSyntaxTree wr, bool qualifiedName = true) {
      if (isCoCall) {
        wr.Write($"{FullName(dt, "__Lazy")}(lambda: ");
        var end = wr.Fork();
        wr.Write(")");
        wr = end;
      }
      if (dt is not TupleTypeDecl) {
        wr.Write($"{DtCtorDeclarationName(ctor, dt.EnclosingModuleDefinition != enclosingModule)}");
      } else if (ctor.Destructors.Count(d => !d.IsGhost) == 1) {
        // 1-tuples need this this for disambiguation
        arguments += ",";
      }
      var sep = typeDescriptorArguments.Length != 0 && arguments.Length != 0 ? ", " : "";
      wr.Write($"({typeDescriptorArguments}{sep}{arguments})");
    }

    protected override void GetSpecialFieldInfo(SpecialField.ID id, object idParam, Type receiverType,
        out string compiledName, out string preString, out string postString) {
      compiledName = "";
      preString = "";
      postString = "";
      switch (id) {
        case SpecialField.ID.UseIdParam:
          compiledName = IdProtect((string)idParam);
          break;
        case SpecialField.ID.Keys:
          compiledName = "keys";
          break;
        case SpecialField.ID.Values:
          compiledName = "values";
          break;
        case SpecialField.ID.Items:
          compiledName = "items";
          break;
        case SpecialField.ID.Floor:
          preString = $"{Helper("floor")}(";
          postString = ")";
          break;
        case SpecialField.ID.IsLimit:
          preString = $"{DafnyRuntimeModule}.BigOrdinal.is_limit(";
          postString = ")";
          break;
        case SpecialField.ID.IsSucc:
          preString = $"{DafnyRuntimeModule}.BigOrdinal.is_succ(";
          postString = ")";
          break;
        case SpecialField.ID.Offset:
          preString = $"{DafnyRuntimeModule}.BigOrdinal.offset(";
          postString = ")";
          break;
        case SpecialField.ID.IsNat:
          preString = $"{DafnyRuntimeModule}.BigOrdinal.is_nat(";
          postString = ")";
          break;
        case SpecialField.ID.ArrayLength:
        case SpecialField.ID.ArrayLengthInt:
          var dim = idParam is int d and > 0 ? d : 0;
          compiledName = $"length({dim})";
          break;
        default:
          Contract.Assert(false); // unexpected ID
          break;
      }
    }

    protected override ILvalue EmitMemberSelect(Action<ConcreteSyntaxTree> obj, Type objType, MemberDecl member,
      List<TypeArgumentInstantiation> typeArgs, Dictionary<TypeParameter, Type> typeMap, Type expectedType,
      string additionalCustomParameter = null, bool internalAccess = false) {
      switch (DatatypeWrapperEraser.GetMemberStatus(Options, member)) {
        case DatatypeWrapperEraser.MemberCompileStatus.Identity:
          return SimpleLvalue(obj);
        case DatatypeWrapperEraser.MemberCompileStatus.AlwaysTrue:
          return StringLvalue(True);
        default:
          break;
      }
      switch (member) {
        case DatatypeDestructor dd: {
            var dest = dd.EnclosingClass switch {
              TupleTypeDecl => $"[{dd.CorrespondingFormals[0].NameForCompilation}]",
              // Use the name of the formal, like the declaration does. The name of the member has a prefix if it is also the name
              // of the datatype.
              _ => $".{IdProtect(dd.CorrespondingFormals[0].CompileName)}"
            };
            return SuffixLvalue(obj, dest);
          }
        case ConstantField cf:
          // An extern constant is not declared here. Its name in the target is the one that it has in Dafny.
          var nameOfConstant = cf.IsExtern(Options) ? NonglobalVariable.SanitizeName(cf.Name) : cf.GetCompileName(Options);
          // The backing field is declared without protecting the name
          var compiledNameConstantField = internalAccess ? InternalFieldPrefix + nameOfConstant : IdProtect(nameOfConstant);
          return SpecialOrConstantField(obj, objType, member, typeArgs, cf, compiledNameConstantField);
        case SpecialField sf: {
            GetSpecialFieldInfo(sf.SpecialId, IdParamInTarget(sf), objType, out var compiledName, out _, out _);
            if (sf.EnclosingClass is DatatypeDecl && sf.SpecialId == SpecialField.ID.UseIdParam) {
              // Datatype discriminators are boolean properties. Their value does
              // not depend on default descriptors for the datatype's parameters.
              return SuffixLvalue(obj, $".{compiledName}");
            }
            return SpecialOrConstantField(obj, objType, member, typeArgs, sf, compiledName);
          }
        case Field: {
            return SimpleLvalue(w => {
              if (member.IsStatic) { w.Write(TypeName_Companion(objType, w, member.Origin, member)); } else { obj(w); }
              w.Write($".{IdName(member)}");
            });
          }
        case Function fn: {
            if (additionalCustomParameter == null && typeArgs.Count == 0) {
              return SuffixLvalue(obj, $".{IdName(fn)}");
            }
            return SimpleLvalue(w => {
              var args = fn.Ins
                .Where(f => !f.IsGhost)
                .Select(_ => ProtectedFreshId("_eta"))
                .Comma();
              w.Write($"lambda {args}: ");
              obj(w);
              w.Write($".{(additionalCustomParameter != null ? CompanionMemberIdName(fn) : IdName(fn))}(");
              var sep = "";
              EmitTypeDescriptorsActuals(ForTypeDescriptors(typeArgs, member.EnclosingClass, member, false), fn.Origin, w, ref sep);
              if (additionalCustomParameter != null) {
                w.Write(sep + additionalCustomParameter);
                sep = ", ";
              }
              if (args.Length > 0) {
                w.Write(sep);
              }
              w.Write(args + ")");
            });
          }
        default:
          return SimpleLvalue(w => {
            w.Write($"{TypeName_Companion(objType, w, member.Origin, member)}.{IdName(member)}({additionalCustomParameter ?? ""})");
          });
      }
    }

    private ILvalue SpecialOrConstantField(Action<ConcreteSyntaxTree> obj, Type objType, MemberDecl member,
      List<TypeArgumentInstantiation> typeArgs,
      Field field, string compiledName) {
      return SimpleLvalue(w => {
        var customReceiver = NeedsCustomReceiverNotTrait(field);
        if (field.IsStatic || customReceiver) {
          w.Write(TypeName_Companion(objType, w, member.Origin, member));
        } else {
          obj(w);
        }
        if (compiledName.Length > 0) {
          w.Write($".{compiledName}");
        }
        var sep = "(";
        EmitTypeDescriptorsActuals(ForTypeDescriptors(typeArgs, member.EnclosingClass, member, false), member.Origin, w, ref sep);
        if (customReceiver) {
          w.Write(sep);
          obj(w);
          sep = ", ";
        }
        if (sep != "(") {
          w.Write(")");
        }
      });
    }

    protected override ConcreteSyntaxTree EmitArraySelect(List<Action<ConcreteSyntaxTree>> indices, Type elmtType, ConcreteSyntaxTree wr) {
      Contract.Assert(indices is { Count: >= 1 });
      var w = wr.Fork();
      wr.Write("[");
      for (var i = 0; i < indices.Count; i++) {
        if (i > 0) {
          wr.Write(", ");
        }
        indices[i](wr);
      }
      wr.Write("]");
      return w;
    }

    protected override ConcreteSyntaxTree EmitArraySelect(List<Expression> indices, Type elmtType, bool inLetExprBody,
        ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      Contract.Assert(indices != null);  // follows from precondition
      var strings = indices.Select<Expression, Action<ConcreteSyntaxTree>>(index => wr => EmitExpr(index, inLetExprBody, wr, wStmts));
      return EmitArraySelect(strings.ToList(), elmtType, wr);
    }

    protected override void EmitExprAsNativeInt(Expression expr, bool inLetExprBody, ConcreteSyntaxTree wr,
      ConcreteSyntaxTree wStmts) {
      // This is also used for bit shift operators, or more generally any binary operation where CompileBinOp()
      // sets the convertE1_to_int out parameter to true. This compiler always sets that to false, however,
      // so this method is only called for non-sequentializable forall statements.
      TrParenExpr("int", expr, wr, inLetExprBody, wStmts);
    }

    protected override void EmitIndexCollectionSelect(Expression source, Expression index, bool inLetExprBody,
      ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      TrParenExpr(source, wr, inLetExprBody, wStmts);
      wr.Write("[");
      wr.Append(Expr(index, inLetExprBody, wStmts));
      wr.Write("]");
    }

    protected override void EmitIndexCollectionUpdate(Expression source, Expression index, Expression value,
      CollectionType resultCollectionType, bool inLetExprBody, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      TrParenExpr(source, wr, inLetExprBody, wStmts);
      wr.Write(".set(");
      wr.Append(Expr(index, inLetExprBody, wStmts));
      wr.Write(", ");
      wr.Append(CoercedExpr(value, resultCollectionType.ValueArg, inLetExprBody, wStmts));
      wr.Write(")");
    }

    protected override void EmitSeqSelectRange(Expression source, Expression lo, Expression hi, bool fromArray,
      bool inLetExprBody, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      wr.Write($"{DafnySeqMakerFunction}(");
      TrParenExpr(source, wr, inLetExprBody, wStmts);
      wr.Write("[");
      if (lo != null) { wr.Append(Expr(lo, inLetExprBody, wStmts)); }
      wr.Write(":");
      if (hi != null) { wr.Append(Expr(hi, inLetExprBody, wStmts)); }

      wr.Write(":])");
    }

    protected override void EmitSeqConstructionExpr(SeqConstructionExpr expr, bool inLetExprBody, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      ConcreteSyntaxTree valueExpression;
      var range = $"range({Expr(expr.N, inLetExprBody, wStmts)})";
      wr.Write(DafnySeqMakerFunction);
      if (expr.Initializer is LambdaExpr lam) {
        var wBodyStmts = new ConcreteSyntaxTree();
        valueExpression = Expr(lam.Body, inLetExprBody, wBodyStmts);
        var binder = IdProtect(lam.BoundVars[0].GetOrCreateCompileName(currentIdGenerator));
        if (!wBodyStmts.Nodes.Any()) {
          wr.Write($"([{valueExpression} for {binder} in {range}])");
        } else {
          // The translation of the body needs statements, which can use the bound variable. So they have to be in its scope.
          var functionName = ProtectedFreshId("_seqInit");
          var wBody = wStmts.NewBlockPy($"def {functionName}({binder}):", close: BlockStyle.Newline);
          wBody.Append(wBodyStmts);
          EmitReturnExpr(wBody).Append(valueExpression);
          wr.Write($"(tuple(map({functionName}, {range})))");
        }
      } else {
        valueExpression = Expr(expr.Initializer, inLetExprBody, wStmts);
        wr.Write($"(tuple(map({valueExpression}, {range})))");
      }
    }

    protected override void EmitMultiSetFormingExpr(MultiSetFormingExpr expr, bool inLetExprBody, ConcreteSyntaxTree wr,
      ConcreteSyntaxTree wStmts) {
      TrParenExpr(DafnyMultiSetClass, expr.E, wr, inLetExprBody, wStmts);
    }

    protected override void EmitApplyExpr(Type functionType, IOrigin tok, Expression function,
        List<Expression> arguments, bool inLetExprBody, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      wr.Append(Expr(function, inLetExprBody, wStmts));
      TrExprList(arguments, wr, inLetExprBody, wStmts);
    }

    protected override ConcreteSyntaxTree EmitBetaRedex(List<string> boundVars, List<Expression> arguments,
      List<Type> boundTypes, Type resultType, IOrigin resultTok, bool inLetExprBody, ConcreteSyntaxTree wr,
      ref ConcreteSyntaxTree wStmts) {
      var functionName = ProtectedFreshId("_lambda");
      wr.Write($"{functionName}");
      TrExprList(arguments, wr, inLetExprBody, wStmts);
      var wrBody = wStmts.NewBlockPy($"def {functionName}({boundVars.Comma()}):", close: BlockStyle.Newline);
      wStmts = wrBody.Fork();
      return EmitReturnExpr(wrBody);
    }

    protected override void EmitDestructor(Action<ConcreteSyntaxTree> source, Formal dtor, int formalNonGhostIndex,
      DatatypeCtor ctor,
      Func<List<Type>> getTypeArgs, Type bvType, ConcreteSyntaxTree wr) {
      source(wr);
      if (DatatypeWrapperEraser.IsErasableDatatypeWrapper(Options, ctor.EnclosingDatatype, out var coreDtor)) {
        Contract.Assert(coreDtor.CorrespondingFormals.Count == 1);
        Contract.Assert(dtor == coreDtor.CorrespondingFormals[0]); // any other destructor is a ghost
      } else {
        wr.Write(ctor.EnclosingDatatype is TupleTypeDecl ? $"[{dtor.NameForCompilation}]" : $".{IdProtect(dtor.GetOrCreateCompileName(currentIdGenerator))}");
      }
    }

    protected override ConcreteSyntaxTree CreateLambda(List<Type> inTypes, IOrigin tok, List<string> inNames,
        Type resultType, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts, bool untyped = false) {
      var functionName = ProtectedFreshId("_lambda");
      wr.Write(functionName);
      return wStmts.NewBlockPy($"def {functionName}({inNames.Comma()}):", close: BlockStyle.Newline);
    }

    protected override void CreateIIFE(string bvName, Type bvType, IOrigin bvTok, Type bodyType, IOrigin bodyTok,
      ConcreteSyntaxTree wr, ref ConcreteSyntaxTree wStmts, out ConcreteSyntaxTree wrRhs, out ConcreteSyntaxTree wrBody) {
      wrRhs = new ConcreteSyntaxTree();
      var functionName = ProtectedFreshId("_iife");
      wr.Format($"{functionName}({wrRhs})");
      wrBody = wStmts.NewBlockPy($"def {functionName}({bvName}):");
      wStmts = wrBody.Fork();
      wrBody = EmitReturnExpr(wrBody);
    }

    protected override ConcreteSyntaxTree CreateIIFE0(Type resultType, IOrigin resultTok, ConcreteSyntaxTree wr,
        ConcreteSyntaxTree wStmts) {
      var functionName = ProtectedFreshId("_iife");
      wr.WriteLine($"{functionName}()");
      return wStmts.NewBlockPy($"def {functionName}():");
    }

    protected override ConcreteSyntaxTree CreateIIFE1(int source, Type resultType, IOrigin resultTok, string bvName,
        ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      var functionName = ProtectedFreshId("_iife");
      wr.WriteLine($"{functionName}({source})");
      return wStmts.NewBlockPy($"def {functionName}({bvName}):");
    }

    protected override ConcreteSyntaxTree FromFatPointer(Type type, ConcreteSyntaxTree wr) {
      if (type.HasFatPointer) {
        var w = wr.ForkInParens();
        wr.Write("._value");
        return w;
      } else {
        return wr;
      }
    }

    protected override ConcreteSyntaxTree ToFatPointer(Type type, ConcreteSyntaxTree wr) {
      if (type.HasFatPointer) {
        wr.Write(FullName(type.AsNewtype));
        return EmitBoxedNewtypeArguments(type, wr);
      } else {
        return wr;
      }
    }

    protected override bool ConvertsTraitValues => true;

    protected override string NoTypeDescriptor => "None";

    protected override string UntypedLambda(string parameter, string body) {
      return $"(lambda {parameter}: {body})";
    }

    protected override string UntypedCases(string parameter, List<(string Test, string Result)> cases) {
      return UntypedLambda(parameter, string.Concat(cases.Select(c => c.Test == "" ? c.Result : $"{c.Result} if {c.Test} else ")));
    }

    protected override string FunctionValue(ArrowType type, List<string> parameters, string body, ConcreteSyntaxTree wr, IOrigin tok) {
      return $"(lambda {parameters.Comma()}: {body})";
    }

    protected override string ConvertUntypedSequence(SeqType to, string value, string converter, ConcreteSyntaxTree wr, IOrigin tok) {
      return $"{DafnySeqMakerFunction}(map({converter}, ({value}).Elements))";
    }

    protected override void EmitUnaryExpr(ResolvedUnaryOp op, Expression expr, bool inLetExprBody, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      switch (op) {
        case ResolvedUnaryOp.Cardinality:
          var multiset = expr.Type.NormalizeToAncestorType().AsMultiSetType != null;
          if (!multiset) { wr.Write("len"); }
          TrParenExpr(expr, wr, inLetExprBody, wStmts);
          if (multiset) { wr.Write(".cardinality"); }
          break;
        case ResolvedUnaryOp.BitwiseNot:
          TrParenExpr("~", expr, wr, inLetExprBody, wStmts);
          break;
        case ResolvedUnaryOp.BoolNot:
          TrParenExpr("not", expr, wr, inLetExprBody, wStmts);
          break;
        default:
          Contract.Assert(false); throw new Cce.UnreachableException();  // unexpected unary expression
      }
    }

    protected override void CompileBinOp(BinaryExpr.ResolvedOpcode op,
      Type e0Type, Type e1Type, IOrigin tok, Type resultType,
      out string opString,
      out string preOpString,
      out string postOpString,
      out string callString,
      out string staticCallString,
      out bool reverseArguments,
      out bool truncateResult,
      out bool convertE1_to_int,
      out bool coerceE1,
      ConcreteSyntaxTree errorWr) {

      opString = null;
      preOpString = "";
      postOpString = "";
      callString = null;
      staticCallString = null;
      reverseArguments = false;
      truncateResult = false;
      convertE1_to_int = false;
      coerceE1 = false;

      switch (op) {
        case BinaryExpr.ResolvedOpcode.And:
          opString = "and";
          break;

        case BinaryExpr.ResolvedOpcode.Or:
          opString = "or";
          break;

        case BinaryExpr.ResolvedOpcode.Imp:
          preOpString = "not ";
          opString = "or";
          break;

        case BinaryExpr.ResolvedOpcode.LeftShift:
          opString = "<<";
          truncateResult = true;
          break;

        case BinaryExpr.ResolvedOpcode.RightShift:
          opString = ">>";
          break;

        case BinaryExpr.ResolvedOpcode.Concat:
          opString = "+";
          break;

        case BinaryExpr.ResolvedOpcode.Add:
          if (resultType.IsCharType && !UnicodeCharEnabled) {
            staticCallString = $"{DafnyRuntimeModule}.plus_char";
          } else {
            opString = "+";
            truncateResult = true;
          }
          break;

        case BinaryExpr.ResolvedOpcode.Sub:
        case BinaryExpr.ResolvedOpcode.SetDifference:
        case BinaryExpr.ResolvedOpcode.MultiSetDifference:
        case BinaryExpr.ResolvedOpcode.MapSubtraction:
          if (resultType.IsCharType && !UnicodeCharEnabled) {
            staticCallString = $"{DafnyRuntimeModule}.minus_char";
          } else {
            opString = "-";
            truncateResult = true;
          }
          break;

        case BinaryExpr.ResolvedOpcode.Mul:
          opString = "*";
          truncateResult = true;
          break;

        case BinaryExpr.ResolvedOpcode.Div:
          if (resultType.IsNumericBased(Type.NumericPersuasion.Int) || resultType.NormalizeToAncestorType().IsBitVectorType) {
            staticCallString = $"{DafnyRuntimeModule}.euclidian_division";
          } else {
            opString = "/";
          }
          break;

        case BinaryExpr.ResolvedOpcode.Mod:
          staticCallString = $"{DafnyRuntimeModule}.euclidian_modulus"; break;

        case BinaryExpr.ResolvedOpcode.ProperPrefix:
          opString = "<"; break;

        case BinaryExpr.ResolvedOpcode.Prefix:
          opString = "<="; break;

        case BinaryExpr.ResolvedOpcode.SeqEq:
        case BinaryExpr.ResolvedOpcode.SetEq:
        case BinaryExpr.ResolvedOpcode.MapEq:
        case BinaryExpr.ResolvedOpcode.EqCommon:
        case BinaryExpr.ResolvedOpcode.MultiSetEq:
          opString = "=="; break;

        case BinaryExpr.ResolvedOpcode.NeqCommon:
        case BinaryExpr.ResolvedOpcode.SeqNeq:
        case BinaryExpr.ResolvedOpcode.SetNeq:
        case BinaryExpr.ResolvedOpcode.MapNeq:
        case BinaryExpr.ResolvedOpcode.MultiSetNeq:
          opString = "!="; break;

        case BinaryExpr.ResolvedOpcode.Union:
        case BinaryExpr.ResolvedOpcode.MultiSetUnion:
        case BinaryExpr.ResolvedOpcode.MapMerge:
          opString = "|"; break;

        case BinaryExpr.ResolvedOpcode.InSet:
        case BinaryExpr.ResolvedOpcode.InMultiSet:
        case BinaryExpr.ResolvedOpcode.InSeq:
        case BinaryExpr.ResolvedOpcode.InMap:
          opString = "in"; break;

        case BinaryExpr.ResolvedOpcode.NotInSet:
        case BinaryExpr.ResolvedOpcode.NotInMultiSet:
        case BinaryExpr.ResolvedOpcode.NotInSeq:
        case BinaryExpr.ResolvedOpcode.NotInMap:
          opString = "not in"; break;

        case BinaryExpr.ResolvedOpcode.Intersection:
        case BinaryExpr.ResolvedOpcode.MultiSetIntersection:
          callString = "intersection"; break;

        case BinaryExpr.ResolvedOpcode.Disjoint:
        case BinaryExpr.ResolvedOpcode.MultiSetDisjoint:
          callString = "isdisjoint"; break;

        case BinaryExpr.ResolvedOpcode.Subset:
        case BinaryExpr.ResolvedOpcode.MultiSubset:
          callString = "issubset"; break;

        case BinaryExpr.ResolvedOpcode.ProperSubset:
        case BinaryExpr.ResolvedOpcode.ProperMultiSubset:
          callString = "ispropersubset"; break;


        default:
          base.CompileBinOp(op, e0Type, e1Type, tok, resultType,
            out opString, out preOpString, out postOpString, out callString, out staticCallString, out reverseArguments,
            out truncateResult, out convertE1_to_int, out coerceE1,
            errorWr);
          break;
      }
    }

    protected override void TrStmtList(IReadOnlyList<Statement> stmts, ConcreteSyntaxTree writer) {
      Contract.Requires(Cce.NonNullElements(stmts));
      Contract.Requires(writer != null);
      var listWriter = new ConcreteSyntaxTree();
      base.TrStmtList(stmts, listWriter);
      if (listWriter.Descendants.OfType<LineSegment>().Any()) {
        writer.Append(listWriter);
      } else {
        writer.WriteLine("pass");
      }
    }

    protected override void EmitITE(Expression guard, Expression thn, Expression els, Type resultType, bool inLetExprBody, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      Contract.Requires(guard != null);
      Contract.Requires(thn != null);
      Contract.Requires(els != null);
      Contract.Requires(wr != null);

      ConcreteSyntaxTree Tree(Expression e) => Expr(e, inLetExprBody, wStmts);

      wr.Format($"({Tree(thn)} if {Tree(guard)} else {Tree(els)})");
    }

    protected override void EmitIsZero(string varName, ConcreteSyntaxTree wr) {
      wr.Write($"{varName} == 0");
    }

    protected override void EmitConversionExpr(Expression fromExpr, Type fromType, Type toType, bool inLetExprBody, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      var (pre, post) = ("", "");
      if (fromType.IsNumericBased(Type.NumericPersuasion.Int) || fromType.NormalizeToAncestorType().IsBitVectorType || fromType.IsBigOrdinalType) {
        if (toType.IsNumericBased(Type.NumericPersuasion.Real)) {
          (pre, post) = ($"{DafnyRuntimeModule}.BigRational(", ", 1)");
        } else if (toType.IsCharType) {
          if (UnicodeCharEnabled) {
            (pre, post) = ($"{DafnyRuntimeModule}.CodePoint(chr(", "))");
          } else {
            (pre, post) = ("chr(", ")");
          }
        }
      } else if (fromType.IsCharType) {
        if (toType.IsCharType) {
          // nothing to do
        } else if (toType.IsNumericBased(Type.NumericPersuasion.Int) || toType.NormalizeToAncestorType().IsBitVectorType || toType.IsBigOrdinalType) {
          (pre, post) = ("ord(", ")");
        } else if (toType.IsNumericBased(Type.NumericPersuasion.Real)) {
          (pre, post) = ($"{DafnyRuntimeModule}.BigRational(ord(", "), 1)");
        }
      } else if (fromType.IsNumericBased(Type.NumericPersuasion.Real)) {
        if (toType.IsNumericBased(Type.NumericPersuasion.Int) || toType.NormalizeToAncestorType().IsBitVectorType || toType.IsBigOrdinalType) {
          (pre, post) = ("int(", ")");
        } else if (toType.IsCharType) {
          if (UnicodeCharEnabled) {
            (pre, post) = ($"{DafnyRuntimeModule}.CodePoint(chr({Helper("floor")}(", ")))");
          } else {
            (pre, post) = ($"chr({Helper("floor")}(", "))");
          }
        }
      }
      wr.Write(pre);
      wr.Append(Expr(fromExpr, inLetExprBody, wStmts));
      wr.Write(post);
    }

    protected override void EmitTypeTest(string localName, Type fromType, Type toType, IOrigin tok, ConcreteSyntaxTree wr) {
      if (fromType.IsRefType && !fromType.IsNonNullRefType) {
        Contract.Assert(toType.IsRefType);
        wr = wr.Write($"{localName} is {(toType.IsNonNullRefType ? "not None and" : "None or")} ").ForkInParens();
      }

      if (fromType.IsTraitType && toType.AsNewtype != null) {
        wr.Write($"isinstance({localName}, {FullName(toType.AsNewtype)})");
      } else {
        wr.Write($"isinstance({localName}, {TypeName(toType, wr, tok)})");
      }
    }

    protected override void EmitIsIntegerTest(Expression source, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      EmitExpr(source, false, wr.ForkInParens(), wStmts);
      wr.Write(".is_integer() and ");
    }

    protected override void EmitIsUnicodeScalarValueTest(Expression source, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      wr.Write("_dafny.CodePoint.is_code_point");
      EmitExpr(source, false, wr.ForkInParens(), wStmts);
      wr.Write(" and ");
    }

    protected override void EmitIsInIntegerRange(Expression source, BigInteger lo, BigInteger hi, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      EmitLiteralExpr(wr, new LiteralExpr(source.Origin, lo) { Type = Type.Int });
      wr.Write(" <= ");
      EmitExpr(source, false, wr.ForkInParens(), wStmts);
      wr.Write(" and ");

      EmitExpr(source, false, wr.ForkInParens(), wStmts);
      wr.Write(" < ");
      EmitLiteralExpr(wr, new LiteralExpr(source.Origin, hi) { Type = Type.Int });
      wr.Write(" and ");
    }

    protected override void EmitCollectionDisplay(CollectionType ct, IOrigin tok, List<Expression> elements,
      bool inLetExprBody, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      var (open, close) = ct switch {
        SeqType or MultiSetType => ("[", "]"),
        _ => ("{", "}")
      };
      wr.Write(ct is SeqType ? DafnySeqMakerFunction : TypeHelperName(ct));
      wr.Write("(");
      wr.Write(open);
      TrExprList(elements, wr, inLetExprBody, wStmts, typeAt: _ => ct.Arg, parens: false);
      wr.Write(close);
      wr.Write(")");
    }

    private static string TypeHelperName(Type ct) {
      return ct switch {
        SetType => DafnySetClass,
        SeqType => DafnySeqClass,
        MapType => DafnyMapClass,
        MultiSetType => DafnyMultiSetClass,
        _ => throw new NotImplementedException()
      };
    }

    protected override void EmitMapDisplay(MapType mt, IOrigin tok, List<MapDisplayEntry> elements, bool inLetExprBody,
      ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      wr.Write($"{DafnyMapClass}({{");
      var sep = "";
      foreach (var p in elements) {
        wr.Write(sep);
        wr.Append(Expr(p.A, inLetExprBody, wStmts));
        wr.Write(": ");
        wr.Append(Expr(p.B, inLetExprBody, wStmts));
        sep = ", ";
      }
      wr.Write("})");
    }

    protected override void EmitSetBuilder_New(ConcreteSyntaxTree wr, SetComprehension e, string collectionName) {
      wr.WriteLine($"{collectionName} = {DafnySetClass}()");
    }

    protected override void EmitMapBuilder_New(ConcreteSyntaxTree wr, MapComprehension e, string collectionName) {
      wr.WriteLine($"{collectionName} = {DafnyMapClass}()");
    }

    protected override void EmitSetBuilder_Add(CollectionType ct, string collName, Expression elmt, bool inLetExprBody,
        ConcreteSyntaxTree wr) {
      var wStmts = wr.Fork();
      wr.WriteLine($"{collName} = {collName}.union({DafnySetClass}([{Expr(elmt, inLetExprBody, wStmts)}]))");
    }

    protected override ConcreteSyntaxTree EmitMapBuilder_Add(MapType mt, IOrigin tok, string collName, Expression term,
        bool inLetExprBody, ConcreteSyntaxTree wr) {
      var termLeftWriter = new ConcreteSyntaxTree();
      var wStmts = wr.Fork();
      wr.FormatLine($"{collName}[{termLeftWriter}] = {Expr(term, inLetExprBody, wStmts)}");
      return termLeftWriter;
    }

    [CanBeNull]
    protected override Action<ConcreteSyntaxTree> GetSubtypeCondition(string tmpVarName, Type boundVarType, IOrigin tok, ConcreteSyntaxTree wPreconditions) {
      if (!boundVarType.IsRefType) {
        return null;
      }

      var typeTest = boundVarType.IsObject || boundVarType.IsObjectQ
        ? True
        : $"isinstance({tmpVarName}, {TypeName(boundVarType, wPreconditions, tok)})";
      return wr => wr.Write(boundVarType.IsNonNullRefType
        ? $"{tmpVarName} is not None and {typeTest}"
        : $"{tmpVarName} is None or {typeTest}");
    }

    protected override void GetCollectionBuilder_Build(CollectionType ct, IOrigin tok, string collName,
      ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmt) {
      wr.Write(TypeHelperName(ct) + $"({collName})");
    }

    protected override (Type, Action<ConcreteSyntaxTree>) EmitIntegerRange(Type type, Action<ConcreteSyntaxTree> wLo, Action<ConcreteSyntaxTree> wHi) {
      return (new IntType(), (wr) => {
        wr.Write($"{DafnyRuntimeModule}.IntegerRange(");
        wLo(wr);
        wr.Write(", ");
        wHi(wr);
        wr.Write(')');
      }
      );
    }

    protected override void EmitSingleValueGenerator(Expression e, bool inLetExprBody, string type,
      ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      wr.Write("[");
      wr.Append(Expr(e, inLetExprBody, wStmts));
      wr.Write("]");
    }

    protected override void EmitHaltRecoveryStmt(Statement body, string haltMessageVarName, Statement recoveryBody, ConcreteSyntaxTree wr) {
      var tryBlock = wr.NewBlockPy("try:");
      TrStmt(body, tryBlock);
      var exceptBlock = wr.NewBlockPy($"except {DafnyRuntimeModule}.HaltException as e:");
      exceptBlock.Write($"{IdProtect(haltMessageVarName)} = ");
      if (UnicodeCharEnabled) {
        exceptBlock.Write($"{DafnySeqMakerFunction}(map({DafnyRuntimeModule}.CodePoint, e.message))");
      } else {
        exceptBlock.Write("e.message");
      }
      exceptBlock.WriteLine();
      TrStmt(recoveryBody, exceptBlock);
    }
  }
}
