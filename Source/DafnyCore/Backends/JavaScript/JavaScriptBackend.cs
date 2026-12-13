using System;
using System.Collections.Generic;
using System.Collections.ObjectModel;
using System.Diagnostics;
using System.Diagnostics.Contracts;
using System.IO;
using System.Linq;
using System.Text;
using System.Threading.Tasks;

namespace Microsoft.Dafny.Compilers;

public class JavaScriptBackend : ExecutableBackend {
  // These keywords are not escaped by PublicIdProtect. The other entries are
  // bindings used by the loader or the generated translation unit itself.
  private static readonly HashSet<string> RequiredModuleReservedNames = new(StringComparer.Ordinal) {
    "break", "case", "class", "const", "else", "export", "extends", "false", "function",
    "if", "import", "in", "new", "null", "return", "this", "true", "var", "while",
    "yield", "static", "protected", "require", "module", "exports", "__filename", "__dirname",
    "BigNumber", "_dafny", "_System", "_module"
  };

  public override IReadOnlySet<string> SupportedExtensions => new HashSet<string> { ".js" };

  public override string TargetName => "JavaScript";
  public override bool IsStable => true;
  public override string TargetExtension => "js";

  public override bool SupportsInMemoryCompilation => true;
  public override bool TextualTargetIsExecutable => true;

  public override IReadOnlySet<string> SupportedNativeTypes =>
    new HashSet<string>(new List<string> { "number" });

  protected override SinglePassCodeGenerator CreateCodeGenerator() {
    return new JavaScriptCodeGenerator(Options, Reporter);
  }

  public override void Compile(Program dafnyProgram, string dafnyProgramName, ConcreteSyntaxTree output) {
    var jsGenerator = (JavaScriptCodeGenerator)codeGenerator;
    jsGenerator.RegisterImportedTraitAncestors(dafnyProgram);
    if (jsGenerator.ImportedTraitAncestors.FirstOrDefault(ancestor =>
          !ancestor.EnclosingModuleDefinition.CanCompile() ||
          (!ancestor.EnclosingModuleDefinition.ShouldCompile(dafnyProgram.Compilation) &&
           !JavaScriptCodeGenerator.IsRecursiveGroupContext(ancestor.EnclosingModuleDefinition))) is { } unavailableAncestor) {
      Reporter.Error(MessageSource.Compiler, unavailableAncestor.Origin,
        "JavaScript recursive groups require imported trait ancestors to be emitted with their group; an ancestor supplied only as a library must be linked by a producer containing that group");
      return;
    }
    foreach (var module in dafnyProgram.CompileModules.Where(module => module.CanCompile())) {
      var refinesGroup = false;
      for (var ancestor = module.Implements?.Target.Def; ancestor != null; ancestor = ancestor.Implements?.Target.Def) {
        refinesGroup |= ancestor.RecursiveGroup != null;
      }
      if (refinesGroup && module.TopLevelDecls.FirstOrDefault(declaration =>
            declaration is not ModuleDecl and not DefaultClassDecl && declaration.IsExtern(Options, out _, out _) &&
            declaration is not ClassDecl and not TraitDecl) is { } externType) {
        Reporter.Error(MessageSource.Compiler, externType.Origin,
          "JavaScript refinements of recursive module groups require extern classes or traits; other extern type kinds are not yet supported");
        return;
      }
    }
    var generatedModules = dafnyProgram.Modules().Where(module => module.CanCompile() &&
      JavaScriptCodeGenerator.IsRecursiveGroupContext(module)).ToList();
    var generatedModuleNames = generatedModules.Select(jsGenerator.ModuleName).ToHashSet(StringComparer.Ordinal);
    var declarationOwners = generatedModules.Count == 0 ? generatedModules :
      dafnyProgram.Modules().Where(module => module.CanCompile()).ToList();
    var generatedDeclarationNames = declarationOwners.SelectMany(module =>
      module.TopLevelDecls.Where(declaration => declaration is not ModuleDecl).Select(jsGenerator.DeclarationWriteRoot)).ToList();
    foreach (var module in dafnyProgram.Modules().Where(module => module.CanCompile() &&
               (JavaScriptCodeGenerator.IsRecursiveGroupContext(module) ||
                jsGenerator.ImportedTraitAncestors.Any(ancestor => ancestor.EnclosingModuleDefinition == module)))) {
      if (module.IsExtern(Options, out var moduleQualifier, out _) && moduleQualifier != null &&
          (!System.Text.RegularExpressions.Regex.IsMatch(module.GetCompileName(Options), @"\A[A-Za-z_$][A-Za-z0-9_$]*\z") ||
           RequiredModuleReservedNames.Contains(module.GetCompileName(Options)))) {
        Reporter.Error(MessageSource.Compiler, module.Origin,
          "JavaScript recursive groups require require-based extern module names to be unqualified ASCII identifiers that do not conflict with unescaped JavaScript keywords or runtime bindings");
        return;
      }
      // Acyclic ancestor owners use the ordinary module loader. Selected imported
      // traits retain the required exports object's identities, just as in a group.
      foreach (var type in module.TopLevelDecls.OfType<TopLevelDeclWithMembers>().Where(type =>
                 JavaScriptCodeGenerator.IsRecursiveGroupContext(module) ||
                 type is TraitDecl trait && jsGenerator.ImportedTraitAncestors.Contains(trait))) {
        if (type.IsExtern(Options, out var qualifier, out _) && qualifier == null && !module.IsExtern(Options, out _, out _)) {
          Reporter.Error(MessageSource.Compiler, type.Origin,
            "JavaScript recursive groups require an extern module or a two-argument type owner for extern types");
          return;
        }
        if (qualifier != null && type is ClassDecl && type.Members.Any(member =>
              !member.IsGhost && !codeGenerator.IsExternallyImported(member)) &&
            generatedModuleNames.Any(name => qualifier == name ||
              qualifier.StartsWith(name + ".", StringComparison.Ordinal))) {
          var nativeBase = type.GetFullCompileName(Options);
          // Required group exports are loaded before initialization. A namespace
          // below them survives only if no generated declaration overlaps its
          // native base path, including slots owned by siblings.
          if (!jsGenerator.IsPreloadedGroupNamespace(module, qualifier) ||
              generatedDeclarationNames.Any(name => nativeBase == name ||
                nativeBase.StartsWith(name + ".", StringComparison.Ordinal) ||
                name.StartsWith(nativeBase + ".", StringComparison.Ordinal))) {
            Reporter.Error(MessageSource.Compiler, type.Origin,
              "JavaScript recursive groups require qualified partial-class bases outside generated declaration slots; in-group namespaces must belong to preloaded foreign members of the same group");
            return;
          }
        }
        if (type.Members.OfType<Constructor>().FirstOrDefault(constructor =>
              !constructor.IsGhost && constructor.Body == null && constructor.IsExtern(Options, out _, out _)) is { } externalConstructor) {
          if (!type.IsExtern(Options, out _, out _)) {
            Reporter.Error(MessageSource.Compiler, externalConstructor.Origin,
              "JavaScript recursive groups require extern constructors in extern classes");
            return;
          }
          if (type.Members.OfType<Constructor>().Any(constructor => !constructor.IsGhost && constructor.Body != null) &&
              !type.Members.OfType<Constructor>().Any(constructor => !constructor.IsGhost && constructor.Body == null &&
                constructor.Ins.Count == 0 && constructor.IsExtern(Options, out _, out _))) {
            Reporter.Error(MessageSource.Compiler, externalConstructor.Origin,
              "JavaScript recursive groups' native constructors cannot be mixed with Dafny constructor bodies unless the class declares a bodiless nullary extern constructor");
            return;
          }
          var hasGeneratedMembers = type.Members.Any(member => !member.IsGhost && !codeGenerator.IsExternallyImported(member));
          if (hasGeneratedMembers) {
            foreach (var field in type.Members.Concat(type.InheritedMembers).OfType<Field>().Where(field =>
                       !field.IsGhost && !field.IsStatic && field is not ConstantField { Rhs: not null } &&
                       (!codeGenerator.IsExternallyImported(field) || type.InheritedMembers.Contains(field)))) {
              var fieldType = type.InheritedMembers.Contains(field)
                ? field.Type.Subst(type.ParentFormalTypeParametersToActuals) : field.Type;
              if (jsGenerator.PrototypeDefaultProblem(fieldType) is { } problem) {
                Reporter.Error(MessageSource.Compiler, field.Origin,
                  "JavaScript recursive groups' native constructors require shareable prototype defaults: " + problem);
                return;
              }
            }
          }
        }
        if (type.Members.FirstOrDefault(member => !member.IsGhost &&
              (member is Constructor { Body: null } or Field { IsStatic: true, EnclosingClass: TraitDecl }) &&
              !jsGenerator.TryGetGroupTraitFieldOwner(member, out _) &&
              member.IsExtern(Options, out var memberQualifier, out _) && memberQualifier != null) is { } qualifiedMember) {
          Reporter.Error(MessageSource.Compiler, qualifiedMember.Origin,
            qualifiedMember is Constructor
              ? "JavaScript recursive groups require extern constructor qualifiers on their type owner instead of the constructor"
              : "JavaScript recursive groups do not yet support qualified extern static fields on traits");
          return;
        }
        if (type.Members.FirstOrDefault(member => !member.IsGhost &&
              member is not Function { Body: not null } and not MethodOrConstructor { Body: not null } &&
              member.IsExtern(Options, out var memberQualifier, out _) && (memberQualifier == null || !member.IsStatic && member is not Function) &&
              !(type is DefaultClassDecl ? module.IsExtern(Options, out _, out _) : type.IsExtern(Options, out _, out _))) is { } unboundMember) {
          Reporter.Error(MessageSource.Compiler, unboundMember.Origin,
            "JavaScript recursive groups require receiver-based or unqualified extern members in an extern type or module");
          return;
        }
      }
    }
    base.Compile(dafnyProgram, dafnyProgramName, output);
  }

  public override async Task<(bool Success, object CompilationResult)> CompileTargetProgram(string dafnyProgramName,
    string targetProgramText,
    string callToMain /*?*/, string targetFilename /*?*/, ReadOnlyCollection<string> otherFileNames,
    bool runAfterCompile, IDafnyOutputWriter outputWriter) {
    if (runAfterCompile) {
      Contract.Assert(callToMain != null);  // this is part of the contract of CompileTargetProgram
                                            // Since the program is to be run soon, nothing further is done here. Any compilation errors (that is, any errors
                                            // in the emitted program--this should never happen if the compiler itself is correct) will be reported as 'node'
                                            // will run the program.
      return (true, null);
    } else {
      // compile now
      return (await SendToNewNodeProcess(dafnyProgramName, targetProgramText, null, targetFilename, otherFileNames, outputWriter), null);
    }
  }

  public override Task<bool> RunTargetProgram(string dafnyProgramName, string targetProgramText,
    string callToMain, /*?*/
    string targetFilename, ReadOnlyCollection<string> otherFileNames,
    object compilationResult, IDafnyOutputWriter outputWriter) {

    return SendToNewNodeProcess(dafnyProgramName, targetProgramText, callToMain, targetFilename, otherFileNames, outputWriter);
  }

  async Task<bool> SendToNewNodeProcess(string dafnyProgramName, string targetProgramText, string/*?*/ callToMain,
    string targetFilename, ReadOnlyCollection<string> otherFileNames,
    IDafnyOutputWriter outputWriter) {
    Contract.Requires(targetFilename != null || otherFileNames.Count == 0);

    var psi = new ProcessStartInfo("node", "") {
      RedirectStandardInput = true,
      RedirectStandardOutput = true,
      RedirectStandardError = true,
      StandardInputEncoding = Encoding.UTF8,
    };

    try {
      Process nodeProcess = Process.Start(psi);
      foreach (var filename in otherFileNames) {
        WriteFromFile(filename, nodeProcess.StandardInput);
      }
      await nodeProcess.StandardInput.WriteAsync(targetProgramText);
      if (callToMain != null && Options.RunAfterCompile) {
        await nodeProcess.StandardInput.WriteLineAsync("require('process').stdout.setEncoding(\"utf-8\");");
        await nodeProcess.StandardInput.WriteLineAsync("require('process').argv = [\"node\",\"stdin\", " + string.Join(",", Options.MainArgs.Select(((JavaScriptCodeGenerator)codeGenerator).ToStringLiteral)) + "];");
        await nodeProcess.StandardInput.WriteAsync(callToMain);
      }
      await nodeProcess.StandardInput.FlushAsync();
      nodeProcess.StandardInput.Close();
      // Drain both pipes before waiting for EOF: either one can fill while Node
      // still has pending output. StatusWriter publishes stdout once on disposal.
      await using var tempOutputWriter = Options.OutputWriter.StatusWriter();
      return await WaitForExit(nodeProcess, tempOutputWriter, Options.ErrorWriter) == 0;
    } catch (System.ComponentModel.Win32Exception e) {
      await outputWriter.Status($"Error: Unable to start node.js ({psi.FileName}): {e.Message}");
      return false;
    }
  }

  public JavaScriptBackend(DafnyOptions options) : base(options) {
  }
}
