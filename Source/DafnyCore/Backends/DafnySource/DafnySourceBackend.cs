using System.Collections.Generic;
using System.Collections.ObjectModel;
using System.IO;
using System.Threading.Tasks;
using Microsoft.Dafny.Plugins;

namespace Microsoft.Dafny.Compilers;

/// <summary>Proof-preserving source serialization, distinct from the compiled-DAST dfy target.</summary>
public class DafnySourceBackend(DafnyOptions options) : IExecutableBackend(options) {
  public override IReadOnlySet<string> SupportedExtensions => new HashSet<string>();
  public override string TargetName => "proof-preserving Dafny source";
  public override string TargetId => "dfy-source";
  public override string TargetExtension => "dfy";
  public override bool IsStable => false; // Hidden, experimental translate subcommand.
  public override bool IsInternal => true;
  public override bool TextualTargetIsExecutable => false;
  public override bool SupportsInMemoryCompilation => false;
  public override bool SupportsDatatypeWrapperErasure => false;
  public override string ModuleSeparator => ".";
  public override string PublicIdProtect(string name) => name;

  // Never overwrite an input source when --output is omitted.
  public override string TargetBaseDir(string dafnyProgramName) =>
    $"{Path.GetFileNameWithoutExtension(dafnyProgramName)}-DafnySource";

  public override void Compile(Program dafnyProgram, string dafnyProgramName, ConcreteSyntaxTree output) {
    if (Options.Get(OuterModule) != null || Options.Get(TranslationRecords)?.Count > 0 ||
        Options.Get(TranslationRecordOutput) != null) {
      dafnyProgram.Reporter.Error(MessageSource.Compiler, Token.Cli,
        "The dfy-source target preserves source identities and does not support --outer-module or translation records.");
      return;
    }
    // Resolution expands refinements and generated members. Serialize the same pre-resolution
    // snapshot used by libraries instead, retaining contracts, ghost code and source identities.
    using var writer = new StringWriter { NewLine = "\n" };
    var printer = new Printer(writer, Options, PrintModes.Serialization,
      new PrintFlags(CanonicalWildcards: true, ProofPreservingSource: true));
    printer.PrintProgram(dafnyProgram.AfterParsingClone, false);
    output.Write(writer.ToString());
  }

  public override void EmitCallToMain(Method mainMethod, string baseName, ConcreteSyntaxTree callToMainTree) {
    // The source retains its original entry point. No compiled main wrapper belongs here.
  }

  public override Task<bool> OnPostGenerate(string dafnyProgramName, string targetDirectory,
    IDafnyOutputWriter outputWriter) => Task.FromResult(true);

  public override async Task<(bool Success, object CompilationResult)> CompileTargetProgram(string dafnyProgramName,
    string targetProgramText, string callToMain, string targetFilename,
    ReadOnlyCollection<string> otherFileNames, bool runAfterCompile, IDafnyOutputWriter outputWriter) {
    if (runAfterCompile || Options.RunAfterCompile) {
      await outputWriter.Status("The dfy-source target emits source only; verify the emitted .dfy file, then run it with an executable target.");
      return (false, null);
    }
    return (true, null);
  }

  public override Task<bool> RunTargetProgram(string dafnyProgramName, string targetProgramText, string callToMain,
    string targetFilename, ReadOnlyCollection<string> otherFileNames, object compilationResult,
    IDafnyOutputWriter outputWriter) => Task.FromResult(false);

  public override void InstrumentCompiler(CompilerInstrumenter instrumenter, Program dafnyProgram) {
  }
}
