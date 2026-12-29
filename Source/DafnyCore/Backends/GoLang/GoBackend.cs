using System;
using System.Collections.Generic;
using System.Collections.ObjectModel;
using System.CommandLine;
using System.Diagnostics;
using System.Diagnostics.Contracts;
using System.IO;
using System.Linq;
using System.Text.Json;
using System.Text.RegularExpressions;
using System.Threading.Tasks;
using DafnyCore.Options;
using Microsoft.Dafny.Compilers;

namespace Microsoft.Dafny;

public class GoBackend : ExecutableBackend {

  public override IReadOnlySet<string> SupportedExtensions => new HashSet<string> { ".go" };

  public override string TargetName => "Go";
  public override bool IsStable => true;
  public override string TargetExtension => "go";

  public override string TargetBaseDir(string dafnyProgramName) {
    var topLevelDir = $"{Path.GetFileNameWithoutExtension(dafnyProgramName)}-go";
    if (GoModuleMode) {
      return topLevelDir;
    }

    return $"{topLevelDir}/src";
  }

  public override bool SupportsInMemoryCompilation => false;
  public override bool TextualTargetIsExecutable => false;

  // Only executable compilation of an admitted recursive group needs this check.
  private bool hasRecursiveModuleGroups;

  public override void Compile(Program program, string dafnyProgramName, ConcreteSyntaxTree output) {
    hasRecursiveModuleGroups = Options.Get(CommonOptionBag.RecursiveModules) &&
      program.CompileModules.Any(module => module.RecursiveGroup != null);
    base.Compile(program, dafnyProgramName, output);
  }

  public bool GoModuleMode { get; set; } = true;
  public string GoModuleName;

  public static readonly Option<string> GoModuleNameCliOption = new("--go-module-name",
    "Set the Go module path for translated code. Execution requires --recursive-modules, the embedded runtime and --standard-libraries:false.") {
  };
  public override IEnumerable<Option<string>> SupportedOptions => new List<Option<string>> { GoModuleNameCliOption };

  static GoBackend() {
    OptionRegistry.RegisterOption(GoModuleNameCliOption, OptionScope.Translation);
  }

  protected override SinglePassCodeGenerator CreateCodeGenerator() {
    var goModuleName = Options.Get(GoModuleNameCliOption);
    GoModuleMode = goModuleName != null;
    if (GoModuleMode) {
      GoModuleName = goModuleName;
    }
    return new GoCodeGenerator(Options, Reporter);
  }

  protected override TranslationRecord CreateTranslationRecord(Program program) {
    var record = base.CreateTranslationRecord(program);
    ((GoCodeGenerator)CodeGenerator).RecordRenamedMembers(program, record);
    return record;
  }

  public override void OnPreCompile(ErrorReporter reporter, ReadOnlyCollection<string> otherFileNames) {
    base.OnPreCompile(reporter, otherFileNames);
    if (Options.Compile && GoModuleMode && Options.Get(CommonOptionBag.UseStandardLibraries)) {
      Reporter.Error(MessageSource.Compiler, Token.Cli,
        "Go module execution does not support --standard-libraries: its native standard-library imports are not module-qualified. " +
        "Use GOPATH mode or --standard-libraries:false.");
    }
  }

  public override async Task<bool> OnPostGenerate(string dafnyProgramName, string targetDirectory, IDafnyOutputWriter outputWriter) {
    return await base.OnPostGenerate(dafnyProgramName, targetDirectory, outputWriter) && await OptimizeImports(targetDirectory, outputWriter);
  }

  private async Task<bool> OptimizeImports(string targetFilename, IDafnyOutputWriter outputWriter) {
    var goArgs = new List<string> {
      "-w",
      targetFilename
    };

    var writer = new StringWriter();
    var psi = PrepareProcessStartInfo("goimports", goArgs);

    var result = await RunProcess(psi, writer, writer);
    if (result != 0) {
      await outputWriter.Status("Error occurred while invoking goimports:" + writer);
    }
    return 0 == result;
  }

  public override async Task<(bool Success, object CompilationResult)> CompileTargetProgram(string dafnyProgramName,
    string targetProgramText,
    string callToMain, /*?*/
    string targetFilename /*?*/, ReadOnlyCollection<string> otherFileNames,
    bool runAfterCompile, IDafnyOutputWriter outputWriter) {
    if (runAfterCompile) {
      Contract.Assert(callToMain != null);  // this is part of the contract of CompileTargetProgram
      // Since the program is to be run soon, nothing further is done here. Any compilation errors (that is, any errors
      // in the emitted program--this should never happen if the compiler itself is correct) will be reported as 'go run'
      // will run the program.
      return (true, null);
    } else {
      // compile now
      return (await SendToNewGoProcess(dafnyProgramName, targetFilename, otherFileNames,
        outputWriter, callToMain != null, run: false), null);
    }
  }

  public override Task<bool> RunTargetProgram(string dafnyProgramName, string targetProgramText,
    string callToMain, /*?*/
    string targetFilename, ReadOnlyCollection<string> otherFileNames,
    object compilationResult, IDafnyOutputWriter outputWriter) {

    return SendToNewGoProcess(dafnyProgramName, targetFilename, otherFileNames, outputWriter, hasMain: true, run: true);
  }

  private async Task<bool> SendToNewGoProcess(string dafnyProgramName, string targetFilename,
    ReadOnlyCollection<string> otherFileNames,
    IDafnyOutputWriter outputWriter, bool hasMain, bool run) {

    var externIndex = 0;
    foreach (var otherFileName in otherFileNames) {
      if (Path.GetExtension(otherFileName) != ".go") {
        await outputWriter.Status($"Unrecognized file as extra input for Go compilation: {otherFileName}");
        return false;
      }

      if (!await CopyExternLibraryIntoPlace(mainProgram: targetFilename, externFilename: otherFileName,
            externIndex: externIndex++, outputWriter: outputWriter)) {
        return false;
      }
    }

    if (GoModuleMode) {
      if (!Options.Get(CommonOptionBag.RecursiveModules)) {
        Reporter.Error(MessageSource.Compiler, Token.Cli,
          "Go module execution requires --recursive-modules. Use translate go for module output without execution.");
        return false;
      }
      if (!Options.IncludeRuntime) {
        Reporter.Error(MessageSource.Compiler, Token.Cli,
          "Go module build/run with --recursive-modules requires --include-runtime. " +
          "Use translate go for an externally managed runtime and dependencies.");
        return false;
      }
    }

    if (hasRecursiveModuleGroups && !await CheckPackageCycles(targetFilename)) {
      return false;
    }

    List<string> goArgs = [];
    if (run) {
      goArgs.Add("run");
    } else {
      string output;
      var outputToFile = !Options.RunAfterCompile;

      if (outputToFile) {
        string extension;
        if (hasMain) {
          switch (Environment.OSVersion.Platform) {
            case PlatformID.Unix:
            case PlatformID.MacOSX:
            case (PlatformID)128: // early Mono
              extension = null;
              break;
            default:
              extension = "exe";
              break;
          }
        } else {
          extension = "a";
        }
        output = Path.ChangeExtension(dafnyProgramName, extension);
      } else {
        // This is used when there is no main method but user has invoked dafny run.
        switch (Environment.OSVersion.Platform) {
          case PlatformID.Unix:
          case PlatformID.MacOSX:
          case (PlatformID)128: // early Mono
            output = "/dev/null";
            break;
          default:
            output = "NUL";
            break;
        }
      }

      goArgs.Add("build");
      goArgs.Add("-o");
      goArgs.Add(output);
    }

    goArgs.Add(GoModuleMode ? "." : targetFilename);
    goArgs.AddRange(Options.MainArgs);

    var psi = PrepareProcessStartInfo("go", goArgs);

    ConfigureGoProcess(psi, targetFilename);

    await using var sw = outputWriter.StatusWriter();
    await using var ew = outputWriter.ErrorWriter();
    return 0 == await RunProcess(psi, sw, ew);
  }

  private void ConfigureGoProcess(ProcessStartInfo psi, string targetFilename) {
    if (GoModuleMode) {
      psi.WorkingDirectory = Path.GetFullPath(Path.GetDirectoryName(targetFilename)!);
      psi.EnvironmentVariables["GO111MODULE"] = "on";
      psi.EnvironmentVariables["GOWORK"] = "off";
    } else {
      psi.EnvironmentVariables["GOPATH"] = GoPath(targetFilename);
      psi.EnvironmentVariables["GO111MODULE"] = "auto";
    }
  }

  private async Task<bool> CheckPackageCycles(string targetFilename) {
    // Ask Go's loader, rather than approximating imports in foreign source text.
    // -e returns dependency errors as JSON and does not compile or execute packages.
    var psi = PrepareProcessStartInfo("go", ["list", "-e", "-json", GoModuleMode ? "." : targetFilename]);
    ConfigureGoProcess(psi, targetFilename);
    using var output = new StringWriter();
    using var errors = new StringWriter();
    if (await RunProcess(psi, output, errors) != 0) {
      // Preserve ordinary compiler diagnostics for missing tools, dependencies,
      // malformed files and other errors that cannot be classified here.
      return true;
    }
    try {
      using var json = JsonDocument.Parse(output.ToString());
      var root = json.RootElement;
      if (root.ValueKind != JsonValueKind.Object) {
        return true;
      }
      var packageErrors = new List<JsonElement>();
      if (root.TryGetProperty("Error", out var error)) {
        packageErrors.Add(error);
      }
      if (root.TryGetProperty("DepsErrors", out var dependencies) &&
          dependencies.ValueKind == JsonValueKind.Array) {
        packageErrors.AddRange(dependencies.EnumerateArray());
      }
      foreach (var packageError in packageErrors) {
        if (packageError.ValueKind == JsonValueKind.Object &&
            packageError.TryGetProperty("Err", out var message) &&
            message.ValueKind == JsonValueKind.String &&
            message.GetString() == "import cycle not allowed" &&
            packageError.TryGetProperty("ImportStack", out var stack) &&
            stack.ValueKind == JsonValueKind.Array &&
            stack.EnumerateArray().All(import => import.ValueKind == JsonValueKind.String)) {
          var imports = stack.EnumerateArray().Select(import => import.GetString()).ToList();
          // Omit the non-cyclic prefix when Go returns a closed cycle.
          if (imports.Count > 1) {
            var first = imports.IndexOf(imports[^1]);
            if (first < imports.Count - 1) {
              imports = imports.Skip(first).ToList();
            }
          }
          Reporter.Error(MessageSource.Compiler, Token.Cli,
            "Go recursive-module compilation cannot preserve separate packages with an import cycle: " +
            string.Join(" -> ", imports) + ". Go forbids cyclic package imports (import cycle not allowed). " +
            "Use one compatible goGroupPackage owner or remove the native import back-edge.");
          return false;
        }
      }
    } catch (JsonException) {
      // An unrecognized loader response must not make an invalid program pass:
      // the ordinary go build/run below still performs the complete check.
    }
    return true;
  }

  static string GoPath(string filename) {
    var dirName = Path.GetDirectoryName(Path.GetDirectoryName(filename));

    Contract.Assert(dirName != null);

    // Filename is Foo-go/src/Foo.go, so go two directories up
    return Path.GetFullPath(dirName);
  }

  async Task<bool> CopyExternLibraryIntoPlace(string externFilename, string mainProgram, int externIndex, IDafnyOutputWriter outputWriter) {
    // Grossly, we need to look in the file to figure out where to put it
    var pkgName = FindPackageName(externFilename);
    if (pkgName == null) {
      await outputWriter.Status($"Unable to determine package name: {externFilename}");
      return false;
    }
    if (pkgName.StartsWith("_")) {
      // Check this here because otherwise Go acts like the package simply doesn't exist, which is confusing
      await outputWriter.Status($"Go packages can't start with underscores: {pkgName}");
      return false;
    }

    var mainDir = Path.GetDirectoryName(mainProgram);

    Contract.Assert(mainDir != null);

    var tgtDir = Path.Combine(mainDir, pkgName);
    // Group members can supply methods in the generated package, in several files.
    // Preserve the historical file layout when the experimental option is off.
    var targetName = Options.Get(CommonOptionBag.RecursiveModules)
      ? $"dafny_extern_{externIndex}.go" : pkgName + ".go";
    var tgtFilename = Path.Combine(tgtDir, targetName);

    Directory.CreateDirectory(tgtDir);
    File.Copy(externFilename, tgtFilename, overwrite: true);

    string relTgtFilename;
    var cwd = Directory.GetCurrentDirectory();
    if (tgtFilename.StartsWith(cwd)) {
      relTgtFilename = tgtFilename.Substring(cwd.Length + 1); // chop off relative path and '/'
    } else {
      relTgtFilename = tgtFilename;
    }
    if (Options.Verbose) {
      await outputWriter.Status($"Additional input {externFilename} copied to {relTgtFilename}");
    }
    return true;
  }

  private static string FindPackageName(string externFilename) {
    using var rd = new StreamReader(new FileStream(externFilename, FileMode.Open, FileAccess.Read));
    while (rd.ReadLine() is { } line) {
      var match = PackageLine.Match(line);
      if (match.Success) {
        return match.Groups[1].Value;
      }
    }
    return null;
  }

  private static readonly Regex PackageLine = new Regex(@"^\s*package\s+([a-zA-Z0-9_]+)\s*$");

  public GoBackend(DafnyOptions options) : base(options) {
  }
}
