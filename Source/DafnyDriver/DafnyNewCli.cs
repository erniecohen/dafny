#nullable enable
using System;
using System.Collections;
using System.Collections.Generic;
using System.CommandLine;
using System.CommandLine.Builder;
using System.CommandLine.Invocation;
using System.CommandLine.Parsing;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Threading;
using System.Threading.Tasks;
using DafnyB3.Backend;
using DafnyCore;
using DafnyDriver.Commands;
using Microsoft.Boogie;
using Microsoft.Dafny.Compilers;
using Microsoft.Dafny.LanguageServer;

namespace Microsoft.Dafny;

public static class DafnyNewCli {
  public const string ToolchainDebuggingHelpName = "--help-internal";
  public static readonly RootCommand RootCommand = new("The Dafny CLI enables working with Dafny, a verification-aware programming language. Use 'dafny -?' to see help for the previous CLI format.");

  private static void AddCommand(Command command) {
    if (command.Name is "build" or "run" or "test" or "measure-complexity" or "generate-tests" or "find-dead-code") {
      foreach (var option in B3Options.All) {
        command.AddOption(option);
      }
    }
    if (command.Name == "translate") {
      // Each target verifies before it translates.
      foreach (var target in command.Subcommands) {
        foreach (var option in B3Options.All) {
          target.AddOption(option);
        }
      }
    }
    RootCommand.AddCommand(command);
    RootCommand.TreatUnmatchedTokensAsErrors = false;
  }

  static DafnyNewCli() {
    DafnyFile.RegisterExtensionHandler(DafnyProject.Extension, (options, fileSystem, reporter, uri, uriOrigin, asLibrary) => HandleDafnyProject(fileSystem, options, reporter, uri, uriOrigin, asLibrary));
    AddCommand(ResolveCommand.Create());
    AddCommand(VerifyCommand.Create());
    AddCommand(BuildCommand.Create());
    AddCommand(RunCommand.Create());
    AddCommand(TranslateCommand.Create());
    AddCommand(FormatCommand.Create());
    AddCommand(DocCommand.Create());
    AddCommand(MeasureComplexityCommand.Create());
    AddCommand(ServerCommand.Instance);
    AddCommand(TestCommand.Create());
    AddCommand(GenerateTestsCommand.Create());
    AddCommand(DeadCodeCommand.Create());
    AddCommand(AuditCommand.Create());
    AddCommand(CoverageReportCommand.Create());
    AddCommand(DocumentationCommand.Create());
    AddCommand(ExtractCommand.Create());
    AddCommand(CacheCommand.Create());

    OptionRegistry.CheckOptionsAreKnown(AllOptions);

    // This SHOULD find the same method but returns null for some reason:
    // typeof(ParseResult).GetMethod("GetValueForOption", 1, new[] { typeof(Option<>) });
    foreach (var method in typeof(ParseResult).GetMethods()) {
      if (method.Name == "GetValueForOption" && method.GetGenericArguments().Length == 1) {
        GetValueForOptionMethod = method;
      }
    }
    Debug.Assert(GetValueForOptionMethod != null);

    var builder = new CommandLineBuilder(RootCommand).UseDefaults();
    builder = AddDeveloperHelp(RootCommand, builder);
    Parser = builder.Build();
  }

  /// <summary>The environment variable that names the cache root when no option does.</summary>
  public const string CacheDirectoryVariable = "DAFNY_CACHE_DIR";

  public delegate Task<int> ContinueWithOptions(DafnyOptions dafnyOptions, InvocationContext context);
  public static void SetHandlerUsingDafnyOptionsContinuation(Command command, ContinueWithOptions continuation,
    Func<Option, DafnyOptions, bool>? useProjectOption = null) {

    async Task Handle(InvocationContext context) {
      WritersConsole console = (WritersConsole)context.Console;
      var dafnyOptions = new DafnyOptions(console.InputWriter, console.OutWriter, console.ErrWriter);
      dafnyOptions.Environment =
        "Command-line arguments: " + string.Join(" ", context.ParseResult.Tokens.Select(t => t.Value).
          Where(s => !string.IsNullOrEmpty(s)));
      dafnyOptions.ShowEnv = ExecutionEngineOptions.ShowEnvironment.Never;
      var optionValues = new Dictionary<Option, object>();
      var options = new Options(optionValues, new Dictionary<Argument, object>());
      dafnyOptions.Options = options;

      foreach (var argument in command.Arguments) {
        var result = context.ParseResult.FindResultFor(argument)?.GetValueOrDefault();
        if (result != null) {
          options.Arguments[argument] = result;
        }
      }

      ProcessOption(context, CommonOptionBag.UseBaseFileName, dafnyOptions);
      dafnyOptions.ApplyBinding(CommonOptionBag.UseBaseFileName);

      var singleFile = context.ParseResult.GetValueForArgument(DafnyCommands.FileArgument);
      if (singleFile != null) {
        if (!await ProcessFile(dafnyOptions, singleFile)) {
          context.ExitCode = (int)ExitValue.PREPROCESSING_ERROR;
          return;
        }
      }
      var files = context.ParseResult.GetValueForArgument(DafnyCommands.FilesArgument);
      if (files != null) {
        foreach (var file in files) {
          if (!await ProcessFile(dafnyOptions, file)) {
            context.ExitCode = (int)ExitValue.PREPROCESSING_ERROR;
            return;
          }
        }
      }

      ProcessOption(context, DafnyProject.FindProjectOption, dafnyOptions);
      var firstFile = dafnyOptions.CliRootSourceUris.FirstOrDefault();
      if (dafnyOptions.DafnyProject == null && dafnyOptions.Get(DafnyProject.FindProjectOption) && firstFile != null) {
        var opener = new ProjectFileOpener(OnDiskFileSystem.Instance, Token.Cli);
        var project = await opener.TryFindProject(firstFile);
        if (project != null) {
          await project.Validate(dafnyOptions.OutputWriter, AllOptions);
        }
        dafnyOptions.DafnyProject = project;
      }

      // Process the opt-in before options whose project values depend on it.
      if (command.Options.Contains(CommonOptionBag.ProjectOutput)) {
        ProcessOption(context, CommonOptionBag.ProjectOutput, dafnyOptions);
      }

      bool FromCli(Option option) => context.ParseResult.FindResultFor(option)?.Token is not null;
      bool Requested(Option option) => FromCli(option) || dafnyOptions.DafnyProject?.Options.ContainsKey(option.Name) == true;
      var hasBackendOption = command.Options.Contains(B3Options.VerificationBackend);
      var backendFromCli = FromCli(B3Options.VerificationBackend);
      if (hasBackendOption) {
        ProcessOption(context, B3Options.VerificationBackend, dafnyOptions, !backendFromCli);
      } else if (dafnyOptions.DafnyProject?.Options.TryGetValue(B3Options.VerificationBackend.Name, out var projectBackend) == true &&
                 Equals(projectBackend, "b3") && B3Options.ProjectSelectionConflict(command) is { } selectionConflict) {
        // Even commands without a backend selector can reach a verifier through a project file.
        ReportBackendConflict(selectionConflict);
        return;
      }
      var b3Selected = B3Options.Selected(dafnyOptions);
      var overridingBackendToBoogie = backendFromCli && !b3Selected;

      foreach (var option in command.Options) {
        if (option == CommonOptionBag.UseBaseFileName || option == DafnyProject.FindProjectOption ||
            option == B3Options.VerificationBackend) {
          continue;
        }
        try {
          var backendPath = option == B3Options.Worker || option == B3Options.Solver;
          var scalarOverride = (backendPath || b3Selected && option.Arity.MaximumNumberOfValues <= 1) && FromCli(option);
          var useProjectValue = !scalarOverride && !(backendPath && overridingBackendToBoogie);
          ProcessOption(context, option, dafnyOptions, useProjectValue && (useProjectOption?.Invoke(option, dafnyOptions) ?? true));
        } catch (ArgumentException e) {
          context.ExitCode = (int)ExitValue.PREPROCESSING_ERROR;
          await dafnyOptions.OutputWriter.Status($"Invalid value for option {option.Name}: {e.Message}");
          return;
        }
      }

      if (hasBackendOption && B3Options.CapabilityConflict(dafnyOptions, command, Requested) is { } conflict) {
        ReportBackendConflict(conflict);
        return;
      }

      foreach (var option in command.Options) {
        try {
          dafnyOptions.ApplyBinding(option);
        } catch (Exception e) {
          context.ExitCode = (int)ExitValue.PREPROCESSING_ERROR;
          await dafnyOptions.OutputWriter.Status(
            $"Invalid value for option {option.Name}: {e.Message}");
          return;
        }
      }

      if (dafnyOptions.RejectedBoogieArguments) {
        // --boogie wrote the error, and would otherwise verify without what the argument asks for
        context.ExitCode = (int)ExitValue.PREPROCESSING_ERROR;
        return;
      }

      if (b3Selected && B3Options.ConfigureSolver(dafnyOptions) is { } solverConflict) {
        ReportBackendConflict(solverConflict);
        return;
      }

      // The cache root comes from the command line, then the project file, then DAFNY_CACHE_DIR.
      // The variable is a default for runs that can use a cache; it never makes another run fail.
      if (!b3Selected && command.Options.Contains(CommonOptionBag.VerificationCache) &&
          string.IsNullOrEmpty(dafnyOptions.Get(CommonOptionBag.VerificationCache)) &&
          dafnyOptions.Get(CommonOptionBag.TypeSystemRefresh) &&
          Environment.GetEnvironmentVariable(CacheDirectoryVariable) is { Length: > 0 } cacheDirectory) {
        options.OptionArguments[CommonOptionBag.VerificationCache] = cacheDirectory;
      }

      if (dafnyOptions.Get(CommonOptionBag.VerificationCache) != null &&
          !dafnyOptions.Get(CommonOptionBag.TypeSystemRefresh) && !CacheCommand.IsCacheCommand(command)) {
        await dafnyOptions.OutputWriter.Status("Error: --verification-cache requires --type-system-refresh");
        context.ExitCode = (int)ExitValue.DAFNY_ERROR;
        return;
      }

      if (dafnyOptions.Get(CommonOptionBag.TranslationGlobalInputs) &&
          !dafnyOptions.Get(CommonOptionBag.TypeSystemRefresh)) {
        await dafnyOptions.OutputWriter.Status("Error: --translation-global-inputs requires --type-system-refresh");
        context.ExitCode = (int)ExitValue.DAFNY_ERROR;
        return;
      }

      if (dafnyOptions.Get(CommonOptionBag.TranslationCache) &&
          !dafnyOptions.Get(CommonOptionBag.TypeSystemRefresh)) {
        await dafnyOptions.OutputWriter.Status("Error: --translation-cache requires --type-system-refresh");
        context.ExitCode = (int)ExitValue.DAFNY_ERROR;
        return;
      }

      if (dafnyOptions.Get(CommonOptionBag.PersistentTranslation) &&
          !dafnyOptions.Get(CommonOptionBag.TypeSystemRefresh)) {
        await dafnyOptions.OutputWriter.Status("Error: --persistent-translation requires --type-system-refresh");
        context.ExitCode = (int)ExitValue.DAFNY_ERROR;
        return;
      }

      if (dafnyOptions.Get(CommonOptionBag.PersistentTranslation) &&
          string.IsNullOrEmpty(dafnyOptions.Get(CommonOptionBag.VerificationCache))) {
        await dafnyOptions.OutputWriter.Status("Error: --persistent-translation requires --verification-cache");
        context.ExitCode = (int)ExitValue.DAFNY_ERROR;
        return;
      }

      if (dafnyOptions.Get(CommonOptionBag.PersistentIdeReports) &&
          !dafnyOptions.Get(CommonOptionBag.PersistentTranslation)) {
        await dafnyOptions.OutputWriter.Status("Error: --persistent-ide-reports requires --persistent-translation");
        context.ExitCode = (int)ExitValue.DAFNY_ERROR;
        return;
      }

      if (dafnyOptions.Get(CommonOptionBag.PersistentCounterexamples) &&
          !dafnyOptions.Get(CommonOptionBag.PersistentTranslation)) {
        await dafnyOptions.OutputWriter.Status("Error: --persistent-counterexamples requires --persistent-translation");
        context.ExitCode = (int)ExitValue.DAFNY_ERROR;
        return;
      }

      if (dafnyOptions.Get(CommonOptionBag.PersistentTranslationAudit) &&
          !dafnyOptions.Get(CommonOptionBag.PersistentTranslation)) {
        await dafnyOptions.OutputWriter.Status("Error: --persistent-translation-audit requires --persistent-translation");
        context.ExitCode = (int)ExitValue.DAFNY_ERROR;
        return;
      }

      if (dafnyOptions.Get(CommonOptionBag.MemberInvariants) &&
          !dafnyOptions.Get(CommonOptionBag.TypeSystemRefresh)) {
        await dafnyOptions.OutputWriter.Status("Error: --member-invariants requires --type-system-refresh");
        context.ExitCode = (int)ExitValue.DAFNY_ERROR;
        return;
      }

      if (dafnyOptions.Get(CommonOptionBag.RecursiveModules) &&
          !dafnyOptions.Get(CommonOptionBag.MemberInvariants)) {
        await dafnyOptions.OutputWriter.Status("Error: --recursive-modules requires --member-invariants");
        context.ExitCode = (int)ExitValue.DAFNY_ERROR;
        return;
      }

      dafnyOptions.ApplyDefaultOptionsWithoutSettingsDefault();
      dafnyOptions.UsingNewCli = true;

      // Validate the effective options after CLI/project precedence is applied,
      // before parsing or resolving source. This is a rejected configuration,
      // with the same exit code as other Dafny front-end errors.
      var resolutionThreadsResult = context.ParseResult.FindResultFor(CommonOptionBag.ResolutionThreads);
      var resolutionThreadsRequested = resolutionThreadsResult?.Token is not null ||
        dafnyOptions.DafnyProject?.Options.ContainsKey(CommonOptionBag.ResolutionThreads.Name) == true;
      // A default-worker implementation can use this same resolver without an
      // explicit opt-in. It must still report ordinary legacy resolution errors.
      if (resolutionThreadsRequested && dafnyOptions.Get(CommonOptionBag.ResolutionThreads) > 0 &&
          !dafnyOptions.Get(CommonOptionBag.TypeSystemRefresh)) {
        await dafnyOptions.OutputWriter.Status("Error: --resolution-threads requires --type-system-refresh.");
        context.ExitCode = (int)ExitValue.DAFNY_ERROR;
        return;
      }

      var translationWorkersResult = context.ParseResult.FindResultFor(CommonOptionBag.TranslationWorkers);
      var translationWorkersRequested = translationWorkersResult?.Token is not null ||
        dafnyOptions.DafnyProject?.Options.ContainsKey(CommonOptionBag.TranslationWorkers.Name) == true;
      if (translationWorkersRequested && dafnyOptions.Get(CommonOptionBag.TranslationWorkers) > 1 &&
          !dafnyOptions.Get(CommonOptionBag.TypeSystemRefresh)) {
        await dafnyOptions.OutputWriter.Status("Error: --translation-workers requires --type-system-refresh.");
        context.ExitCode = (int)ExitValue.DAFNY_ERROR;
        return;
      }

      if (dafnyOptions.Get(CommonOptionBag.WaitForDebugger)) {
        while (!Debugger.IsAttached) {
          Thread.Sleep(100);
        }
      }

      // A project dependency's build chooses its backend, and is gated, under this invocation.
      dafnyOptions.Invocation = new CliInvocation(command, command.Options.Where(FromCli).ToHashSet(),
        dafnyOptions.DafnyProject?.Options.Keys.ToHashSet() ?? []) { UsesB3 = b3Selected };
      context.ExitCode = await continuation(dafnyOptions, context);

      void ReportBackendConflict(string message) {
        var reporter = dafnyOptions.Get(CommonOptionBag.JsonDiagnostics)
          ? (ErrorReporter)new JsonConsoleErrorReporter(dafnyOptions) : new ConsoleErrorReporter(dafnyOptions);
        reporter.Error(MessageSource.Project, Token.Cli, message);
        context.ExitCode = (int)ExitValue.PREPROCESSING_ERROR;
      }
    }

    command.SetHandler(Handle);
  }

  private static void ProcessOption(InvocationContext context, Option option, DafnyOptions dafnyOptions,
    bool useProjectOption = true) {
    var options = dafnyOptions.Options;
    var result = context.ParseResult.FindResultFor(option);
    if (option == CommonOptionBag.Output && dafnyOptions.Get(CommonOptionBag.ProjectOutput)) {
      object? rawValue = null;
      if (result != null && !Equals(result.Token, null)) {
        rawValue = result.Tokens[0].Value;
      } else {
        dafnyOptions.DafnyProject?.Options.TryGetValue(option.Name, out rawValue);
      }
      // Full-path conversion turns an empty value or . / .. into a directory name.
      if (rawValue is string path && (path.Length == 0 || Path.GetFileName(path) is "." or "..")) {
        throw new ArgumentException("Invalid output filename: specify a filename with a nonempty stem, not a directory.");
      }
    }
    object? projectFileValue = null;
    var hasProjectFileValue = useProjectOption &&
      (option != CommonOptionBag.Output || result == null || Equals(result.Token, null)) &&
      (dafnyOptions.DafnyProject?.TryGetValue(option, out projectFileValue) ?? false);
    object value;
    if (option.Arity.MaximumNumberOfValues <= 1) {
      // If multiple values aren't allowed, CLI options take precedence over project file options
      value = (result == null || Equals(result.Token, null)) && hasProjectFileValue
        ? projectFileValue!
        : GetValueForOption(context.ParseResult, option);
    } else {
      // If multiple values ARE allowed, CLI options come after project file options
      var elementType = option.ValueType.GetGenericArguments()[0];
      var valueAsList = (IList)Activator.CreateInstance(typeof(List<>).MakeGenericType(elementType))!;
      if (hasProjectFileValue) {
        foreach (var element in (IEnumerable)projectFileValue!) {
          valueAsList.Add(element);
        }
      }
      if (result != null) {
        foreach (var element in (IEnumerable)GetValueForOption(context.ParseResult, option)) {
          valueAsList.Add(element);
        }
      }

      value = valueAsList;
    }

    options.OptionArguments[option] = value;
  }

  public static Task<int> Execute(IConsole console, IReadOnlyList<string> arguments) {
    foreach (var symbol in AllSymbols) {
      if (symbol is Option option) {
        if (!option.Arity.Equals(ArgumentArity.ZeroOrMore) && !option.Arity.Equals(ArgumentArity.OneOrMore)) {
          option.AllowMultipleArgumentsPerToken = true;
        }
      }
    }

    return Parser.InvokeAsync(arguments.ToArray(), console);
  }

  private static readonly MethodInfo GetValueForOptionMethod;
  private static readonly System.CommandLine.Parsing.Parser Parser;

  // This bit of reflective trickery is necessary because
  // ParseResult.GetValueForOption<T>(Option<T>) will convert tokens to T as necessary,
  // but ParseResult.GetValueForOption(Option) behaves like it was passed a Option<object> and doesn't.
  // To work around this we use reflection to invoke the former, passing Option.ValueType as the T argument.
  // This technique could also be used to fix the discrepancy between
  // DafnyOptions.Get<T>(Option<T>) and DafnyOptions.Get(Option)
  // (where in that case the latter doesn't set the default value).
  private static object GetValueForOption(ParseResult result, Option option) {
    // Use Reflection to invoke GetValueForOption<T> for the correct T
    var generic = GetValueForOptionMethod.MakeGenericMethod(option.ValueType);
    return generic.Invoke(result, [option])!;
  }

  private static async Task<bool> ProcessFile(DafnyOptions dafnyOptions, FileInfo singleFile) {
    var isProjectFile = Path.GetExtension(singleFile.FullName) == DafnyProject.Extension;
    if (isProjectFile) {
      return await ProcessProjectFile(dafnyOptions, new Uri(singleFile.FullName));
    }

    dafnyOptions.CliRootSourceUris.Add(new Uri(singleFile.FullName));
    return true;
  }

  private static async Task<bool> ProcessProjectFile(DafnyOptions dafnyOptions, Uri file) {
    if (dafnyOptions.DafnyProject != null) {
      var first = dafnyOptions.GetPrintPath(dafnyOptions.DafnyProject.Uri.LocalPath);
      await dafnyOptions.ErrorWriter.WriteLineAsync($"Only one project file can be used at a time. Both {first} and {dafnyOptions.GetPrintPath(file.LocalPath)} were specified");
      return false;
    }

    if (!File.Exists(file.LocalPath)) {
      await dafnyOptions.ErrorWriter.WriteLineAsync($"Error: file {dafnyOptions.GetPrintPath(file.LocalPath)} not found");
      return false;
    }
    var projectFile = await DafnyProject.Open(OnDiskFileSystem.Instance, file, Token.Cli);

    await projectFile.Validate(dafnyOptions.OutputWriter, AllOptions);
    dafnyOptions.DafnyProject = projectFile;
    return true;
  }

  private static IEnumerable<IdentifierSymbol> AllSymbols {
    get {
      var result = new HashSet<IdentifierSymbol>();
      var commands = new Stack<Command>();
      commands.Push(RootCommand);
      while (commands.Any()) {
        var current = commands.Pop();
        result.Add(current);
        foreach (var option in current.Options) {
          result.Add(option);
        }
        foreach (var child in current.Subcommands) {
          commands.Push(child);
        }
      }
      return result;
    }
  }

  /// <summary>The options of every command.</summary>
  internal static IEnumerable<Option> AllOptions => AllSymbols.OfType<Option>();

  private static CommandLineBuilder AddDeveloperHelp(RootCommand rootCommand, CommandLineBuilder builder) {
    var languageDeveloperHelp = new Option<bool>(ToolchainDebuggingHelpName,
      "Show help and usage information, including options designed for developing the Dafny language and toolchain.");
    rootCommand.AddGlobalOption(languageDeveloperHelp);
    bool helpShown = false;
    builder = builder.UseHelp(_ => helpShown = true);

    builder = builder.AddMiddleware(async (context, next) => {
      if ((context.ParseResult.CommandResult.Command.IsHidden && helpShown) || context.ParseResult.FindResultFor(languageDeveloperHelp) is { }) {

        foreach (var symbol in AllSymbols) {
          symbol.IsHidden = false;
        }

        context.InvocationResult = new HelpResult();
      } else {
        await next(context);
      }
    }, MiddlewareOrder.Configuration - 101);
    return builder;
  }

  private static async IAsyncEnumerable<DafnyFile> HandleDafnyProject(IFileSystem fileSystem, DafnyOptions options,
    ErrorReporter reporter,
    Uri uri,
    IOrigin uriOrigin,
    bool asLibrary) {
    if (!asLibrary) {
      reporter.Error(MessageSource.Project, uriOrigin, "Using a Dafny project file as a source file is not supported.");
      yield break;
    }

    var dependencyProject = await DafnyProject.Open(fileSystem, uri, uriOrigin);
    var dependencyOptions =
      DooFile.CheckAndGetLibraryOptions(reporter, uri, options, uriOrigin, dependencyProject.Options);
    if (dependencyOptions == null) {
      yield break;
    }

    if (options.Get(DafnyFile.DoNotVerifyDependencies) || !options.Verify) {
      foreach (var libraryRootSetFile in dependencyProject.GetRootSourceUris(fileSystem)) {
        var file = DafnyFile.HandleDafnyFile(fileSystem, reporter, dependencyOptions, libraryRootSetFile,
          dependencyProject.StartingToken, true, false);
        if (file != null) {
          yield return file;
        }
      }
    } else {
      // The dependency is verified by its effective backend, B3 or native, and never by the other.
      if (B3Dependencies.Configure(options, dependencyOptions, dependencyProject) is { } conflict) {
        reporter.Error(MessageSource.Project, uriOrigin,
          conflict == B3Dependencies.Unsupported ? conflict
            : $"Cannot build dependency {options.GetPrintPath(uri.LocalPath)}: {conflict}");
        yield break;
      }
      B3Dependencies.ShareLogs(options, dependencyOptions);
      if (options.Verbose) {
        await options.OutputWriter.Status($"Building dependency {options.GetPrintPath(uri.LocalPath)}");
      }

      dependencyOptions.Compile = true;
      dependencyOptions.RunAfterCompile = false;
      var libraryBackend = new LibraryBackend(dependencyOptions);
      dependencyOptions.Backend = libraryBackend;
      dependencyOptions.CompilerName = dependencyOptions.Backend.TargetId;

      dependencyOptions.DafnyProject = dependencyProject;
      dependencyOptions.CliRootSourceUris.Clear();
      dependencyOptions.Compile = true;
      dependencyOptions.RunAfterCompile = false;
      var exitCode = await SynchronousCliCompilation.Run(dependencyOptions);
      if (exitCode == 0 && libraryBackend.DooPath != null) {
        var dooUri = new Uri(libraryBackend.DooPath);
        await foreach (var dooResult in DafnyFile.HandleDooFile(fileSystem, reporter, options, dooUri, uriOrigin, true)) {
          yield return dooResult;
        }
      } else {
        reporter.Error(MessageSource.Project, uriOrigin, $"Failed to build dependency {options.GetPrintPath(uri.LocalPath)}");
      }
    }

  }
}
