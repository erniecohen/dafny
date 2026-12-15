#nullable enable

using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.CommandLine;
using System.CommandLine.Help;
using System.IO;
using System.Linq;
using System.Reactive;
using System.Reactive.Subjects;
using System.Threading;
using System.Threading.Tasks;
using Microsoft.Boogie;
using Microsoft.Dafny.Compilers;
using Microsoft.Extensions.Logging;
using OmniSharp.Extensions.LanguageServer.Protocol.Models;
using VC;
using VCGeneration;
using Range = OmniSharp.Extensions.LanguageServer.Protocol.Models.Range;

namespace Microsoft.Dafny;

public delegate Compilation CreateCompilation(
  ExecutionEngine boogieEngine,
  CompilationInput compilation);

public record FilePosition(Uri Uri, Position Position);
/// <summary>
/// The compilation of a single version of a program
/// After calling Start, the document will be parsed and resolved.
///
/// To verify a symbol, VerifySymbol must be called.
/// </summary>
public class Compilation : IDisposable {

  private readonly ILogger logger;
  private readonly IFileSystem fileSystem;
  private readonly ITextDocumentLoader documentLoader;
  private readonly IProgramVerifier verifier;

  private readonly TaskCompletionSource started = new();
  private readonly CancellationTokenSource cancellationSource;

  public bool Started => started.Task.IsCompleted;
  public CancellationToken CancellationToken => cancellationSource.Token;

  /// <summary>
  /// FilePosition is required because the default module lives in multiple files
  /// </summary>
  private readonly LazyConcurrentDictionary<ModuleDefinition,
    Task<IReadOnlyDictionary<ICanVerify, IReadOnlyList<IVerificationWork>>>> translatedModules = new();

  private readonly ConcurrentDictionary<ModuleDefinition, ProofDependencyManager> moduleProofDependencies = new();
  private readonly ConcurrentDictionary<ModuleDefinition, VerificationWorkManifest> moduleWork = new();

  private readonly ConcurrentDictionary<ICanVerify, Unit> verifyingOrVerifiedSymbols = new();
  private readonly LazyConcurrentDictionary<ICanVerify, IReadOnlyList<IVerificationWork>> tasksPerVerifiable = new();

  public DafnyOptions Options => Input.Options;
  public CompilationInput Input { get; }
  public DafnyProject Project => Input.Project;
  private readonly Func<ResolutionResult, ModuleDefinition, VerificationPreparationRequest> createPreparationRequest;
  /// <summary>Lets the backend forget a reported module's work (F4 change 3); null releases nothing.</summary>
  private readonly Func<IEnumerable<IVerificationWork>, int>? releaseWork;

  private readonly Subject<ICompilationEvent> updates = new();
  public IObservable<ICompilationEvent> Updates => updates;

  private Program? programAfterParsing;
  private Program? transformedProgram;
  private readonly IDisposable staticDiagnosticsSubscription;

  private bool disposed;
  private readonly ObservableErrorReporter errorReporter;
  private readonly PipelineProfile? profile;

  public Task<Program?> ParsedProgram { get; }
  public Task<ResolutionResult?> Resolution { get; }

  public ErrorReporter Reporter => errorReporter;

  public Task<IReadOnlyList<DafnyFile>> RootFiles { get; set; }
  public bool HasErrors { get; private set; }
  public bool ShouldProcessSolverOptions { get; set; } = true;

  public Compilation(
    ILogger<Compilation> logger,
    IFileSystem fileSystem,
    ITextDocumentLoader documentLoader,
    IProgramVerifier verifier,
    ExecutionEngine boogieEngine,
    CompilationInput input
    ) : this(logger, fileSystem, documentLoader, verifier, input,
      (resolution, module) => BoogieVerificationBackend.CreateRequest(boogieEngine, resolution, module),
      work => BoogieVerificationBackend.ReleasePrograms(boogieEngine, work)) { }

  /// <summary>The common scheduling path requires a backend request factory, not a Boogie engine.</summary>
  public Compilation(
    ILogger<Compilation> logger,
    IFileSystem fileSystem,
    ITextDocumentLoader documentLoader,
    IProgramVerifier verifier,
    CompilationInput input,
    Func<ResolutionResult, ModuleDefinition, VerificationPreparationRequest> createPreparationRequest,
    Func<IEnumerable<IVerificationWork>, int>? releaseWork = null) {
    Input = input;
    this.createPreparationRequest = createPreparationRequest;
    this.releaseWork = releaseWork;
    profile = PipelineProfile.For(input.Options);

    this.documentLoader = documentLoader;
    this.logger = logger;
    this.fileSystem = fileSystem;
    this.verifier = verifier;

    errorReporter = new ObservableErrorReporter(Options, Project.Uri);
    errorReporter.Updates.Subscribe(updates);
    staticDiagnosticsSubscription = errorReporter.Updates.Subscribe(newDiagnostic => {
      if (newDiagnostic.Diagnostic.Level == ErrorLevel.Error) {
        HasErrors = true;
      }
    });

    cancellationSource = new();
    cancellationSource.Token.Register(() => started.TrySetCanceled(cancellationSource.Token));

    verificationTickets.Enqueue(Unit.Default);

    RootFiles = DetermineRootFiles();
    ParsedProgram = ParseAsync();
    Resolution = ResolveAsync();

    _ = LogExceptions();
  }

  private async Task LogExceptions() {
    try {
      await RootFiles;
      await ParsedProgram;
      await Resolution;
    } catch (OperationCanceledException) {
    } catch (Exception e) {
      HandleException(e);
    }
  }

  private void HandleException(Exception e) {
    logger.LogCritical(e, "internal exception");
    updates.OnNext(new InternalCompilationException(MessageSource.Project, e));
  }

  public void Start() {
    if (Started) {
      throw new InvalidOperationException("Compilation was already started");
    }

    Project.Errors.CopyDiagnostics(errorReporter);

    started.TrySetResult();
  }

  private async Task<IReadOnlyList<DafnyFile>> DetermineRootFiles() {
    await started.Task;
    var profileStart = profile?.Begin();

    var result = new List<DafnyFile>();

    var handledInput = new HashSet<Uri>();
    foreach (var uri in Options.CliRootSourceUris) {
      if (!handledInput.Add(uri)) {
        continue;
      }
      var shortPath = Path.GetRelativePath(Directory.GetCurrentDirectory(), uri.LocalPath);
      await foreach (var file in DafnyFile.CreateAndValidate(fileSystem, errorReporter, Options, uri, Token.Cli,
                       false,
                       $"command-line argument '{shortPath}' is neither a recognized option nor a Dafny input file (.dfy, .doo, or .toml).")) {
        result.Add(file);
      }
    }

    var includedFiles = new List<DafnyFile>();
    foreach (var uri in Input.Project.GetRootSourceUris(fileSystem)) {
      if (!handledInput.Add(uri)) {
        continue;
      }
      await foreach (var file in DafnyFile.CreateAndValidate(fileSystem, errorReporter, Options, uri,
                       Project.StartingToken)) {
        result.Add(file);
        includedFiles.Add(file);
      }
    }

    if (Options.UseStdin) {
      result.Add(DafnyFile.HandleStandardInput(Options, Token.Cli));
    }

    if (!HasErrors && !result.Any()) {
      errorReporter.Error(MessageSource.Project, GeneratorErrors.ErrorId.None, Project.StartingToken,
        "no Dafny source files were specified as input");
    }

    if (Options.Get(CommonOptionBag.UseStandardLibraries)) {
      if (Options.Backend is LibraryBackend) {
        Options.Set(CommonOptionBag.TranslateStandardLibrary, false);
      }

      // For now the standard libraries are still translated from scratch.
      // This creates issues with separate compilation and will be addressed in https://github.com/dafny-lang/dafny/pull/4877
      var asLibrary = !Options.Get(CommonOptionBag.TranslateStandardLibrary);

      if (Options.CompilerName is null or "cs" or "java" or "go" or "py" or "js") {
        var targetName = Options.CompilerName ?? "notarget";
        var stdlibDooUri = DafnyMain.StandardLibraryUri(Options, targetName);
        await foreach (var targetSpecificFile in DafnyFile.CreateAndValidate(OnDiskFileSystem.Instance, errorReporter,
                         Options, stdlibDooUri, Project.StartingToken, asLibrary)) {
          result.Add(targetSpecificFile);
        }
      }

      await foreach (var file in DafnyFile.CreateAndValidate(fileSystem, errorReporter, Options,
                       DafnyMain.StandardLibraryUri(Options), Project.StartingToken, asLibrary)) {
        result.Add(file);
      }
    }

    if (DecreasesOrders.LoadsOrdersLibrary(Options)) {
      await foreach (var file in DafnyFile.CreateAndValidate(fileSystem, errorReporter, Options,
                       DafnyMain.StandardLibrariesOrdersDooUri, Project.StartingToken, !Options.Get(CommonOptionBag.TranslateStandardLibrary))) {
        result.Add(file);
      }
    }

    var libraryPaths = CommonOptionBag.SplitOptionValueIntoFiles(Options.GetOrOptionDefault(CommonOptionBag.Libraries).Select(f => f.FullName));
    foreach (var library in libraryPaths) {
      await foreach (var file in DafnyFile.CreateAndValidate(fileSystem, errorReporter, Options, new Uri(library), Project.StartingToken, true)) {
        result.Add(file);
      }
    }

    if (Project.UsesProjectFile) {
      var projectDirectory = Path.GetDirectoryName(Project.Uri.LocalPath)!;
      var includedRootsMessage = string.Join("\n", includedFiles.Select(dafnyFile => Path.GetRelativePath(projectDirectory, dafnyFile.Uri.LocalPath)));
      if (includedRootsMessage == "") {
        includedRootsMessage = "none";
      }
      errorReporter.Info(MessageSource.Project, Project.StartingToken, "Files included by project are:" + Environment.NewLine + includedRootsMessage);
    }

    // Allow specifying the same file twice on the CLI
    var distinctResults = result.DistinctBy(d => d.Uri).ToList();

    if (profile != null) {
      profile.Span("roots", profileStart!.Value, new Dictionary<string, object?> {
        ["version"] = Input.Version,
        ["files"] = distinctResults.Select(f => new Dictionary<string, object?> {
          ["uri"] = f.Uri.ToString(),
          ["notVerified"] = f.ShouldNotVerify,
          ["bytes"] = f.Uri.IsFile && File.Exists(f.Uri.LocalPath) ? new FileInfo(f.Uri.LocalPath).Length : null
        }).ToList()
      });
    }

    updates.OnNext(new DeterminedRootFiles(Project, distinctResults));
    return distinctResults;
  }

  private async Task<Program?> ParseAsync() {
    await RootFiles;
    if (HasErrors) {
      return null;
    }

    var profileStart = profile?.Begin();
    var parseResult = await documentLoader.ParseAsync(this, cancellationSource.Token);
    if (profile != null) {
      profile.Span("parse", profileStart!.Value, new Dictionary<string, object?> { ["version"] = Input.Version });
      profileStart = profile.Begin();
    }
    if (Options.Get(CommonOptionBag.CheckSourceLocationConsistency)) {
      CheckSourceLocationConsistency(null, parseResult.Program);
    }

    transformedProgram = parseResult.Program;
    transformedProgram.HasParseErrors = HasErrors;

    var cloner = new Cloner(true);
    programAfterParsing = new Program(cloner, transformedProgram);
    if (profile != null) {
      profile.Span("parse.clone", profileStart!.Value, new Dictionary<string, object?> { ["version"] = Input.Version });
      profile.HeapPoint("parsed");
    }

    updates.OnNext(new FinishedParsing(parseResult with { Program = programAfterParsing }));
    logger.LogDebug(
      $"Passed parsedCompilation to documentUpdates.OnNext, resolving ParsedCompilation task for version {Input.Version}.");
    if (Input.OneShot) {
      // Only formatting and the IDE read the parsed program after FinishedParsing; a one-shot run has
      // neither, so the clone, about a whole AST, need not live while the program is resolved and
      // verified.  It is still made, so that the run is otherwise the same.
      programAfterParsing = null;
      return null;
    }
    return programAfterParsing;
  }

  private void CheckSourceLocationConsistency(INode? container, INode node) {
    var nodeRange = node.EntireRange;
    if (container != null) {
      var containerRange = container.EntireRange;
      if (nodeRange.Uri != null) {
        var contained = containerRange.StartToken.LessThanOrEquals(nodeRange.StartToken) &&
                        nodeRange.EndToken.LessThanOrEquals(containerRange.EndToken);
        if (!contained) {
          throw new Exception(
            $"Range of parent node ({container}) did not contain range of child node ({node}):\n" +
            $"    {containerRange} does not contain {nodeRange}");
        }
      }
    }

    foreach (var child in node.PreResolveChildren) {
      CheckSourceLocationConsistency(node.Origin.Uri == null ? container : node, child);
    }
  }

  private async Task<ResolutionResult?> ResolveAsync() {
    await ParsedProgram;
    if (transformedProgram == null) {
      return null;
    }
    var profileStart = profile?.Begin();
    var resolution = await documentLoader.ResolveAsync(this, transformedProgram!, cancellationSource.Token);
    if (profile != null) {
      profile.Span("resolve", profileStart!.Value, new Dictionary<string, object?> {
        ["version"] = Input.Version,
        ["typeSystemRefresh"] = Options.Get(CommonOptionBag.TypeSystemRefresh),
        ["hasErrors"] = resolution?.HasErrors,
        ["verifiableSymbols"] = resolution?.CanVerifies?.Values.Sum(t => t.Count())
      });
      profile.HeapPoint("resolved");
    }
    if (resolution == null) {
      return null;
    }

    updates.OnNext(new FinishedResolution(resolution));
    staticDiagnosticsSubscription.Dispose();
    logger.LogDebug($"Passed resolvedCompilation to documentUpdates.OnNext, resolving ResolvedCompilation task for version {Input.Version}.");
    return resolution;
  }

  /// <summary>
  /// The ICanVerify that a verification task was translated from.
  /// </summary>
  public static ICanVerify GetCanVerify(IVerificationWork task) {
    return task.Source.CanVerify ?? throw new InvalidOperationException("Verification work has no source owner");
  }

  public static string GetTaskName(IVerificationWork task) {
    var prefix = task.Source.Id.Scope + task.Source.Id.Part;

    // Refining declarations get the token of what they're refining, so to distinguish them we need to
    // add the refining module name to the prefix.
    if (task.Source.ScopeOrigin is RefinementOrigin refinementToken) {
      prefix += "." + refinementToken.InheritingModule.Name;
    }

    return prefix;
  }

  // When verifying a symbol, a ticket must be acquired before the SMT part of verification may start.
  private readonly AsyncQueue<Unit> verificationTickets = new();
  private readonly ConcurrentDictionary<ModuleDefinition, AsyncQueue<Unit>> moduleVerificationTickets = new();

  private AsyncQueue<Unit> VerificationTickets(ModuleDefinition module) {
    if (!Options.Get(CommonOptionBag.ReadyModuleVerification) || !Options.RestartProverPerVC) {
      return verificationTickets;
    }
    return moduleVerificationTickets.GetOrAdd(module, _ => {
      var tickets = new AsyncQueue<Unit>();
      tickets.Enqueue(Unit.Default);
      return tickets;
    });
  }
  public async Task<bool> VerifyLocation(FilePosition verifiableLocation, Func<IVerificationWork, bool>? taskFilter = null,
    int? randomSeed = null,
    bool onlyPrepareVerificationForGutterTests = false) {
    cancellationSource.Token.ThrowIfCancellationRequested();

    var resolution = await Resolution;
    if (resolution == null || resolution.HasErrors) {
      return false;
    }

    var canVerifies = GetCanVerify(verifiableLocation, resolution);

    var result = false;
    foreach (var canVerify in canVerifies) {
      result |= await VerifyCanVerify(canVerify, taskFilter ?? (_ => true), randomSeed, onlyPrepareVerificationForGutterTests);
    }

    return result;
  }

  private static IEnumerable<ICanVerify> GetCanVerify(
    FilePosition verifiableLocation,
    ResolutionResult resolution) {
    if (resolution.CanVerifies?.TryGetValue(verifiableLocation.Uri, out var canVerifyForUri) == true) {
      var canVerifies = canVerifyForUri.Query(verifiableLocation.Position.ToDafnyPosition());
      return canVerifies;
    }

    return [];
  }

  public async Task<bool> VerifyCanVerify(ICanVerify canVerify, Func<IVerificationWork, bool> taskFilter,
    int? randomSeed = 0,
    bool onlyPrepareVerificationForGutterTests = false) {

    var resolution = await Resolution;
    if (resolution == null) {
      return false;
    }

    var containingModule = canVerify.ContainingModule;
    if (!containingModule.ShouldVerify(resolution.ResolvedProgram.Compilation)) {
      return false;
    }

    if (!onlyPrepareVerificationForGutterTests && (randomSeed == null && !verifyingOrVerifiedSymbols.TryAdd(canVerify, Unit.Default))) {
      return false;
    }

    updates.OnNext(new ScheduledVerification(canVerify));

    if (onlyPrepareVerificationForGutterTests) {
      await VerifyUnverifiedSymbol(onlyPrepareVerificationForGutterTests, canVerify, resolution, taskFilter, randomSeed);
      return true;
    }

    _ = VerifyUnverifiedSymbol(onlyPrepareVerificationForGutterTests, canVerify, resolution, taskFilter, randomSeed);
    return true;
  }

  private async Task VerifyUnverifiedSymbol(bool onlyPrepareVerificationForGutterTests, ICanVerify canVerify,
    ResolutionResult resolution, Func<IVerificationWork, bool> taskFilter, int? randomSeed) {
    var tickets = VerificationTickets(canVerify.ContainingModule);
    try {

      var ticket = tickets.Dequeue();
      var containingModule = canVerify.ContainingModule;

      var tasksForModule = await translatedModules.GetOrAdd(containingModule, async () => {
        var result = await verifier.GetVerificationTasksAsync(
          createPreparationRequest(resolution, containingModule), resolution, containingModule,
          cancellationSource.Token);

        moduleProofDependencies[containingModule] = result.ProofDependencies;
        var work = result.Preparation.GetWorkOrThrow();
        var manifest = VerificationWorkManifest.Check(containingModule, work);
        moduleWork[containingModule] = manifest;
        updates.OnNext(new ModuleVerificationWorkIdentified(manifest));
        return work.GroupBy(GetCanVerify).ToDictionary(
          g => g.Key,
          // A copy from a refinement base is scheduled only for the checks its module must make itself;
          // its other tasks assert nothing new.
          g => (IReadOnlyList<IVerificationWork>)g.Where(t =>
            !g.Key.Origin.IsCopy || t.Source.IsReverifiedInheritedCheck).ToList());
      });

      // For updated to be reliable, tasksPerVerifiable must be Lazy
      var updated = false;
      var tasks = tasksPerVerifiable.GetOrAdd(canVerify, () => {
        var result =
          tasksForModule.GetValueOrDefault(canVerify) ??
          new List<IVerificationWork>(0);

        updated = true;
        return result;
      });
      // Portable Boogie reports need native preparation for a different seed. Other backend
      // work keeps its own FromSeed implementation and need not carry Boogie task evidence.
      if (randomSeed != null && tasks.Any(task => task.Payload is BoogieVerificationTask nativeTask &&
          !Caching.VerificationTaskFacts.HasSplit(nativeTask.NativeTask))) {
        var native = await verifier.GetVerificationTasksAsync(createPreparationRequest(resolution, containingModule) with {
          RequiresNativeTasks = true, AcceptsCachedIdeReports = false
        }, resolution, containingModule, cancellationSource.Token);
        moduleProofDependencies[containingModule] = native.ProofDependencies;
        tasks = native.Preparation.GetWorkOrThrow().Where(task => GetCanVerify(task) == canVerify &&
          (!canVerify.Origin.IsCopy || task.Source.IsReverifiedInheritedCheck)).ToList();
      }
      if (updated || randomSeed != null) {
        updates.OnNext(new CanVerifyPartsIdentified(canVerify, tasks));
      }

      // Preserve call order globally by default, or within each module with ready-module verification.
      await ticket;

      if (!onlyPrepareVerificationForGutterTests) {
        var groups = GroupOverlappingRanges(tasks).
          OrderBy(g => g.Group.StartToken);
        foreach (var tokenTasks in groups) {
          var functions = tokenTasks.Tasks.SelectMany(t => t.HiddenFunctions).Distinct().OrderBy(f => f.Origin.Center);
          var hiddenFunctions = string.Join(", ", functions.Select(f => f.FullDafnyName));
          if (!string.IsNullOrEmpty(hiddenFunctions)) {
            Reporter.Info(MessageSource.Verifier,
              new SourceOrigin(tokenTasks.Group.StartToken, tokenTasks.Group.EndToken),
              $"hidden functions: {hiddenFunctions}");
          }
        }

        var selected = tasks.Where(taskFilter).Select(task => {
          var seeded = randomSeed == null ? task : task.FromSeed(randomSeed.Value);
          if (seeded.Source.Id != task.Source.Id || !ReferenceEquals(seeded.Source.CanVerify, task.Source.CanVerify)) {
            throw new InvalidOperationException("Seeded verification work changed its source identity");
          }
          return seeded;
        }).ToList();
        var run = moduleWork[containingModule].StartRun(canVerify, selected);
        updates.OnNext(new VerificationRunStarted(run));
        foreach (var task in run.Work) {
          VerifyTask(canVerify, task, run);
        }
      }

    } catch (OperationCanceledException) {
      throw;
    } catch (Exception error) {
      HandleException(error);
    } finally {
      tickets.Enqueue(Unit.Default);
    }
  }


  public static IEnumerable<(TokenRange Group, List<IVerificationWork> Tasks)> GroupOverlappingRanges(IReadOnlyList<IVerificationWork> ranges) {
    if (!ranges.Any()) {
      return [];
    }
    var sortedTasks = ranges.OrderBy(r =>
      r.Source.Origin.ReportingRange.StartToken).ToList();
    var groups = new List<(TokenRange Group, List<IVerificationWork> Tasks)>();
    var currentGroup = new List<IVerificationWork> { sortedTasks[0] };
    var currentGroupRange = currentGroup[0].Source.Origin.ReportingRange;

    for (int i = 1; i < sortedTasks.Count; i++) {
      var currentTask = sortedTasks[i];
      var currentTaskRange = currentTask.Source.Origin.ReportingRange;
      bool overlapsWithGroup = currentGroupRange.Intersects(currentTaskRange);

      if (overlapsWithGroup) {
        if (currentTaskRange.EndToken!.pos > currentGroupRange.EndToken!.pos) {
          currentGroupRange = new TokenRange(currentGroupRange.StartToken!, currentTaskRange.EndToken);
        }
        currentGroup.Add(currentTask);
      } else {
        groups.Add((currentGroupRange, currentGroup));
        currentGroup = [currentTask];
        currentGroupRange = currentTaskRange;
      }
    }

    groups.Add((currentGroupRange, currentGroup)); // Add the last group
    return groups;
  }

  private void VerifyTask(ICanVerify canVerify, IVerificationWork task, VerificationRun run) {
    var failed = 0;
    // A work item fails at most once and then never closes. A requested cancellation that closed the
    // work before a result is recorded as cancelled, not reported as an error.
    void Fail(Exception error) {
      if (Interlocked.Exchange(ref failed, 1) != 0) {
        return;
      }
      run.Fail(task, error);
      if (error is VerificationWorkCancelledException) {
        logger.LogDebug($"Verification work for {task.Source.Origin.OriginToString(Options)} was cancelled");
        return;
      }
      updates.OnNext(new VerificationException(canVerify, task, error) { Run = run });
      if (error is not OperationCanceledException) {
        logger.LogError(error, "Caught error in verification work.");
      }
    }
    try {
      profile?.TaskSubmitted(task);
      var statusUpdates = task.TryRunForScheduling();
      if (statusUpdates == null) {
        if (task.CacheStatus is VerificationWorkCompleted completedCache) {
          profile?.TaskStatus(PipelineProfile.ModuleName(canVerify.ContainingModule), canVerify.FullDafnyName, task, completedCache, true);
          HandleStatusUpdate(canVerify, task, completedCache, run);
          run.Close(task, VerificationCompletionKind.CachedResult);
        }

        return;
      }

      statusUpdates.Subscribe(
        update => {
          try {
            profile?.TaskStatus(PipelineProfile.ModuleName(canVerify.ContainingModule), canVerify.FullDafnyName, task, update, false);
            HandleStatusUpdate(canVerify, task, update, run);
          } catch (Exception e) {
            Fail(e);
          }
        },
        e => {
          Fail(e);
        },
        () => {
          if (Volatile.Read(ref failed) != 0) {
            return;
          }
          try {
            run.Close(task, VerificationCompletionKind.StreamClosed);
          } catch (Exception error) {
            Fail(error);
          }
        }
      );
    } catch (Exception error) {
      Fail(error);
    }
  }

  public async Task Cancel(FilePosition filePosition) {
    var resolution = await Resolution;
    if (resolution == null) {
      return;
    }

    var canVerifies = GetCanVerify(filePosition, resolution);
    foreach (var canVerify in canVerifies) {
      var implementations = tasksPerVerifiable.TryGetValue(canVerify, out var implementationsPerName)
        ? implementationsPerName! : Enumerable.Empty<IVerificationWork>();
      foreach (var view in implementations) {
        view.Cancel();
      }
      verifyingOrVerifiedSymbols.TryRemove(canVerify, out _);
    }
  }

  private void HandleStatusUpdate(ICanVerify canVerify, IVerificationWork verificationTask, VerificationWorkStatus status, VerificationRun run) {
    if (status is VerificationWorkCompleted completed) {
      run.Complete(verificationTask, completed.Result);
    }
    var tokenString = verificationTask.Source.Origin.OriginToString(Options);
    logger.LogDebug($"Received verification status {status} for {tokenString}, version {Input.Version}");

    updates.OnNext(new VerificationUpdate(moduleProofDependencies[canVerify.ContainingModule], canVerify,
      verificationTask,
      status) { Run = run });
  }

  public void CancelPendingUpdates() {
    cancellationSource.Cancel();
    foreach (var (_, tasks) in tasksPerVerifiable) {
      foreach (var task in tasks) {
        task.Cancel();
      }
    }
  }

  public async Task<TextEditContainer?> GetTextEditToFormatCode(Uri uri) {
    if (Input.OneShot) {
      throw new InvalidOperationException("A one-shot compilation does not keep the parsed program that formatting reads");
    }
    var program = await ParsedProgram;
    if (program == null) {
      return null;
    }

    if (program.HasParseErrors) {
      return null;
    }

    var firstToken = program.GetFirstTokenForUri(uri);
    if (firstToken == null) {
      return null;
    }

    // Make sure that we capture the legacy include tokens
    while (firstToken.Prev is { line: >= 1, Filepath: var filePath } && filePath == firstToken.Filepath) {
      firstToken = firstToken.Prev;
    }
    var result = Formatting.__default.ReindentProgramFromFirstToken(firstToken,
      IndentationFormatter.ForProgram(program, firstToken.Uri));

    var lastToken = firstToken;
    while (lastToken.Next != null) {
      lastToken = lastToken.Next;
    }
    // TODO: end position doesn't take into account trailing trivia: https://github.com/dafny-lang/dafny/issues/3415
    return new TextEditContainer([
      new() { NewText = result, Range = new Range(new Position(0, 0), lastToken.GetLspPosition()) }
    ]);

  }

  public void Dispose() {
    if (disposed) {
      return;
    }

    disposed = true;
    CancelPendingUpdates();
  }

  public static List<DafnyDiagnostic> GetDiagnosticsFromResult(DafnyOptions options, Uri uri, ICanVerify canVerify,
    IVerificationTask task, VerificationRunResult result) {
    var errorReporter = new ObservableErrorReporter(options, uri);
    List<DafnyDiagnostic> diagnostics = [];
    errorReporter.Updates.Subscribe(d => diagnostics.Add(d.Diagnostic));

    ReportDiagnosticsInResult(options, canVerify.NavigationRange.StartToken.val, BoogieGenerator.ToDafnyToken(task.Token),
      Caching.VerificationTaskFacts.TimeLimit(task, options), result, errorReporter, task);

    return diagnostics.OrderBy(d => d.Range.StartToken.GetLspPosition()).ToList();
  }

  public static void ReportDiagnosticsInResult(DafnyOptions options, string name, IOrigin token,
    uint timeLimit,
    VerificationRunResult result,
    ErrorReporter errorReporter, IVerificationTask? task = null, bool includeModels = true) {
    if (Caching.VerificationTaskFacts.FailureDiagnostics(task) is { } cached) {
      foreach (var diagnostic in cached) { errorReporter.MessageCore(diagnostic); }
      return;
    }
    var outcome = GetOutcome(result.Outcome);
    result.CounterExamples.Sort(new CounterexampleComparer());
    foreach (var counterExample in result.CounterExamples) {
      var description = counterExample.FailingAssert.Description as ProofObligationDescription;
      var dafnyDiagnostic = description?.GetDiagnostic(
        BoogieGenerator.ToDafnyToken(counterExample.FailingAssert.tok).ReportingRange);
      if (options.Get(CommonOptionBag.JsonOutput) && dafnyDiagnostic != null) {
        errorReporter.MessageCore(dafnyDiagnostic);
      } else {
        var errorInformation = counterExample.CreateErrorInformation(outcome, options.ForceBplErrors);
        if (options.ShowProofObligationExpressions) {
          AddAssertedExprToCounterExampleErrorInfo(options, counterExample, errorInformation);
        }
        var dafnyCounterExampleModel = options.ExtractCounterexample && includeModels ? new DafnyModel(counterExample.Model, options) : null;
        errorReporter.ReportBoogieError(errorInformation, dafnyCounterExampleModel);
      }
    }

    var outcomeError = ReportOutcome(options, outcome, name, token, timeLimit, result.CounterExamples);
    if (outcomeError != null) {
      errorReporter.ReportBoogieError(outcomeError, null, false);
    }
  }

  private static ErrorInformation? ReportOutcome(DafnyOptions options,
      VcOutcome vcOutcome, string name,
      IToken token, uint timeLimit, List<Counterexample> errors) {
    ErrorInformation? errorInfo = null;

    switch (vcOutcome) {
      case VcOutcome.Correct:
        break;
      case VcOutcome.Errors:
      case VcOutcome.TimedOut: {
          if (vcOutcome != VcOutcome.TimedOut &&
              (!errors.Any(e => e.IsAuxiliaryCexForDiagnosingTimeouts))) {
            break;
          }

          string msg = string.Format("Verification of '{1}' timed out after {0} seconds. (the limit can be increased using --verification-time-limit)", timeLimit, name);
          errorInfo = ErrorInformation.Create(new SourceOrigin(BoogieGenerator.ToDafnyToken(token).ReportingRange), msg);

          //  Report timed out assertions as auxiliary info.
          var comparer = new CounterexampleComparer();
          var timedOutAssertions = errors.Where(e => e.IsAuxiliaryCexForDiagnosingTimeouts).Distinct(comparer)
            .OrderBy(x => x, comparer).ToList();
          if (0 < timedOutAssertions.Count) {
            errorInfo!.Msg += $" with {timedOutAssertions.Count} check(s) that timed out individually";
          }

          foreach (Counterexample error in timedOutAssertions) {
            IToken tok;
            string auxMsg = null!;
            switch (error) {
              case CallCounterexample callCounterexample:
                tok = callCounterexample.FailingCall.tok;
                auxMsg = callCounterexample.FailingCall.Description.FailureDescription;
                break;
              case ReturnCounterexample returnCounterexample:
                tok = returnCounterexample.FailingReturn.tok;
                auxMsg = returnCounterexample.FailingReturn.Description.FailureDescription;
                break;
              case AssertCounterexample assertError: {
                  tok = assertError.FailingAssert.tok;
                  if (!(assertError.FailingAssert.ErrorMessage == null ||
                        ((ExecutionEngineOptions)options).ForceBplErrors)) {
                    auxMsg = assertError.FailingAssert.ErrorMessage;
                  }

                  auxMsg ??= assertError.FailingAssert.Description.FailureDescription;
                  break;
                }
              default: throw new Exception();
            }

            errorInfo.AddAuxInfo(tok, auxMsg, "Unverified check due to timeout");
          }

          break;
        }
      case VcOutcome.OutOfResource: {
          var dafnyToken = BoogieGenerator.ToDafnyToken(token);
          string msg = "Verification out of resource (" + name + ")";
          errorInfo = ErrorInformation.Create(dafnyToken.ReportingRange.StartToken, msg);
        }
        break;
      case VcOutcome.OutOfMemory: {
          string msg = "Verification out of memory (" + name + ")";
          errorInfo = ErrorInformation.Create(token, msg);
        }
        break;
      case VcOutcome.SolverException: {
          string msg = "Verification encountered solver exception (" + name + ")";
          errorInfo = ErrorInformation.Create(token, msg);
        }
        break;

      case VcOutcome.Inconclusive: {
          string msg = "Verification inconclusive (" + name + ")";
          errorInfo = ErrorInformation.Create(token, msg);
        }
        break;
    }

    return errorInfo;
  }

  private static void AddAssertedExprToCounterExampleErrorInfo(
    DafnyOptions options, Counterexample counterExample, ErrorInformation errorInformation) {
    Boogie.ProofObligationDescription? boogieProofObligationDesc = null;
    switch (errorInformation.Kind) {
      case ErrorKind.Assertion:
        boogieProofObligationDesc = ((AssertCounterexample)counterExample).FailingAssert.Description;
        break;
      case ErrorKind.Precondition:
        boogieProofObligationDesc = ((CallCounterexample)counterExample).FailingCall.Description;
        break;
      case ErrorKind.Postcondition:
        boogieProofObligationDesc = ((ReturnCounterexample)counterExample).FailingReturn.Description;
        break;
      case ErrorKind.InvariantEntry:
      case ErrorKind.InvariantMaintainance:
        AssertCmd failingAssert = ((AssertCounterexample)counterExample).FailingAssert;
        if (failingAssert is LoopInitAssertCmd loopInitAssertCmd) {
          boogieProofObligationDesc = loopInitAssertCmd.originalAssert.Description;
        } else if (failingAssert is LoopInvMaintainedAssertCmd maintainedAssertCmd) {
          boogieProofObligationDesc = maintainedAssertCmd.originalAssert.Description;
        }
        break;
      default:
        throw new ArgumentOutOfRangeException($"Unexpected ErrorKind: {errorInformation.Kind}");
    }
    AddAssertedExprToErrorInfo(options, boogieProofObligationDesc, errorInformation);
  }

  /// <summary>
  /// Adds the asserted expression of a failed proof obligation, as the native reporting does for a
  /// counterexample. Shared with backends that report failures without a Boogie counterexample.
  /// </summary>
  public static void AddAssertedExprToErrorInfo(DafnyOptions options,
    Boogie.ProofObligationDescription? boogieProofObligationDesc, ErrorInformation errorInformation) {
    if (boogieProofObligationDesc is ProofObligationDescription dafnyProofObligationDesc) {
      var expr = dafnyProofObligationDesc.GetAssertedExpr(options);
      string? msg = null;
      if (expr != null) {
        msg = expr.ToString();
      }

      var extra = dafnyProofObligationDesc.GetExtraExplanation();
      if (extra != null) {
        msg = (msg ?? "") + extra;
      }

      if (msg != null) {
        errorInformation.AddAuxInfo(errorInformation.Tok, msg,
          ErrorReporterExtensions.AssertedExprCategory);
      }
    }
  }

  public static VcOutcome GetOutcome(SolverOutcome outcome) {
    switch (outcome) {
      case SolverOutcome.Valid:
        return VcOutcome.Correct;
      case SolverOutcome.Invalid:
        return VcOutcome.Errors;
      case SolverOutcome.TimeOut:
        return VcOutcome.TimedOut;
      case SolverOutcome.OutOfMemory:
        return VcOutcome.OutOfMemory;
      case SolverOutcome.OutOfResource:
        return VcOutcome.OutOfResource;
      case SolverOutcome.Undetermined:
        return VcOutcome.Inconclusive;
      case SolverOutcome.Bounded:
        return VcOutcome.Correct;
      default:
        throw new ArgumentOutOfRangeException(nameof(outcome), outcome, null);
    }
  }

  /// <summary>Cancels the verification tasks scheduled for one symbol.</summary>
  public void CancelCanVerify(ICanVerify canVerify) {
    if (tasksPerVerifiable.TryGetValue(canVerify, out var tasks)) {
      foreach (var task in tasks) {
        task.Cancel();
      }
    }
  }

  /// <summary>
  /// Forgets the module's translation, after its symbols are reported.  Its Boogie programs will not
  /// be verified again (a later request translates the module again), so the idle solver checkers
  /// last set up for them forget them too; otherwise each keeps its last program, and that program's
  /// prover context, alive until it is set up for another (issue 241, F4 change 3).  That sends the
  /// solvers nothing and changes nothing they receive.
  /// </summary>
  public void ClearModuleCache(ModuleDefinition moduleDefinition) {
    translatedModules.TryGetValue(moduleDefinition, out var translation);
    translatedModules.Remove(moduleDefinition);
    moduleProofDependencies.TryRemove(moduleDefinition, out _);
    moduleWork.TryRemove(moduleDefinition, out _);
    moduleVerificationTickets.TryRemove(moduleDefinition, out _);
    if (translation is { IsCompletedSuccessfully: true }) {
      ReleaseBoogiePrograms(translation.Result.Values.SelectMany(tasks => tasks));
    }
  }

  /// <summary>
  /// For --release-verified-modules: drops the bodies of the module's methods, lemmas, constructors
  /// and iterators once the module is verified and reported.  Translating another module reads only
  /// their signatures and specifications, so nothing reads the bodies again; a read that does throws
  /// (see <see cref="MethodOrConstructor.ReleaseBody"/>) rather than see a body that is gone.  Returns
  /// the number of bodies released.
  /// </summary>
  public int ReleaseModuleBodies(ModuleDefinition moduleDefinition) {
    var released = 0;
    foreach (var decl in moduleDefinition.TopLevelDecls) {
      if (decl is IteratorDecl iterator) {
        iterator.ReleaseBody();
        released++;
      }
      if (decl is TopLevelDeclWithMembers withMembers) {
        // The translation of every module visits each member for {:only} assertions; a body that
        // holds one is kept, so that the visit of the member without its body finds the same ones.
        foreach (var member in withMembers.Members.OfType<MethodOrConstructor>()) {
          if (member.Body == null || !HoldsAssertOnly(member.Body)) {
            member.ReleaseBody();
            released++;
          }
        }
      }
    }
    Interlocked.Add(ref releasedBodies, released);
    profile?.Point("release", new Dictionary<string, object?> {
      ["module"] = PipelineProfile.ModuleName(moduleDefinition),
      ["bodies"] = released
    });
    return released;
  }

  private static bool HoldsAssertOnly(Node body) {
    var holds = false;
    body.Visit(node => {
      holds |= node is AssertStmt assertStmt && assertStmt.HasAssertOnlyAttribute(out _);
      return !holds;
    });
    return holds;
  }

  /// <summary>The number of bodies released by <see cref="ReleaseModuleBodies"/>, for tests.</summary>
  public int ReleasedBodies => releasedBodies;
  private int releasedBodies;

  /// <summary>The number of solver checkers released by <see cref="ClearModuleCache"/>, for tests.</summary>
  public int ReleasedCheckers => releasedCheckers;
  private int releasedCheckers;

  private void ReleaseBoogiePrograms(IEnumerable<IVerificationWork> work) {
    if (releaseWork != null) {
      Interlocked.Add(ref releasedCheckers, releaseWork(work));
    }
  }

  public void ClearCanVerifyCache(ICanVerify canVerify, bool allowRepeat = false) {
    tasksPerVerifiable.Remove(canVerify);
    if (allowRepeat) {
      // Called only after this symbol's tasks have finished. A later batch request
      // must schedule fresh tasks, including for an overlapping or duplicate filter.
      verifyingOrVerifiedSymbols.TryRemove(canVerify, out _);
    }
  }
}
