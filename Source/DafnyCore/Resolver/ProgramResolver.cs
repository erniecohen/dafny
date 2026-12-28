using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Globalization;
using System.Linq;
using System.Runtime.ExceptionServices;
using System.Threading;
using System.Threading.Tasks;
using Microsoft.Dafny.Compilers;

namespace Microsoft.Dafny;

public class ProgramResolver {
  internal Action<ModuleDecl> ResolutionWorkerStarting { get; set; }
  public Program Program { get; }

  private readonly Dictionary<TopLevelDeclWithMembers, Dictionary<string, MemberDecl>> classMembers = new();

  protected readonly Graph<ModuleDecl> dependencies = new();

  /// <summary>
  /// What each edge of "dependencies" stands for.  Where two edges join the same two declarations, the
  /// larger kind is kept.  Read only under --recursive-modules.
  /// </summary>
  private readonly Dictionary<(ModuleDecl From, ModuleDecl To), ModuleDependencyKind> dependencyKinds = new();

  /// <summary>
  /// The recursive module group of each declaration that is in one (--recursive-modules).  The first module
  /// of a group, its leader, is resolved in place of the group: its worker resolves all the members together.
  /// </summary>
  private readonly Dictionary<ModuleDecl, RecursiveModuleGroup> groupOf = new();

  private bool InGroupOf(ModuleDecl declaration, ModuleDecl other) {
    return groupOf.TryGetValue(declaration, out var group) && groupOf.TryGetValue(other, out var otherGroup) && group == otherGroup;
  }

  /// <summary>
  /// The declarations that must be resolved before "declaration".  For a declaration of a recursive module
  /// group, those are the ones that any declaration of the group depends on outside the group and, unless
  /// the declaration is the leader, the leader.
  /// </summary>
  private IEnumerable<ModuleDecl> Prerequisites(ModuleDecl declaration) {
    if (!groupOf.TryGetValue(declaration, out var group)) {
      return dependencies.FindVertex(declaration).Successors.Select(v => v.N);
    }
    var external = group.Declarations.SelectMany(d => dependencies.FindVertex(d).Successors.Select(v => v.N))
      .Where(d => !InGroupOf(d, declaration));
    return ReferenceEquals(declaration, group.Members[0]) ? external : external.Append(group.Members[0]);
  }

  private void AddDependency(ModuleDecl from, ModuleDecl to, ModuleDependencyKind kind) {
    dependencies.AddEdge(from, to);
    if (!dependencyKinds.TryGetValue((from, to), out var previous) || previous < kind) {
      dependencyKinds[(from, to)] = kind;
    }
  }
  public DafnyOptions Options => Program.Options;
  public SystemModuleManager SystemModuleManager => Program.SystemModuleManager;
  public ErrorReporter Reporter => Program.Reporter;

  public ProgramResolver(Program program) {
    Program = program;
  }

  public Dictionary<string, MemberDecl> GetClassMembers(TopLevelDeclWithMembers key) {
    return classMembers.GetValueOrDefault(key);
  }

  protected void ResetCardinalityValidationReceipt() {
    Program.CardinalityValidationReceipt = null;
  }

  public virtual Task Resolve(CancellationToken cancellationToken) {
    ResetCardinalityValidationReceipt();
    cancellationToken.ThrowIfCancellationRequested();
    Type.ResetScopes();

    Type.EnableScopes();
    var profile = PipelineProfile.For(Options);
    var profileStart = profile?.BeginThread();
    // For the formatter, we ensure we take snapshots of the PrefixNamedModules and topleveldecls
    Program.DefaultModuleDef.PreResolveSnapshotForFormatter();

    // Changing modules at this stage without changing their CloneId doesn't break resolution caching,
    // because ResolvedPrefixNamedModules end up in the dependencies of a module so they change its hash anyways
    Program.DefaultModuleDef.ProcessPrefixNamedModules();

    var startingErrorCount = Reporter.ErrorCount;
    if (profile != null) {
      profile.FrontEnd("resolve.prefixNamed", profileStart!.Value);
      profileStart = profile.BeginThread();
    }
    if (!MemberInvariantChecks.Check(Program, Reporter) || !RecursiveModuleGroups.CheckOptions(Program, Reporter)) {
      return Task.CompletedTask;
    }
    ComputeModuleDependencyGraph(Program, out var moduleDeclarationPointers);

    if (Reporter.ErrorCount != startingErrorCount) {
      return Task.CompletedTask;
    }

    // A component of more than one declaration is a recursive module group.  Its leader comes first, and
    // every declaration of the group has the same height.
    var sortedDecls = dependencies.TopologicallySortedComponents().SelectMany(representative =>
      groupOf.TryGetValue(representative, out var group)
        ? group.Declarations.OrderBy(d => ReferenceEquals(d, group.Members[0]) ? 0 : 1)
        : Enumerable.Repeat(representative, 1)).ToList();
    Program.ModuleSigs = new();

    foreach (var declaration in sortedDecls) {
      if (groupOf.TryGetValue(declaration, out var group) && !ReferenceEquals(declaration, group.Members[0])) {
        declaration.Height = group.Members[0].Height;
      } else {
        declaration.Height = Prerequisites(declaration).Select(d => d.Height + 1).DefaultIfEmpty(0).Max();
      }
      if (declaration is LiteralModuleDecl literal) { literal.ModuleDef.Height = declaration.Height; }
    }
    if (profile != null) {
      profile.FrontEnd("resolve.bind", profileStart!.Value, new Dictionary<string, object> { ["moduleDecls"] = sortedDecls.Count });
      EmitModuleGraph(profile, sortedDecls);
      profileStart = profile.BeginThread();
    }

    // Initialize intrinsic arrow signatures before resolving the system module or forking builtin
    // catalogs. Creating them in a module worker is too late for the resolved requires/reads calls.
    if (SystemModuleManager.BoundedDecl != null && !SystemModuleManager.ArrowTypeDecls.ContainsKey(2)) {
      SystemModuleManager.CreateArrowTypeDecl(2);
      SystemModuleManager.BoundedArrowAdded = true;
    }
    var systemKey = ModuleResolutionKey.Compute("_System", "", ModuleResolutionKey.DafnyVersion,
      ModuleResolutionKey.Options(Options), []);
    Program.SystemModuleManager = PrepareResolutionSystemModule(systemKey);
    using var systemNames = new ModuleNamingScope("_System");
    var systemClassMembers = ResolveSystemModule(Program);
    foreach (var moduleClassMembers in systemClassMembers) {
      classMembers[moduleClassMembers.Key] = moduleClassMembers.Value;
    }

    var rewriters = RewriterCollection.GetRewriters(Reporter, Program);
    if (profile != null) {
      profile.FrontEnd("resolve.system", profileStart!.Value);
    }

    var compilation = Program.Compilation;
    foreach (var rewriter in rewriters) {
      cancellationToken.ThrowIfCancellationRequested();
      profileStart = profile?.BeginThread();
      rewriter.PreResolve(Program);
      profile?.FrontEnd("resolve.global.preResolve", profileStart!.Value, new Dictionary<string, object> { ["rewriter"] = rewriter.GetType().Name });
    }

    // Local ownership is shared; zero resolves directly without the opt-in scheduler.
    ResolveModuleOutputs(sortedDecls, moduleDeclarationPointers, cancellationToken);

    if (Reporter.ErrorCount != startingErrorCount) {
      return Task.CompletedTask;
    }

    profileStart = profile?.BeginThread();
    Type.DisableScopes();

    InstantiateReplaceableModules(Program);
    if (!Options.Get(CommonOptionBag.LegacyReplacementCycles)) {
      ReplacementDependencyChecker.Check(Program, Reporter);
    }
    ReplacementContractChecker.Check(Program, Reporter);
    CheckDuplicateModuleNames(Program);
    profile?.FrontEnd("resolve.global.replaceable", profileStart!.Value);

    foreach (var rewriter in rewriters) {
      cancellationToken.ThrowIfCancellationRequested();
      profileStart = profile?.BeginThread();
      rewriter.PostResolve(Program);
      profile?.FrontEnd("resolve.global.postResolve", profileStart!.Value, new Dictionary<string, object> { ["rewriter"] = rewriter.GetType().Name });
    }

    // Module cache hits still reach this phase. A downstream implementation can
    // introduce a cardinality cycle without changing any imported module.
    if (Reporter.ErrorCount == 0) {
      cancellationToken.ThrowIfCancellationRequested();
      profileStart = profile?.BeginThread();
      CardinalityValidator.Validate(Program, cancellationToken);
      profile?.FrontEnd("resolve.global.cardinality", profileStart!.Value);
    }
    if (Reporter.ErrorCount == 0) {
      cancellationToken.ThrowIfCancellationRequested();
      profileStart = profile?.BeginThread();
      StoredFunctionChecker.Check(Program, cancellationToken);
      profile?.FrontEnd("resolve.global.storedFunctions", profileStart!.Value);
    }
    return Task.CompletedTask;
  }

  private static string ProfileModuleName(ModuleDecl decl) {
    if (decl is LiteralModuleDecl literal) {
      return PipelineProfile.ModuleName(literal.ModuleDef);
    }
    var enclosing = decl.EnclosingModuleDefinition;
    var prefix = enclosing == null ? "" : PipelineProfile.ModuleName(enclosing) + ".";
    return prefix + decl.Name;
  }

  private static string ProfileModuleKind(ModuleDecl decl) {
    return decl switch {
      LiteralModuleDecl => "module",
      AliasModuleDecl => "import",
      AbstractModuleDecl => "abstractImport",
      ModuleExportDecl => "export",
      _ => decl.GetType().Name
    };
  }

  /// <summary>
  /// The module dependency graph as resolution sees it (imports, refinement, nesting: a parent
  /// depends on its submodules), with the ids of the "resolve.module" events: edge [a, b] means
  /// that a is resolved after, and depends on, b.
  /// </summary>
  private void EmitModuleGraph(PipelineProfile profile, List<ModuleDecl> sortedDecls) {
    var ids = new Dictionary<ModuleDecl, int>();
    for (var i = 0; i < sortedDecls.Count; i++) {
      ids[sortedDecls[i]] = i;
    }
    var edges = new List<int[]>();
    foreach (var vertex in dependencies.GetVertices()) {
      if (!ids.TryGetValue(vertex.N, out var from)) {
        continue;
      }
      foreach (var successor in vertex.Successors) {
        if (ids.TryGetValue(successor.N, out var to)) {
          edges.Add([from, to]);
        }
      }
    }
    edges.Sort((x, y) => x[0] != y[0] ? x[0].CompareTo(y[0]) : x[1].CompareTo(y[1]));
    profile.Point("moduleGraph", new Dictionary<string, object> {
      ["nodes"] = sortedDecls.Select((d, i) => new Dictionary<string, object> {
        ["id"] = i,
        ["module"] = ProfileModuleName(d),
        ["kind"] = ProfileModuleKind(d),
        // A library module (from a .doo file or --library) is not verified; an import or export
        // belongs to the library of the module that declares it.
        ["library"] = d is LiteralModuleDecl l
          ? !l.ModuleDef.ShouldVerify(Program.Compilation)
          : d.EnclosingModuleDefinition is { } enclosing && !enclosing.ShouldVerify(Program.Compilation)
      }).ToList(),
      ["edges"] = edges
    });
  }

  /// <summary>
  /// A dependency-ready queue, with publication to dependents distinct from ordered
  /// publication to the program and its reporter. No height barrier is introduced.
  /// </summary>
  private void ResolveModuleOutputs(List<ModuleDecl> declarations,
    Dictionary<ModuleDecl, Action<ModuleDecl>> pointers, CancellationToken cancellationToken) {
    var indices = declarations.Select((declaration, index) => (declaration, index))
      .ToDictionary(p => p.declaration, p => p.index);
    var prerequisites = declarations.Select(d => Prerequisites(d)
      .Select(v => indices[v]).Distinct().Order().ToArray()).ToArray();
    var groupResults = new Dictionary<ModuleDecl, ModuleResolutionResult>(); // guarded by "gate"
    var groupSnapshots = new Dictionary<ModuleDecl, (string State, string Key)>(); // guarded by "gate"
    var dependents = declarations.Select(_ => new List<int>()).ToArray();
    var remaining = prerequisites.Select(p => p.Length).ToArray();
    var ready = new SortedSet<int>();
    var results = new ModuleResolutionResult[declarations.Count];
    var catalog = SystemModuleManager.ResolutionCatalog ?? new ResolutionBuiltinCatalog(SystemModuleManager);
    var initialBuiltins = new SystemModuleManager(SystemModuleManager);
    var initialMembers = new Dictionary<TopLevelDeclWithMembers, Dictionary<string, MemberDecl>>(classMembers);
    var profile = PipelineProfile.For(Options);
    var namePrefixes = ModuleNamePrefixes.For(declarations.Select(d => d.FullName));
    Program.ResolutionKeys = new();
    Program.ResolutionIdentities = new();
    // Issue 261: each module's own source and options, before any module is resolved (resolution changes what
    // the source printer sees, and where a refinement points).
    var localKeys = new string[declarations.Count];
    var roles = new string[declarations.Count][];
    var pieces = new (Token Start, Token End)[declarations.Count][];
    for (var i = 0; i < declarations.Count; i++) {
      foreach (var dependency in prerequisites[i]) {
        dependents[dependency].Add(i);
      }
      if (remaining[i] == 0) {
        ready.Add(i);
      }
      var declaration = declarations[i];
      if (declaration is LiteralModuleDecl literal) {
        _ = literal.ModuleDef.VisibilityScope;
        // An absent default export has a constant, lazily allocated signature.
        // Initialize it before multiple importers can request the same view.
        _ = literal.AccessibleSignature();
      }
      var source = ModuleSource(declaration);
      var own = OwnSource(declaration);
      localKeys[i] = ModuleResolutionKey.Compute(declaration.FullName, own.Source, ModuleResolutionKey.DafnyVersion, KeyOptions(declaration), []);
      roles[i] = prerequisites[i].Select(j => DependencyRole(declaration, declarations[j])).ToArray();
      // An export set's text is part of its module's source: the module's resolution checks and records it, and its
      // result refers to the export's tokens. The export's own result refers to them as its module's.
      pieces[i] = declaration is ModuleExportDecl ? [] : own.Pieces;
      if (groupOf.TryGetValue(declaration, out var group) && ReferenceEquals(declaration, group.Members[0])) {
        // The leader of a recursive module group stands for the group.
        // Frame every owned declaration and option separately. In particular, source and option
        // separators must not be able to change which member owns an input. The leader's lower
        // prerequisites below are the union for the entire component.
        source = ModuleResolutionKey.Compute("recursive-module-group/v1", "", ModuleResolutionKey.DafnyVersion,
          [], group.Declarations.Select(d => new ModuleResolutionKey.Prerequisite("member", d.FullName,
            ModuleResolutionKey.Compute(d.FullName, ModuleSource(d), ModuleResolutionKey.DafnyVersion,
              KeyOptions(d), []))));
      }
      var key = ModuleResolutionKey.Compute(declaration.FullName, source, ModuleResolutionKey.DafnyVersion,
        KeyOptions(declaration), prerequisites[i].Select(j =>
          new ModuleResolutionKey.Prerequisite(DependencyRole(declaration, declarations[j]),
            declarations[j].FullName, Program.ResolutionKeys[declarations[j]])));
      Program.ResolutionKeys[declaration] = key;
      var identity = ModuleResolutionIdentity.Compute(key, ModuleResolutionIdentity.Context(
        namePrefixes.Prefix(declaration.FullName),
        prerequisites[i].Select(j => new ModuleResolutionIdentity.Prerequisite(DependencyRole(declaration, declarations[j]),
          declarations[j].FullName, Program.ResolutionIdentities[declarations[j]]))));
      Program.ResolutionIdentities[declaration] = identity;
      if (declaration is LiteralModuleDecl module) {
        module.ModuleDef.ResolutionKey = key;
        module.ModuleDef.ResolutionIdentity = identity;
      }
    }

    // Issue 261: the persistent cache replaces the editor hook. Plugins have no snapshot contract.
    var persistent = PersistentResolutionCache.Enabled(Options) && Caching.ArtifactStore.For(Options) is { } store
      ? new PersistentResolutionCache(store, Program, initialBuiltins, catalog, initialMembers, declarations, pieces) : null;

    var gate = new object();
    ExceptionDispatchInfo failure = null;
    var completed = 0;
    using var registration = cancellationToken.Register(() => {
      lock (gate) { Monitor.PulseAll(gate); }
    });

    void RunWorker() {
      try {
        while (true) {
          int index;
          lock (gate) {
            while (ready.Count == 0 && completed != declarations.Count && failure == null && !cancellationToken.IsCancellationRequested) {
              Monitor.Wait(gate);
            }
            cancellationToken.ThrowIfCancellationRequested();
            if (failure != null || completed == declarations.Count) { return; }
            index = ready.Min;
            ready.Remove(index);
          }

          Type.ResetScopes();
          Type.EnableScopes();
          try {
            using var names = new ModuleNamingScope(declarations[index].FullName, namePrefixes);
            var closure = new SortedSet<int>();
            void AddPrerequisites(int current) {
              foreach (var prerequisite in prerequisites[current]) {
                if (closure.Add(prerequisite)) { AddPrerequisites(prerequisite); }
              }
            }
            AddPrerequisites(index);
            SystemModuleManager builtins = null;
            Program workerProgram = null;
            ProgramResolver worker = null;
            // A worker's builtins view, program and resolver; a persistent cache entry that does not apply discards them.
            void CreateWorker() {
              builtins = new SystemModuleManager(initialBuiltins, catalog);
              builtins.Bitwidths.Clear();
              workerProgram = new Program(Program.FullName, Program.DefaultModule, builtins,
                new BatchErrorReporter(Options), Program.Compilation) { ModuleSigs = new() };
              foreach (var file in Program.Files) { workerProgram.Files.Add(file); }
              worker = new ProgramResolver(workerProgram);
              foreach (var member in initialMembers) { worker.classMembers[member.Key] = member.Value; }
              foreach (var prerequisite in closure) {
                var result = results[prerequisite];
                builtins.MergeResolutionView(result.Builtins);
                foreach (var members in result.SystemClassMembers.Concat(result.ClassMembers)) {
                  worker.classMembers[members.Key] = members.Value;
                }
                foreach (var signature in result.Signatures) { workerProgram.ModuleSigs[signature.Key] = signature.Value; }
              }
            }
            CreateWorker();
            var start = profile?.Begin();
            var frontEndStart = profile?.BeginThread();
            ModuleResolutionResult moduleOutput = null;
            bool? cached = null;
            var status = "failed";
            string snapshotState = null;
            string snapshotKey = null;
            var resolverCalls = 0;
            try {
              profile?.ModulePhasesStart();
              ResolutionWorkerStarting?.Invoke(declarations[index]);
              ModuleResolutionResult ResolveOutput() {
                resolverCalls++;
                var resolved = worker.ResolveModuleDeclaration(Program.Compilation,
                  persistent != null ? OwnedExport(declarations[index], prerequisites[index].Select(i => results[i])) : declarations[index]);
                // An import can be unresolved without producing a new local diagnostic.
                // Its resolved fields (and hence Children) are not safe to traverse.
                var invalid = resolved.ErrorReporter.HasErrors ||
                  closure.Any(i => results[i].ErrorReporter.HasErrors ||
                    results[i].Signatures.Keys.Any(m => !m.SuccessfullyResolved)) ||
                  resolved.Signatures.Keys.Any(m => !m.SuccessfullyResolved);
                var translationInputs = new ModuleTranslationInputs(invalid ? null : declarations[index],
                  closure.Select(i => results[i].TranslationInputs));
                translationInputs.Bitwidths.UnionWith(builtins.Bitwidths);
                builtins.RestrictResolutionOutput(translationInputs);
                foreach (var definition in resolved.Signatures.Keys) {
                  translationInputs.ModuleNames.Add(definition.FullName);
                  definition.TranslationInputs = translationInputs;
                  definition.ResolutionKey = Program.ResolutionKeys[declarations[index]];
                  definition.ResolutionIdentity = Program.ResolutionIdentities[declarations[index]];
                }
                var output = resolved with {
                  Key = Program.ResolutionKeys[declarations[index]],
                  Identity = Program.ResolutionIdentities[declarations[index]],
                  Builtins = builtins,
                  SystemClassMembers = worker.classMembers.Where(p => p.Key.EnclosingModuleDefinition.Name == "_System" &&
                      translationInputs.BuiltinNames.Contains(p.Key.Name))
                    .ToDictionary(p => p.Key, p => p.Value),
                  TranslationInputs = translationInputs
                };
                if (output.ResolvedDeclaration is LiteralModuleDecl resolvedModule) {
                  resolvedModule.ModuleDef.TranslationInputs = output.TranslationInputs;
                }
                return output;
              }
              Dictionary<ModuleDecl, ModuleResolutionResult> ResolveGroupOutputs(RecursiveModuleGroup group) {
                resolverCalls++;
                var resolved = RecursiveModuleGroupResolver.Resolve(worker, group, Program.Compilation);
                var invalid = resolved.Values.Any(r => r.ErrorReporter.HasErrors || r.Signatures.Keys.Any(m => !m.SuccessfullyResolved)) ||
                  closure.Any(i => results[i].ErrorReporter.HasErrors ||
                    results[i].Signatures.Keys.Any(m => !m.SuccessfullyResolved));
                // The members are translated with one another's declarations, so they share their inputs.
                var translationInputs = new ModuleTranslationInputs(null, closure.Select(i => results[i].TranslationInputs)
                  .Concat(invalid ? [] : group.Declarations.Select(d => new ModuleTranslationInputs(d, []))));
                translationInputs.Bitwidths.UnionWith(builtins.Bitwidths);
                builtins.RestrictResolutionOutput(translationInputs);
                var signatures = new Dictionary<ModuleDefinition, ModuleSignature>();
                var members = new Dictionary<TopLevelDeclWithMembers, Dictionary<string, MemberDecl>>();
                foreach (var result in group.Declarations.Select(d => resolved[d])) {
                  foreach (var signature in result.Signatures) {
                    signatures[signature.Key] = signature.Value;
                    translationInputs.ModuleNames.Add(signature.Key.FullName);
                    signature.Key.TranslationInputs = translationInputs;
                    signature.Key.ResolutionKey = Program.ResolutionKeys[result.ResolvedDeclaration];
                    signature.Key.ResolutionIdentity = Program.ResolutionIdentities[result.ResolvedDeclaration];
                  }
                  foreach (var pair in result.ClassMembers) { members[pair.Key] = pair.Value; }
                }
                var systemClassMembers = worker.classMembers.Where(p => p.Key.EnclosingModuleDefinition.Name == "_System" &&
                    translationInputs.BuiltinNames.Contains(p.Key.Name))
                  .ToDictionary(p => p.Key, p => p.Value);
                var outputs = new Dictionary<ModuleDecl, ModuleResolutionResult>();
                foreach (var declaration in group.Declarations) {
                  var result = resolved[declaration];
                  if (ReferenceEquals(declaration, group.Members[0])) {
                    // Every other declaration of the group, and so every dependent of the group, has the leader
                    // as a prerequisite; the leader's output gives them the signatures and members of the group.
                    result = new ModuleResolutionResult(declaration, result.ErrorReporter, signatures, members);
                  }
                  outputs[declaration] = result with {
                    Key = Program.ResolutionKeys[declaration],
                    Identity = Program.ResolutionIdentities[declaration],
                    Builtins = builtins,
                    SystemClassMembers = systemClassMembers,
                    TranslationInputs = translationInputs
                  };
                }
                return outputs;
              }
              if (groupOf.TryGetValue(declarations[index], out var group)) {
                // A recursive module group is resolved by the worker of its leader, which is a prerequisite
                // of the other declarations of the group. Its snapshot contains all member outputs, so no
                // sibling can hit independently or publish a different copy of shared group state.
                if (ReferenceEquals(declarations[index], group.Members[0])) {
                  ModuleResolutionResult ResolveGroupRoot() {
                    var outputs = ResolveGroupOutputs(group);
                    return outputs[group.Members[0]] with {
                      GroupOutputs = group.Declarations.Select(d => outputs[d]).ToArray()
                    };
                  }
                  var groupOutput = persistent == null ? ResolveGroupRoot() : persistent.Resolve(
                    new PersistentResolutionCache.ModuleContext(group.Members[0],
                      ModuleResolutionKey.Compute("recursive-module-snapshot/v1", "", ModuleResolutionKey.DafnyVersion,
                        [], group.Declarations.Select((d, i) => new ModuleResolutionKey.Prerequisite(
                          "member:" + i.ToString("D8", System.Globalization.CultureInfo.InvariantCulture),
                          d.GetType().Name + ":" + d.FullName,
                          ModuleResolutionIdentity.Compute(localKeys[indices[d]],
                            ModuleResolutionIdentity.Context(namePrefixes.Prefix(d.FullName), []))))),
                      namePrefixes.Prefix(declarations[index].FullName),
                      prerequisites[index].Select((j, k) => (roles[index][k], declarations[j])).ToArray(),
                      closure.Select(i => declarations[i]).ToArray(), group),
                    () => new(builtins, worker, workerProgram), CreateWorker, ResolveGroupRoot,
                    (_, output, closureOutputs) => output.GroupOutputs.All(r => !r.ErrorReporter.HasErrors) &&
                      output.Signatures.Keys.All(m => m.SuccessfullyResolved) &&
                      closureOutputs.All(r => !r.ErrorReporter.HasErrors && r.Signatures.Keys.All(m => m.SuccessfullyResolved)),
                    closure.Select(i => results[i]).ToArray(), out snapshotState, out snapshotKey);
                  lock (gate) {
                    for (var i = 0; i < group.Declarations.Count; i++) {
                      groupResults[group.Declarations[i]] = groupOutput.GroupOutputs[i];
                      groupSnapshots[group.Declarations[i]] = (snapshotState, snapshotKey);
                    }
                  }
                }
                lock (gate) {
                  moduleOutput = groupResults[declarations[index]];
                  (snapshotState, snapshotKey) = groupSnapshots[declarations[index]];
                }
                cached = snapshotState?.StartsWith("hit", StringComparison.Ordinal) == true;
              } else if (persistent != null) {
                var declaration = declarations[index];
                var context = new PersistentResolutionCache.ModuleContext(declaration, localKeys[index],
                  namePrefixes.Prefix(declaration.FullName),
                  prerequisites[index].Select((j, k) => (roles[index][k], declarations[j])).ToArray(),
                  closure.Select(i => declarations[i]).ToArray());
                var closureResults = closure.Select(i => results[i]).ToArray();
                moduleOutput = persistent.Resolve(context, () => new(builtins, worker, workerProgram), CreateWorker, ResolveOutput,
                  (_, output, closureOutputs) => !output.ErrorReporter.HasErrors &&
                    closureOutputs.All(r => !r.ErrorReporter.HasErrors && r.Signatures.Keys.All(m => m.SuccessfullyResolved)) &&
                    output.Signatures.Keys.All(m => m.SuccessfullyResolved),
                  closureResults, out snapshotState, out snapshotKey);
                cached = snapshotState.StartsWith("hit", StringComparison.Ordinal);
              } else {
                moduleOutput = ResolveModuleOutput(declarations[index], Program.ResolutionKeys[declarations[index]],
                  closure.Select(i => results[i]).ToArray(), ResolveOutput, out var cacheHit);
                cached = cacheHit;
              }
              status = "completed";
            } catch (OperationCanceledException) {
              status = "cancelled";
              throw;
            }
            finally {
              if (profile != null) {
                // Take clears thread-local state even after a cache hit, cancellation or failure.
                // The id is canonical graph order; events are emitted as workers complete.
                var phases = profile.ModulePhasesTake();
                if (persistent != null) {
                  profile.FrontEnd("resolve.snapshot", frontEndStart.Value, new Dictionary<string, object> {
                    ["module"] = declarations[index].FullName,
                    ["kind"] = ProfileModuleKind(declarations[index]),
                    ["key"] = snapshotKey,
                    ["identity"] = Program.ResolutionIdentities[declarations[index]],
                    ["state"] = snapshotState,
                    ["resolverCalls"] = resolverCalls
                  });
                }
                profile.FrontEnd("resolve.module", frontEndStart.Value, new Dictionary<string, object> {
                  ["id"] = index,
                  ["module"] = ProfileModuleName(declarations[index]),
                  ["kind"] = ProfileModuleKind(declarations[index]),
                  ["typeSystemRefresh"] = declarations[index].Options.Get(CommonOptionBag.TypeSystemRefresh),
                  ["topLevelDecls"] = (declarations[index] as LiteralModuleDecl)?.ModuleDef.TopLevelDecls.Count(),
                  ["key"] = Program.ResolutionKeys[declarations[index]],
                  ["cached"] = cached,
                  ["status"] = status,
                  ["thread"] = Environment.CurrentManagedThreadId,
                  ["errors"] = moduleOutput?.ErrorReporter.ErrorCount,
                  ["phases"] = phases
                });
                profile.Span("resolve.module", start.Value, new Dictionary<string, object> {
                  ["module"] = declarations[index].FullName,
                  ["key"] = Program.ResolutionKeys[declarations[index]],
                  ["cached"] = cached,
                  ["status"] = status
                });
              }
            }
            var output = moduleOutput;
            lock (gate) {
              results[index] = output;
              // A parent cannot be running: nesting is a prerequisite edge. Imports
              // cannot run until all their prerequisite declarations have completed.
              if (!ReferenceEquals(declarations[index], output.ResolvedDeclaration)) {
                pointers[declarations[index]](output.ResolvedDeclaration);
                // A group's internal declarations publish after its leader. Their parsed pointer
                // setters restore the parsed parent, so immediately restore the accepted group
                // parent before a downstream refinement can observe the declaration.
                if (groupOf.TryGetValue(declarations[index], out var acceptedGroup) &&
                    acceptedGroup.Members.FirstOrDefault(m => ReferenceEquals(m.ModuleDef,
                      declarations[index].EnclosingModuleDefinition)) is { } parentMember &&
                    groupResults[parentMember].ResolvedDeclaration is LiteralModuleDecl acceptedParent) {
                  output.ResolvedDeclaration.EnclosingModuleDefinition = acceptedParent.ModuleDef;
                }
                // Issue 261: the nested modules of a reused module are complete, and are rebound to it now rather
                // than after all modules, so that a refinement of it that is resolved in this run sees one module
                // and its nested modules inside it.
                if (declarations[index] is LiteralModuleDecl parsedParent &&
                    output.ResolvedDeclaration is LiteralModuleDecl { ModuleDef: var reusedParent } &&
                    !ReferenceEquals(parsedParent.ModuleDef, reusedParent)) {
                  foreach (var child in prerequisites[index]) {
                    if (!ReferenceEquals(declarations[child].EnclosingModuleDefinition, parsedParent.ModuleDef)) { continue; }
                    results[child].ResolvedDeclaration.EnclosingModuleDefinition = reusedParent;
                    if (results[child].ResolvedDeclaration is LiteralModuleDecl nested) { nested.ModuleDef.EnclosingModule = reusedParent; }
                  }
                }
              }
              completed++;
              foreach (var dependent in dependents[index]) {
                if (--remaining[dependent] == 0) { ready.Add(dependent); }
              }
              Monitor.PulseAll(gate);
            }
          }
          finally {
            Type.ResetScopes();
          }
        }
      } catch (Exception error) {
        lock (gate) {
          failure ??= ExceptionDispatchInfo.Capture(error);
          Monitor.PulseAll(gate);
        }
      }
    }

    // Plugins have arbitrary state and no concurrent-resolution contract. Retain
    // module-local outputs and names, but execute their callbacks on one worker.
    var count = Options.Plugins.Except(DafnyOptions.DefaultPlugins).Any()
      ? 1 : Math.Min(Math.Max(1, Options.Get(CommonOptionBag.ResolutionThreads)), declarations.Count);
    if (Options.Get(CommonOptionBag.ResolutionThreads) == 0) {
      // The worker resets the scope state of the thread it runs on, once per module. Here that is the
      // caller's thread, whose scopes Resolve enabled and later disables, so give the caller its state back.
      var callerScopes = Type.SaveScopes();
      try {
        RunWorker();
      }
      finally {
        Type.RestoreScopes(callerScopes);
      }
    } else {
      var workers = Enumerable.Range(0, count).Select(_ => new Thread(RunWorker, 0x10000000) { IsBackground = true }).ToArray();
      foreach (var worker in workers) { worker.Start(); }
      foreach (var worker in workers) { worker.Join(); }
    }
    failure?.Throw();
    cancellationToken.ThrowIfCancellationRequested();

    // Rebind containment after every parent output is known. In particular, a
    // cached child must not keep a fresh parent that a subsequent parent cache
    // hit replaces. Imports and signature/member views already refer to the
    // exact prerequisite outputs accepted by ResolveModuleOutput.
    var definitions = declarations.Select((declaration, index) => (declaration, index))
      .Where(p => p.declaration is LiteralModuleDecl && results[p.index].ResolvedDeclaration is LiteralModuleDecl)
      .ToDictionary(p => ((LiteralModuleDecl)p.declaration).ModuleDef,
        p => ((LiteralModuleDecl)results[p.index].ResolvedDeclaration).ModuleDef);
    for (var i = 0; i < declarations.Count; i++) {
      var result = results[i];
      SystemModuleManager.MergeResolutionView(result.Builtins);
      foreach (var members in result.SystemClassMembers) { classMembers[members.Key] = members.Value; }
      ProcessDeclarationResolutionResult(pointers, declarations[i], result);
    }
    for (var i = 0; i < declarations.Count; i++) {
      var parent = declarations[i].EnclosingModuleDefinition;
      var resolvedParent = parent != null ? definitions.GetValueOrDefault(parent, parent) : null;
      results[i].ResolvedDeclaration.EnclosingModuleDefinition = resolvedParent;
      if (results[i].ResolvedDeclaration is LiteralModuleDecl literal) {
        literal.ModuleDef.EnclosingModule = resolvedParent;
      }
    }
  }

  /// <summary>
  /// An export set is resolved with the module that declares it, and its own declaration only stands for it.
  /// When that module's output is a cached one, the export set is the one of that output (issue 261).
  /// </summary>
  private static ModuleDecl OwnedExport(ModuleDecl declaration, IEnumerable<ModuleResolutionResult> prerequisites) {
    if (declaration is not ModuleExportDecl export) { return declaration; }
    foreach (var prerequisite in prerequisites) {
      if (prerequisite.ResolvedDeclaration is LiteralModuleDecl owner &&
          ReferenceEquals(declaration.EnclosingModuleDefinition, owner.ModuleDef) is false &&
          owner.ModuleDef.FullName == declaration.EnclosingModuleDefinition?.FullName) {
        var copies = owner.ModuleDef.TopLevelDecls.OfType<ModuleExportDecl>().Where(d => d.Name == export.Name).ToArray();
        if (copies.Length == 1) { return copies[0]; }
      }
    }
    return declaration;
  }

  /// <summary>Editor caches may supply canonical intrinsic identities across resolutions.</summary>
  protected virtual SystemModuleManager PrepareResolutionSystemModule(string optionsKey) => SystemModuleManager;

  /// <summary>
  /// Cache the complete worker output, including its dependency-local builtin,
  /// signature, member and translation-input views. Whole-program admission is
  /// deliberately outside this hook and is rerun after deterministic publication.
  /// </summary>
  protected virtual ModuleResolutionResult ResolveModuleOutput(ModuleDecl declaration, string key,
    IReadOnlyList<ModuleResolutionResult> prerequisites, Func<ModuleResolutionResult> resolve, out bool cached) {
    cached = false;
    return resolve();
  }

  private static string ModuleSource(ModuleDecl declaration) {
    return string.Join("\n", SourceNodes(declaration).Select(d => d.EntireRange.PrintOriginal()));
  }

  /// <summary>
  /// Issue 261: the source of a module without the text of its nested modules, and the first and last token of each
  /// piece of it. The persistent resolution cache stores a token of the module as its offset in its piece.
  /// The nested modules are prerequisites of the module, and the persistent resolution cache keys it by their
  /// results, so an edit of a nested module that leaves its result alike does not change the module's key. Export
  /// sets are not prerequisites but dependents of their module, which resolves them, so their text stays in it.
  /// </summary>
  private static (string Source, (Token Start, Token End)[] Pieces) OwnSource(ModuleDecl declaration) {
    var nested = declaration is LiteralModuleDecl literal
      ? literal.ModuleDef.TopLevelDecls.OfType<ModuleDecl>().Where(m => m is not ModuleExportDecl).Select(m => m.EntireRange).ToArray()
      : [];
    bool Inside(Token token) => nested.Any(range => range.StartToken.Uri == token.Uri &&
      range.StartToken.pos <= token.pos && token.pos <= range.EndToken.pos);
    var pieces = new List<System.Text.StringBuilder>();
    var bounds = new List<(Token Start, Token End)>();
    foreach (var node in SourceNodes(declaration)) {
      if (node is ModuleDecl && !ReferenceEquals(node, declaration)) { continue; }
      var range = node.EntireRange;
      Token? previous = null;
      for (var token = range.StartToken; ; token = token.Next) {
        if (Inside(token)) {
          previous = null;
        } else {
          if (previous == null) {
            // A piece starts: at the node's start, or after a nested module.
            pieces.Add(new System.Text.StringBuilder());
            bounds.Add((token, token));
          } else {
            pieces[^1].Append(previous.TrailingTrivia).Append(token.LeadingTrivia);
          }
          pieces[^1].Append(token.val);
          bounds[^1] = (bounds[^1].Start, token);
          previous = token;
        }
        if (token.Next == null || token.pos >= range.EndToken.pos) { break; }
      }
    }
    // Each piece is framed by its length, so that no text of one piece can stand for a boundary.
    return (string.Concat(pieces.Select(piece => piece.Length.ToString(CultureInfo.InvariantCulture) + ":" + piece)), bounds.ToArray());
  }

  /// <summary>The nodes whose original text is the module's source in its key.</summary>
  private static IEnumerable<INode> SourceNodes(ModuleDecl declaration) {
    if (declaration is LiteralModuleDecl { ModuleDef.IsDefaultModule: true } literal) {
      // The synthetic default class has no token range, and its members can
      // span several files. Hash each source member rather than its wrapper.
      return literal.ModuleDef.TopLevelDecls.SelectMany(d =>
        d is DefaultClassDecl defaults ? defaults.Members.Cast<INode>() : new INode[] { d });
    }
    return new INode[] { declaration };
  }

  private IEnumerable<KeyValuePair<string, string>> KeyOptions(ModuleDecl declaration) {
    foreach (var option in ModuleResolutionKey.Options(declaration.Options)) { yield return option; }
    IEnumerable<INode> nodes = new[] { declaration };
    if (declaration is LiteralModuleDecl literal) {
      nodes = nodes.Append(literal.ModuleDef).Concat(literal.ModuleDef.TopLevelDecls.SelectMany(top =>
        new INode[] { top }.Concat(top is TopLevelDeclWithMembers members ? members.Members : [])));
    }
    // Resolution warnings consult ShouldVerify. The selected roots and library
    // exclusions may change that answer without changing source or CLI options.
    // Store the effective per-declaration answers in structural order, not URIs.
    yield return KeyValuePair.Create("effective:verification-membership",
      string.Concat(nodes.Select(node => node.ShouldVerify(Program.Compilation) ? "1" : "0")));
  }

  private static string DependencyRole(ModuleDecl declaration, ModuleDecl prerequisite) {
    if (declaration is LiteralModuleDecl literal) {
      return literal.ModuleDef.Implements?.Target.Root == prerequisite ? "refinement" : "nested";
    }
    return declaration switch {
      AliasModuleDecl => "import",
      AbstractModuleDecl => "abstract-import",
      ModuleExportDecl => "export-owner",
      _ => "resolution"
    };
  }

  public virtual void AddSystemClass(TopLevelDeclWithMembers topLevelDeclWithMembers, Dictionary<string, MemberDecl> memberDictionary) {
    classMembers[topLevelDeclWithMembers] = memberDictionary;
  }

  private void ProcessDeclarationResolutionResult(Dictionary<ModuleDecl, Action<ModuleDecl>> moduleDeclarationPointers, ModuleDecl decl,
    ModuleResolutionResult moduleResolutionResult) {
    moduleDeclarationPointers[decl](moduleResolutionResult.ResolvedDeclaration);

    foreach (var sig in moduleResolutionResult.Signatures) {
      Program.ModuleSigs[sig.Key] = sig.Value;
    }

    foreach (var moduleClassMembers in moduleResolutionResult.ClassMembers) {
      classMembers[moduleClassMembers.Key] = moduleClassMembers.Value;
    }

    foreach (var diagnostic in moduleResolutionResult.ErrorReporter.AllMessages) {
      Reporter.MessageCore(diagnostic);
    }
  }

  /// <summary>
  /// We determine where pointers to module declarations occur, and store those so caching can later set those.
  /// </summary>
  private void ComputeModuleDependencyGraph(Program program, out Dictionary<ModuleDecl, Action<ModuleDecl>> moduleDeclarationPointers) {
    var startingErrorCount = Reporter.ErrorCount;
    var rootBindings = new ModuleBindings(null);
    // TODO can we delete rootBindings and pass null instead?
    var defaultModuleBindings = program.DefaultModuleDef.BindModuleNames(this, rootBindings);
    rootBindings.BindName(program.DefaultModule.Name, program.DefaultModule, defaultModuleBindings);

    if (Reporter.ErrorCount != startingErrorCount) {
      // if there were errors, then the implicit ModuleBindings data structure invariant
      // is violated, so Processing dependencies will not succeed.
      moduleDeclarationPointers = null;
      return;
    }

    moduleDeclarationPointers = new();
    moduleDeclarationPointers[program.DefaultModule] = v => program.DefaultModule = (LiteralModuleDecl)v;
    ProcessDependencies(program.DefaultModule, defaultModuleBindings, moduleDeclarationPointers);

    // check for cycles in the import graph
    if (Options.Get(CommonOptionBag.RecursiveModules)) {
      // A cycle of plain imports is a recursive module group; any other cycle is an error.
      foreach (var group in RecursiveModuleGroups.Compute(program, dependencies, (from, to) => dependencyKinds[(from, to)], Reporter)) {
        foreach (var declaration in group.Declarations) {
          groupOf[declaration] = group;
        }
      }
      return;
    }
    foreach (var cycle in dependencies.AllCycles()) {
      ModuleResolver.ReportCycleError(Reporter, cycle, m => m.Origin,
        m => (m is AliasModuleDecl ? "import " : "module ") + m.Name,
        "module definition contains a cycle (note: parent modules implicitly depend on submodules)");
    }
  }

  protected virtual Dictionary<TopLevelDeclWithMembers, Dictionary<string, MemberDecl>> ResolveSystemModule(Program program) {
    var systemModuleResolver = new ModuleResolver(this, Options);
    if (SystemModuleManager.ResolvedSystem is { } previous) {
      return ResolveAddedSystemDeclarations(systemModuleResolver, previous);
    }

    SystemModuleManager.systemNameInfo = SystemModuleManager.SystemModule.RegisterTopLevelDecls(systemModuleResolver, false);
    systemModuleResolver.moduleInfo = SystemModuleManager.systemNameInfo;

    systemModuleResolver.RevealAllInScope(SystemModuleManager.SystemModule.TopLevelDecls, SystemModuleManager.systemNameInfo.VisibilityScope);
    SystemModuleManager.ResolveValueTypeDecls(this);

    if (Options.Get(CommonOptionBag.TypeSystemRefresh)) {
      PreTypeResolver.ResolveDeclarations(
        SystemModuleManager.SystemModule.TopLevelDecls.Where(d => d is not ClassDecl).ToList(),
        systemModuleResolver, true);
    }

    // The SystemModule is constructed with all its members already being resolved. Except for
    // the non-null type corresponding to class types.  They are resolved here:
    var systemModuleClassesWithNonNullTypes =
      SystemModuleManager.SystemModule.TopLevelDecls.Where(d => (d as ClassLikeDecl)?.NonNullTypeDecl != null).ToList();
    foreach (var cl in systemModuleClassesWithNonNullTypes) {
      var d = ((ClassLikeDecl)cl).NonNullTypeDecl;
      systemModuleResolver.allTypeParameters.PushMarker();
      systemModuleResolver.ResolveTypeParameters(d.TypeArgs, true, d);
      systemModuleResolver.ResolveType(d.Origin, d.Rhs, d, ResolveTypeOptionEnum.AllowPrefix, d.TypeArgs);
      systemModuleResolver.allTypeParameters.PopMarker();
    }

    systemModuleResolver.ResolveTopLevelDecls_Core(
      ModuleDefinition.AllDeclarationsAndNonNullTypeDecls(systemModuleClassesWithNonNullTypes).ToList(),
      new Graph<IndDatatypeDecl>(), new Graph<CoDatatypeDecl>(), SystemModuleManager.SystemModule.Name, false);

    if (SystemModuleManager.ResolutionCatalog != null) {
      // Only a resolution view can be continued by a later resolution (CreateResolutionView).
      SystemModuleManager.ResolvedSystem = new(SystemModuleManager.systemNameInfo,
        SystemModuleManager.SystemModule.TopLevelDecls.ToHashSet<TopLevelDecl>(ReferenceEqualityComparer.Instance),
        systemModuleResolver.moduleClassMembers);
    }
    return systemModuleResolver.moduleClassMembers;
  }

  /// <summary>
  /// A resolution view that an editor cache reuses keeps the canonical builtins that an earlier
  /// resolution already registered and resolved. Setting those up again would replace parts of them
  /// that earlier resolutions, and the module outputs cached from them, still hold (the non-null type
  /// of "object", self-synonyms, datatype discriminators). So only the builtins that this view adds
  /// are set up here, as ResolveSystemModule sets up all of them, and the signature and members
  /// extend those of the earlier resolution.
  /// </summary>
  private Dictionary<TopLevelDeclWithMembers, Dictionary<string, MemberDecl>> ResolveAddedSystemDeclarations(
    ModuleResolver systemModuleResolver, SystemModuleManager.ResolvedSystemModule previous) {
    var system = SystemModuleManager.SystemModule;
    var added = system.TopLevelDecls.Where(d => !previous.Declarations.Contains(d)).ToList();
    var addedModule = new ModuleDefinition(SourceOrigin.NoToken, new Name(system.Name), [], ModuleKindEnum.Concrete,
      false, null, null, null, added);
    addedModule.ShareVisibilityScope(system);
    var addedSignature = addedModule.RegisterTopLevelDecls(systemModuleResolver, false);

    var signature = new ModuleSignature {
      ModuleDef = system,
      IsAbstract = previous.Signature.IsAbstract,
      VisibilityScope = previous.Signature.VisibilityScope
    };
    foreach (var part in new[] { previous.Signature, addedSignature }) {
      foreach (var pair in part.TopLevels) { signature.TopLevels[pair.Key] = pair.Value; }
      foreach (var pair in part.Ctors) { signature.Ctors[pair.Key] = pair.Value; }
      foreach (var pair in part.StaticMembers) { signature.StaticMembers[pair.Key] = pair.Value; }
      foreach (var pair in part.ExportSets) { signature.ExportSets[pair.Key] = pair.Value; }
      foreach (var pair in part.ShadowedImportedModules) { signature.ShadowedImportedModules[pair.Key] = pair.Value; }
    }
    SystemModuleManager.systemNameInfo = signature;
    systemModuleResolver.moduleInfo = signature;

    systemModuleResolver.RevealAllInScope(added, signature.VisibilityScope);
    // The value types are not added builtins: the resolution this view continues resolved them.

    if (Options.Get(CommonOptionBag.TypeSystemRefresh)) {
      PreTypeResolver.ResolveDeclarations(added.Where(d => d is not ClassDecl).ToList(), systemModuleResolver, true);
    }

    var addedClassesWithNonNullTypes = added.Where(d => (d as ClassLikeDecl)?.NonNullTypeDecl != null).ToList();
    foreach (var cl in addedClassesWithNonNullTypes) {
      var d = ((ClassLikeDecl)cl).NonNullTypeDecl;
      systemModuleResolver.allTypeParameters.PushMarker();
      systemModuleResolver.ResolveTypeParameters(d.TypeArgs, true, d);
      systemModuleResolver.ResolveType(d.Origin, d.Rhs, d, ResolveTypeOptionEnum.AllowPrefix, d.TypeArgs);
      systemModuleResolver.allTypeParameters.PopMarker();
    }

    systemModuleResolver.ResolveTopLevelDecls_Core(
      ModuleDefinition.AllDeclarationsAndNonNullTypeDecls(addedClassesWithNonNullTypes).ToList(),
      new Graph<IndDatatypeDecl>(), new Graph<CoDatatypeDecl>(), system.Name, false);

    var classMembers = new Dictionary<TopLevelDeclWithMembers, Dictionary<string, MemberDecl>>(previous.ClassMembers);
    foreach (var pair in systemModuleResolver.moduleClassMembers) { classMembers[pair.Key] = pair.Value; }
    var declarations = new HashSet<TopLevelDecl>(previous.Declarations, ReferenceEqualityComparer.Instance);
    declarations.UnionWith(added);
    SystemModuleManager.ResolvedSystem = new(signature, declarations, classMembers);
    return classMembers;
  }

  protected virtual ModuleResolutionResult ResolveModuleDeclaration(CompilationData compilation, ModuleDecl decl) {
    var moduleResolver = new ModuleResolver(this, decl.Options);
    return moduleResolver.ResolveModuleDeclaration(compilation, decl);
  }

  private static void SetHeights(IEnumerable<ModuleDecl> sortedDecls) {
    foreach (var withIndex in sortedDecls.Zip(Enumerable.Range(0, int.MaxValue))) {
      var md = withIndex.First;
      md.Height = withIndex.Second;
      if (md is LiteralModuleDecl literalModuleDecl) {
        var mdef = literalModuleDecl.ModuleDef;
        mdef.Height = withIndex.Second;
      }
    }
  }

  /// <summary>
  /// Check that no two modules that are being compiled have the same CompileName.
  ///
  /// This could happen if they are given the same name using the 'extern' declaration modifier.
  /// </summary>
  /// <param name="program">The Dafny program being compiled.</param>
  private void CheckDuplicateModuleNames(Program program) {
    // Check that none of the modules have the same CompileName.
    Dictionary<string, ModuleDefinition> compileNameMap = new Dictionary<string, ModuleDefinition>();
    foreach (ModuleDefinition m in program.CompileModules) {
      if (!m.CanCompile() || !ShouldCompile(m)) {
        // the purpose of an abstract module is to skip compilation
        continue;
      }

      string compileName = m.GetCompileName(Options);
      if (compileNameMap.TryGetValue(compileName, out var priorModDef)) {
        Reporter.Error(MessageSource.Resolver, m.Origin,
          "modules '{0}' and '{1}' both have CompileName '{2}'",
          priorModDef.Origin.val, m.Origin.val, compileName);
      } else {
        compileNameMap.Add(compileName, m);
      }
    }
  }

  public static bool ShouldCompile(IAttributeBearingDeclaration m) {
    var compileIt = true;
    Attributes.ContainsBool(m.Attributes, "compile", ref compileIt);
    return compileIt;
  }

  protected void InstantiateReplaceableModules(Program dafnyProgram) {
    foreach (var compiledModule in dafnyProgram.Modules().OrderByDescending(m => m.Height)) {
      if (compiledModule.Implements is { Kind: ImplementationKind.Replacement }) {
        var target = compiledModule.Implements.Target.Def;
        var replacement = Program.Replacements.GetValueOrDefault(target);
        if (replacement != null) {
          // Dependency order can visit either replacement first. Report at the
          // later source location, with files ordered as in ReplacementDependencyChecker.
          var locations = new[] { compiledModule.Origin, replacement.Origin }
            .OrderBy(origin => origin.Uri?.ToString() ?? "", StringComparer.Ordinal)
            .ThenBy(origin => origin.pos).ToArray();
          Reporter!.Error(MessageSource.Resolver, new NestedOrigin(locations[1], locations[0],
              $"other replacing module"),
            "a replaceable module may only be replaced once");
        } else {
          Program.Replacements[target] = Program.Replacements.GetValueOrDefault(compiledModule, compiledModule);
        }
      }
    }
  }

  public static string ModuleNotFoundErrorMessage(int i, List<Name> path, string tail = "") {
    Contract.Requires(path != null);
    Contract.Requires(0 <= i && i < path.Count);
    var addendum = 1 < path.Count ? $" (position {i} in path {Util.Comma(".", path, x => x.Value)}){tail}" : "";
    return
      $"module {path[i].Value} does not exist" + addendum;
  }

  private void ProcessDependenciesDefinition(LiteralModuleDecl literalDecl, ModuleBindings bindings,
    IDictionary<ModuleDecl, Action<ModuleDecl>> declarationPointers) {
    var module = literalDecl.ModuleDef;
    if (literalDecl.CopyImport != null) {
      // A copying import, "import X := Q", names Q as an import does. The copy has no declarations of its own.
      var copied = module.Implements.Target;
      if (!bindings.ResolveQualifiedModuleIdRootCopy(literalDecl, copied, out var root)) {
        Reporter.Error(MessageSource.Resolver, copied.Origin, ModuleNotFoundErrorMessage(0, copied.Path));
      } else {
        root = SkipEnclosingModules(copied, root);
        copied.Root = root;
        declarationPointers.AddOrUpdate(root, v => copied.Root = v, Util.Concat);
        AddDependency(literalDecl, root, ModuleDependencyKind.Refinement);
      }
      return;
    }
    if (module.Implements != null) {
      var refinementTarget = module.Implements.Target;
      bool res = bindings.ResolveQualifiedModuleIdRootRefines(literalDecl.ModuleDef, refinementTarget, out var other);
      if (res) {
        other = SkipEnclosingModules(refinementTarget, other);
      }
      refinementTarget.Root = other;
      if (!res) {
        Reporter.Error(MessageSource.Resolver, refinementTarget.RootToken(),
          $"module {module.Implements.Target} named as {module.Implements.Kind.ToString().ToLower()} base does not exist");
      } else {
        declarationPointers.AddOrUpdate(other, v => refinementTarget.Root = v, Util.Concat);
        if (other is LiteralModuleDecl otherLiteral && otherLiteral.ModuleDef == module) {
          Reporter.Error(MessageSource.Resolver, refinementTarget.RootToken(), "module cannot refine itself: {0}",
            module.Implements.Target.ToString());
        } else {
          Contract.Assert(other != null); // follows from postcondition of TryGetValue
          AddDependency(literalDecl, other, module.Implements.Kind == ImplementationKind.Replacement
            ? ModuleDependencyKind.Replacement
            : ModuleDependencyKind.Refinement);
        }
      }
    }

    foreach (var pointer in module.TopLevelDeclPointers) {
      if (pointer.Get() is ModuleDecl moduleDecl) {
        declarationPointers.Add(moduleDecl, v => {
          pointer.Set(v);
          v.EnclosingModuleDefinition = module;
          if (v is LiteralModuleDecl literalModuleDecl) {
            literalModuleDecl.ModuleDef.EnclosingModule = module;
          }
        });
      }
    }

    enclosingModules.Add(literalDecl);
    foreach (var toplevel in module.TopLevelDecls) {
      if (toplevel is not ModuleDecl moduleDecl) {
        continue;
      }

      if (toplevel is ModuleExportDecl) {
        AddDependency(moduleDecl, literalDecl, ModuleDependencyKind.Declaration);
      } else {
        AddDependency(literalDecl, moduleDecl,
          moduleDecl is LiteralModuleDecl ? ModuleDependencyKind.Submodule : ModuleDependencyKind.Declaration);
      }

      var subBindings = bindings.SubBindings(moduleDecl.Name);
      ProcessDependencies(moduleDecl, subBindings ?? bindings, declarationPointers);
      if (module.ModuleKind == ModuleKindEnum.Concrete && (moduleDecl as AbstractModuleDecl)?.QId.Root != null) {
        Reporter.Error(MessageSource.Resolver, moduleDecl.Origin,
          "The abstract import named {0} (using :) may only be used in an abstract or replaceable module declaration",
          moduleDecl.Name);
      }
    }
    enclosingModules.RemoveAt(enclosingModules.Count - 1);
  }

  /// <summary>
  /// The literal modules that enclose the module declaration being processed, outermost first.
  /// </summary>
  private readonly List<LiteralModuleDecl> enclosingModules = new();

  /// <summary>
  /// The root of a qualified module id, as found by the lexical lookup, may be a module that encloses
  /// the qualified id, as A does in "module A.C refines A.B" and in "module A { module C { import A.B } }".
  /// Every enclosing module depends on the modules nested in it, so a dependency on the root would always
  /// be a cycle.  Instead, the components that name enclosing modules are skipped: the next component is
  /// looked up among the literal modules declared in the enclosing module, which is the lookup that the
  /// same name gets lexically from inside that module, and the dependency is on the module found.
  /// The skipping stops at the first component that does not name an enclosing module, at the last
  /// component, and at a component that is not a literal module of the enclosing one (an import, an
  /// export set, or a missing name).  If it stops at an enclosing module, the dependency is a genuine
  /// cycle, and the root is left as the lexical lookup found it.  Only qualified ids that previously
  /// always gave a cycle error are affected.
  /// Only with --ancestor-qualified-module-ids; without it, the root is returned unchanged.
  /// Sets qid.RootIndex and returns the new root.
  /// </summary>
  private ModuleDecl SkipEnclosingModules(ModuleQualifiedId qid, ModuleDecl root) {
    if (!Options.Get(CommonOptionBag.AncestorQualifiedModuleIds)) {
      qid.RootIndex = 0;
      return root;
    }
    var index = 0;
    var current = root;
    while (index + 1 < qid.Path.Count && IsEnclosingModule(current)) {
      var nextName = qid.Path[index + 1].Value;
      var next = ((LiteralModuleDecl)current).ModuleDef.TopLevelDecls.OfType<LiteralModuleDecl>()
        .FirstOrDefault(d => d.Name == nextName);
      if (next == null) {
        break;
      }
      current = next;
      index++;
    }
    if (IsEnclosingModule(current)) {
      // still a genuine cycle: keep the root, and so the error message, that the lexical lookup gave
      qid.RootIndex = 0;
      return root;
    }
    qid.RootIndex = index;
    return current;
  }

  private bool IsEnclosingModule(ModuleDecl decl) {
    return decl is LiteralModuleDecl literal && enclosingModules.Any(m => ReferenceEquals(m, literal));
  }

  private void ProcessDependencies(ModuleDecl moduleDecl, ModuleBindings bindings,
    IDictionary<ModuleDecl, Action<ModuleDecl>> declarationPointers) {
    dependencies.AddVertex(moduleDecl);
    if (moduleDecl is LiteralModuleDecl literalDecl) {
      ProcessDependenciesDefinition(literalDecl, bindings, declarationPointers);
    } else if (moduleDecl is AliasModuleDecl aliasDecl) {
      // TryLookupFilter works outward, looking for a match to the filter for
      // each enclosing module.
      if (!bindings.ResolveQualifiedModuleIdRootImport(aliasDecl, aliasDecl.TargetQId, out var root)) {
        //        if (!bindings.TryLookupFilter(alias.TargetQId.rootToken(), out root, m => alias != m)
        Reporter.Error(MessageSource.Resolver, aliasDecl.TargetQId.Origin, ModuleNotFoundErrorMessage(0, aliasDecl.TargetQId.Path));
      } else {
        root = SkipEnclosingModules(aliasDecl.TargetQId, root);
        aliasDecl.TargetQId.Root = root;
        declarationPointers.AddOrUpdate(root, v => aliasDecl.TargetQId.Root = v, Util.Concat);
        AddDependency(aliasDecl, root, ModuleDependencyKind.Import);
      }
    } else if (moduleDecl is AbstractModuleDecl abstractDecl) {
      if (!bindings.ResolveQualifiedModuleIdRootAbstract(abstractDecl, abstractDecl.QId, out var root)) {
        //if (!bindings.TryLookupFilter(abs.QId.rootToken(), out root,
        //  m => abs != m && (((abs.EnclosingModuleDefinition == m.EnclosingModuleDefinition) && (abs.Exports.Count == 0)) || m is LiteralModuleDecl)))
        Reporter.Error(MessageSource.Resolver, abstractDecl.Origin, ModuleNotFoundErrorMessage(0, abstractDecl.QId.Path));
      } else {
        root = SkipEnclosingModules(abstractDecl.QId, root);
        abstractDecl.QId.Root = root;
        declarationPointers.AddOrUpdate(root, v => abstractDecl.QId.Root = v, Util.Concat);
        AddDependency(abstractDecl, root, ModuleDependencyKind.AbstractImport);
      }
    }
  }
}
