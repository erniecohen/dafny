#nullable enable
using System.Collections.Generic;
using System.CommandLine;
using System.Linq;
using System.Runtime.CompilerServices;
using Microsoft.Dafny;

namespace DafnyB3.Backend;

/// <summary>
/// The backend that verifies a project dependency before Dafny builds its library (issue 126, P9 M5). An explicit
/// choice on the command line holds for every dependency, at any depth. Otherwise the dependency's own project
/// file chooses, and otherwise the default, native verification: a project file's choice reaches neither the
/// projects it depends on nor the project that depends on it. B3 then verifies the dependency as it verifies the
/// program of `dafny build`, and the library is written only if every selected implementation is proved.
/// </summary>
public static class B3Dependencies {
  /// <summary>The refusal where a dependency's build has no command whose gate it can share.</summary>
  public const string Unsupported = "Building a project dependency with --verification-backend b3 is unsupported";

  /// <summary>
  /// Sets the dependency's effective backend and B3 settings in its options. Returns why the dependency cannot be
  /// built with B3, or null. With native verification on both sides the options are left as they were.
  /// </summary>
  public static string? Configure(DafnyOptions options, DafnyOptions dependencyOptions, DafnyProject dependencyProject) {
    var invocation = options.Invocation;
    var fromCli = invocation?.FromCli ?? new HashSet<Option>();
    var backend = fromCli.Contains(B3Options.VerificationBackend) ? options.Get(B3Options.VerificationBackend)
      : ProjectValue(dependencyProject, B3Options.VerificationBackend) as string ?? VerificationBackendOptions.Native;
    if (backend != VerificationBackendOptions.B3) {
      if (B3Options.Selected(dependencyOptions)) {
        dependencyOptions.Options.OptionArguments[B3Options.VerificationBackend] = backend;
      }
      return null;
    }

    // The language server and the legacy CLI have no compiling command whose gate the build could share.
    if (invocation == null || !B3Options.VerifiesWithSelectedBackend(invocation.Command) ||
        invocation.Command.Name == "server") {
      return Unsupported;
    }
    dependencyOptions.Options.OptionArguments[B3Options.VerificationBackend] = backend;
    // As for the invocation's own project: an explicit command-line worker or solver wins, then the project's.
    foreach (var option in new Option[] { B3Options.Worker, B3Options.Solver }) {
      if (!fromCli.Contains(option) && ProjectValue(dependencyProject, option) is { } value) {
        dependencyOptions.Options.OptionArguments[option] = value;
      }
    }
    dependencyOptions.DafnyProject = dependencyProject;
    // The gate of the invoked command, over the dependency's effective options. Those come from the command line
    // and the invocation's project file, except the library options, which come from the dependency's project file.
    return B3Options.CapabilityConflict(dependencyOptions, invocation.Command,
             option => fromCli.Contains(option) || invocation.ProjectOptionNames.Contains(option.Name) ||
                       dependencyProject.Options.ContainsKey(option.Name)) ??
           B3Options.ConfigureSolver(dependencyOptions);
  }

  // The logs of a B3 invocation cover its whole run (docs/dev/b3/backend.md, structured logs). The results of the
  // dependencies its run builds join them, and no dependency build writes a log of its own, which would collide with
  // the invocation's: a log file is created exactly once. Each dependency build of such a run, at any depth and with
  // either backend, shares the invocation's list.
  private static readonly ConditionalWeakTable<DafnyOptions, List<VerificationWorkItemResult>> InvocationLogs = new();
  private static readonly ConditionalWeakTable<DafnyOptions, List<VerificationWorkItemResult>> DependencyLogs = new();

  /// <summary>Makes a dependency's build part of the logs of the invocation that builds it, if those are B3 logs.</summary>
  public static void ShareLogs(DafnyOptions options, DafnyOptions dependencyOptions) {
    var log = DependencyLogs.TryGetValue(options, out var shared) ? shared
      : B3Options.Selected(options) ? InvocationLogs.GetValue(options, _ => []) : null;
    if (log != null) {
      DependencyLogs.AddOrUpdate(dependencyOptions, log);
    }
  }

  /// <summary>
  /// For the build of a dependency whose results join the invocation's B3 logs: the list to add its B3 results to.
  /// Such a build writes no log. Null for an invocation, or a dependency of a native invocation, which write their own.
  /// </summary>
  public static List<VerificationWorkItemResult>? SharedLog(DafnyOptions options) =>
    DependencyLogs.TryGetValue(options, out var log) ? log : null;

  /// <summary>The B3 results of the dependencies that an invocation's run built, for its logs.</summary>
  public static IReadOnlyList<VerificationWorkItemResult> DependencyResults(DafnyOptions options) {
    if (!InvocationLogs.TryGetValue(options, out var log)) {
      return [];
    }
    lock (log) {
      return log.ToList();
    }
  }

  /// <summary>The project's value of an option; a value that does not parse is an error on the project.</summary>
  private static object? ProjectValue(DafnyProject project, Option option) =>
    project.TryGetValue(option, out var value) ? value : null;
}
