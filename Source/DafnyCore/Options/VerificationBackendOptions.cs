#nullable enable
using System.Collections.Generic;
using System.CommandLine;
using System.IO;

namespace Microsoft.Dafny;

/// <summary>
/// The selection of the experimental B3 verification backend. The options are defined here, beside the
/// other option bags, so that the language server can read them from its own options and from project
/// files; the backend itself, and the checks of what it supports, are in the driver (DafnyB3.Backend).
/// </summary>
public static class VerificationBackendOptions {
  public const string Native = "boogie";
  public const string B3 = "b3";

  public static readonly Option<string> VerificationBackend = new("--verification-backend", () => Native,
    "Experimental. Select boogie (the default), or b3 on dafny verify, build, run, test, translate and server. " +
    "Commands that compile verify with the selected backend first. B3 lowers the supported fragment of " +
    "the shared translation and proves it with the bundled or explicitly selected worker. B3 applies --verification-time-limit (1 to 600 " +
    "seconds) and --resource-limit to each obligation. Unsupported options and constructs are errors.") {
    ArgumentHelpName = "backend"
  };

  public static readonly Option<FileInfo?> Worker = new("--b3-worker",
    "Experimental. With --verification-backend b3, override the bundled worker with DafnyB3.Worker.dll or a worker executable.") {
    ArgumentHelpName = "path"
  };

  public static readonly Option<FileInfo?> Solver = new("--b3-solver",
    "Experimental. With --verification-backend b3, override the solver used by the worker and shared frontend. " +
    "Default: --solver-path, then the bundled B3 solver. With an explicit worker, use ordinary Z3 discovery instead.") {
    ArgumentHelpName = "path"
  };

  public static readonly Option<bool> LegacyB3AxiomSelection = new("--legacy-b3-axiom-selection", () => false,
    "Restore B3's broader axiom selection for comparison and migration only.") { IsHidden = true };
  public static readonly Option<bool> LegacyB3CheckVisibility = new("--legacy-b3-check-visibility", () => false,
    "Restore B3's definition visibility at each check alone, without native Boogie's sharing across a split, " +
    "for comparison and migration only.") { IsHidden = true };
  public static readonly Option<int> B3JoinThreshold = new("--b3-join-threshold", () => 4,
    "With --verification-backend b3, join the paths of an obligation that would otherwise take more than this many " +
    "goals, one for each path to its check. The default is 4. 0 always joins, and a " +
    "negative number never does.") {
    IsHidden = true, ArgumentHelpName = "goals"
  };

  static VerificationBackendOptions() {
    VerificationBackend.FromAmong(Native, B3);
    OptionRegistry.RegisterOption(VerificationBackend, OptionScope.Cli);
    OptionRegistry.RegisterOption(Worker, OptionScope.Cli);
    OptionRegistry.RegisterOption(Solver, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyB3AxiomSelection, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyB3CheckVisibility, OptionScope.Cli);
    OptionRegistry.RegisterOption(B3JoinThreshold, OptionScope.Cli);
  }

  public static Option[] All => [VerificationBackend, Worker, Solver, LegacyB3AxiomSelection, LegacyB3CheckVisibility,
    B3JoinThreshold];

  /// <summary>Whether these options select the B3 backend. Anything else verifies natively.</summary>
  public static bool SelectsB3(DafnyOptions options) => options.Get(VerificationBackend) == B3;
}

/// <summary>
/// A command of the new CLI as it was invoked: the options given explicitly on its command line, and the names of
/// the options set by its project file. A project dependency's build chooses its verification backend from the
/// first, and applies the B3 capability gate to both (docs/dev/b3/options.md).
/// </summary>
public sealed record CliInvocation(Command Command, IReadOnlySet<Option> FromCli, IReadOnlySet<string> ProjectOptionNames) {
  /// <summary>Whether the invoked command itself selects B3, independent of its dependencies' choices.</summary>
  public bool UsesB3 { get; init; }
}
