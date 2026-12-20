#nullable enable
using System;
using System.Collections.Generic;
using System.CommandLine;
using System.Linq;
using System.Runtime.CompilerServices;
using Microsoft.Dafny;
using Microsoft.Dafny.LanguageServer;
using Microsoft.Dafny.LanguageServer.Workspace;

namespace DafnyB3.Backend;

/// <summary>
/// The backends of the language server's projects. Each project's selection is checked as dafny verify checks its
/// own: the same capability gate, the same solver configuration, and, for the backend selection itself, the same
/// precedence of an explicit server (command-line) value over the project file. A project that selects B3 is
/// verified by the B3 worker and never natively; one whose selection is rejected verifies nothing.
/// </summary>
public sealed class B3IdeVerificationBackends : IIdeVerificationBackends {
  private readonly IReadOnlySet<Option> explicitServerOptions;
  private readonly bool serverSelectsNativeExplicitly;
  private readonly ConditionalWeakTable<DafnyOptions, IdeVerificationBackend> chosen = new();
  // Through the root command, which initializes the commands in their order: ServerCommand's initializer needs the CLI's.
  private static readonly Lazy<Command> Server =
    new(() => DafnyNewCli.RootCommand.Subcommands.Single(command => command.Name == "server"));

  /// <param name="explicitServerOptions">The options given explicitly to the server, on its command line.</param>
  /// <param name="serverOptions">The server's options.</param>
  public B3IdeVerificationBackends(IEnumerable<Option> explicitServerOptions, DafnyOptions serverOptions) {
    this.explicitServerOptions = explicitServerOptions.ToHashSet();
    serverSelectsNativeExplicitly = this.explicitServerOptions.Contains(B3Options.VerificationBackend) &&
                                    !B3Options.Selected(serverOptions);
  }

  public bool ServerValuePrevails(Option option) {
    if (option == B3Options.VerificationBackend) {
      return explicitServerOptions.Contains(option);
    }
    // As for dafny verify: a path given explicitly overrides the project's, and an explicit native selection leaves
    // the project's paths dormant.
    return (option == B3Options.Worker || option == B3Options.Solver) &&
           (explicitServerOptions.Contains(option) || serverSelectsNativeExplicitly);
  }

  public IdeVerificationBackend Choose(DafnyOptions projectOptions) => chosen.GetValue(projectOptions, Compute);

  private IdeVerificationBackend Compute(DafnyOptions options) {
    bool Requested(Option option) =>
      explicitServerOptions.Contains(option) || options.DafnyProject?.Options.ContainsKey(option.Name) == true;
    var b3 = B3Options.Selected(options);
    var name = b3 ? VerificationBackendOptions.B3 : VerificationBackendOptions.Native;
    if (B3Options.CapabilityConflict(options, Server.Value, Requested) is { } conflict) {
      return IdeVerificationBackend.Rejected(name, conflict);
    }
    if (!b3) {
      return IdeVerificationBackend.Native;
    }
    var nativeOnly = IdeVerificationBackend.NativeOnlyServerOptions(options);
    if (nativeOnly.Count != 0) {
      return IdeVerificationBackend.Rejected(name,
        $"--verification-backend b3 cannot be combined with {string.Join(", ", nativeOnly)}");
    }
    if (B3Options.ConfigureSolver(options) is { } solverConflict) {
      return IdeVerificationBackend.Rejected(name, solverConflict);
    }
    // One worker capacity for all the project's compilations, as for all the modules of a dafny verify run.
    var request = new Lazy<VerificationPreparationRequest>(() => B3VerificationBackend.CreateRequest(options));
    return IdeVerificationBackend.Other(name, (_, _) => request.Value,
      [IdeVerificationBackend.DisabledFeatures(name, options)]);
  }
}
