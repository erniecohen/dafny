#nullable enable
using System;
using System.Collections.Generic;
using System.CommandLine;
using System.Linq;

namespace Microsoft.Dafny.LanguageServer.Workspace;

/// <summary>
/// The verification backend of one project in the IDE, chosen once from the project's effective options: the
/// server's options with the project file's values. A project that selects a backend it cannot use is rejected,
/// with its errors reported on the project, and verifies nothing: it never falls back to another backend.
/// </summary>
public sealed class IdeVerificationBackend {
  public static readonly IdeVerificationBackend Native = new(VerificationBackendOptions.Native, null, [], []);

  /// <summary>The backend the options select, also when the selection is rejected.</summary>
  public string Name { get; }

  /// <summary>
  /// How the project's modules are prepared for verification, for a backend other than the native one. The native
  /// request needs the compilation's Boogie engine, and is made where the compilation is created.
  /// </summary>
  public Func<ResolutionResult, ModuleDefinition, VerificationPreparationRequest>? CreateRequest { get; }

  /// <summary>Why the project cannot verify. Each is an error on the project, and nothing is verified.</summary>
  public IReadOnlyList<string> Errors { get; }

  /// <summary>IDE features the backend does not support, which are disabled for the project. Each is a warning on it.</summary>
  public IReadOnlyList<string> Warnings { get; }

  public bool IsNative => Name == VerificationBackendOptions.Native;

  private IdeVerificationBackend(string name, Func<ResolutionResult, ModuleDefinition, VerificationPreparationRequest>? createRequest,
    IReadOnlyList<string> errors, IReadOnlyList<string> warnings) {
    Name = name;
    CreateRequest = createRequest;
    Errors = errors;
    Warnings = warnings;
  }

  public static IdeVerificationBackend Rejected(string name, string error) => new(name, null, [error], []);

  public static IdeVerificationBackend Other(string name,
    Func<ResolutionResult, ModuleDefinition, VerificationPreparationRequest> createRequest, IReadOnlyList<string> warnings) =>
    new(name, createRequest, [], warnings);

  /// <summary>
  /// The language server options that only the native backend implements: each relies on Boogie's engine.
  /// With another backend they are rejected, like the native-only options of dafny verify.
  /// </summary>
  public static IReadOnlyList<string> NativeOnlyServerOptions(DafnyOptions options) {
    var result = new List<string>();
    if (options.Get(LanguageServer.VerifySnapshots) > 0) {
      result.Add($"--{LanguageServer.VerifySnapshots.Name}");
    }
    if (options.Get(ProjectManager.ReuseSolvers)) {
      result.Add($"--{ProjectManager.ReuseSolvers.Name}");
    }
    return result;
  }

  /// <summary>
  /// The IDE features that report native assertion batches, which another backend does not have, and which are
  /// therefore disabled for its projects. Counterexample requests are refused when they are made.
  /// </summary>
  public static string DisabledFeatures(string backend, DafnyOptions options) {
    var features = new List<string>();
    if (options.Get(GutterIconAndHoverVerificationDetailsManager.LineVerificationStatus)) {
      features.Add($"the line verification status (--{GutterIconAndHoverVerificationDetailsManager.LineVerificationStatus.Name})");
    }
    features.Add("verification details on hover");
    return $"--verification-backend {backend} does not report {string.Join(" or ", features)}, " +
           "so they are disabled for this project";
  }

  /// <summary>Whether the options select the native backend. Anything else never reports native evidence.</summary>
  public static bool SelectsNative(DafnyOptions options) => !VerificationBackendOptions.SelectsB3(options);
}

/// <summary>Chooses the verification backend of each project in the IDE.</summary>
public interface IIdeVerificationBackends {
  /// <summary>
  /// Whether the server's value of this option takes precedence over a project file's value. By default a project
  /// file's value does, but a backend selection given explicitly to the server overrides the project, as the
  /// command line overrides a project file for dafny verify.
  /// </summary>
  bool ServerValuePrevails(Option option);

  /// <summary>The backend of a project, from its effective options. The same options give the same backend.</summary>
  IdeVerificationBackend Choose(DafnyOptions projectOptions);
}

/// <summary>
/// A language server that knows only the native backend: a project that selects another backend, or gives its
/// settings, is rejected rather than verified natively.
/// </summary>
public sealed class NativeIdeVerificationBackends : IIdeVerificationBackends {
  public bool ServerValuePrevails(Option option) => false;

  public IdeVerificationBackend Choose(DafnyOptions projectOptions) {
    if (VerificationBackendOptions.SelectsB3(projectOptions)) {
      return IdeVerificationBackend.Rejected(VerificationBackendOptions.B3,
        "--verification-backend b3 is not available in this language server");
    }
    if (projectOptions.Get(VerificationBackendOptions.Worker) != null || projectOptions.Get(VerificationBackendOptions.Solver) != null) {
      return IdeVerificationBackend.Rejected(VerificationBackendOptions.Native,
        "--b3-worker and --b3-solver require --verification-backend b3");
    }
    return IdeVerificationBackend.Native;
  }
}
