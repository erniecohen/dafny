using Microsoft.Dafny.LanguageServer.Language.Symbols;
using Microsoft.Extensions.Configuration;
using Microsoft.Extensions.DependencyInjection;
using Microsoft.Extensions.Logging;
using Microsoft.Extensions.Options;
using OmniSharp.Extensions.LanguageServer.Server;
using System;
using System.Threading;
using System.Threading.Tasks;
using Microsoft.Dafny.LanguageServer.Workspace;
using Microsoft.Dafny.LanguageServer.Workspace.ChangeProcessors;

namespace Microsoft.Dafny.LanguageServer.Language {
  /// <summary>
  /// Extension methods to register the dafny language services to the language server implementation.
  /// </summary>
  public static class LanguageServerExtensions {
    /// <summary>
    /// Registers all services necessary to manage the dafny language.
    /// </summary>
    /// <param name="options">The language server where the workspace services should be registered to.</param>
    /// <param name="configuration">The language server configuration.</param>
    /// <returns>The language server enriched with the dafny workspace services.</returns>
    public static LanguageServerOptions WithDafnyLanguage(this LanguageServerOptions options) {
      return options.WithServices(services => services.WithDafnyLanguage());
    }

    private static IServiceCollection WithDafnyLanguage(this IServiceCollection services) {
      return services
        .AddSingleton<IDafnyParser>(serviceProvider => new DafnyLangParser(
          serviceProvider.GetRequiredService<DafnyOptions>(),
          serviceProvider.GetRequiredService<IFileSystem>(),
          serviceProvider.GetRequiredService<TelemetryPublisherBase>(),
          serviceProvider.GetRequiredService<ILogger<DafnyLangParser>>(),
          serviceProvider.GetRequiredService<ILogger<CachingParser>>()))
        .AddSingleton<ISymbolResolver, DafnyLangSymbolResolver>()
        .AddSingleton<CreateIdeStateObserver>(serviceProvider => compilation =>
          new IdeStateObserver(serviceProvider.GetRequiredService<ILogger<IdeStateObserver>>(),
            serviceProvider.GetRequiredService<TelemetryPublisherBase>(),
            serviceProvider.GetRequiredService<INotificationPublisher>(),
            compilation))
        .AddSingleton(CreateVerifier)
        .AddSingleton<IIdeVerificationBackends, NativeIdeVerificationBackends>()
        .AddSingleton<CreateCompilation>(serviceProvider => (engine, compilation) => {
          var backend = serviceProvider.GetRequiredService<IIdeVerificationBackends>().Choose(compilation.Options);
          if (!backend.IsNative || backend.Errors.Count != 0) {
            // A rejected project reports its errors before it parses, so it never reaches verification; if it did,
            // it would fail rather than verify with another backend.
            return new Compilation(
              serviceProvider.GetRequiredService<ILogger<Compilation>>(),
              serviceProvider.GetRequiredService<IFileSystem>(),
              serviceProvider.GetRequiredService<ITextDocumentLoader>(),
              serviceProvider.GetRequiredService<IProgramVerifier>(),
              compilation,
              backend.Errors.Count == 0 && backend.CreateRequest != null ? backend.CreateRequest
                : (_, _) => throw new InvalidOperationException(
                  $"The project cannot verify: {string.Join("; ", backend.Errors)}"));
          }
          return new Compilation(
          serviceProvider.GetRequiredService<ILogger<Compilation>>(),
          serviceProvider.GetRequiredService<IFileSystem>(),
          serviceProvider.GetRequiredService<ITextDocumentLoader>(),
          serviceProvider.GetRequiredService<IProgramVerifier>(),
          compilation,
          (resolution, module) => BoogieVerificationBackend.CreateRequest(engine, resolution, module) with {
            RequiresNativeTasks = true,
            AcceptsCachedIdeReports = resolution.ResolvedProgram.Options.Get(CommonOptionBag.PersistentIdeReports)
          },
          work => BoogieVerificationBackend.ReleasePrograms(engine, work)
          );
        })
        .AddSingleton<ISymbolTableFactory, SymbolTableFactory>()
        .AddSingleton<IGhostStateDiagnosticCollector, GhostStateDiagnosticCollector>();
    }

    private static IProgramVerifier CreateVerifier(IServiceProvider serviceProvider) {
      return new DafnyProgramVerifier(
        serviceProvider.GetRequiredService<ILogger<DafnyProgramVerifier>>()
      );
    }
  }
}
