//-----------------------------------------------------------------------------
//
// Copyright (C) Microsoft Corporation.  All Rights Reserved.
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------
using System;
using System.IO;
using System.Diagnostics.Contracts;
using System.Collections.Generic;
using System.Threading;
using System.Threading.Tasks;
using Microsoft.Boogie;
using Microsoft.Extensions.Logging.Abstractions;

namespace Microsoft.Dafny {

  public class DafnyMain {
    public static readonly Dictionary<string, Uri> StandardLibrariesDooUriTarget = new();
    public static readonly Uri StandardLibrariesDooUri = DafnyFile.ExposeInternalUri("DafnyStandardLibraries.dfy",
      new("dllresource://DafnyPipeline/DafnyStandardLibraries.doo"));
    public static readonly Dictionary<string, Uri> CheckedStandardLibrariesDooUriTarget = new();
    public static readonly Uri CheckedStandardLibrariesDooUri = DafnyFile.ExposeInternalUri("DafnyStandardLibraries-checked.dfy",
      new("dllresource://DafnyPipeline/DafnyStandardLibraries-checked.doo"));

    public static Uri StandardLibraryUri(DafnyOptions options, string target = null) {
      var checkedLibrary = DafnyCore.ModularTerminationTrustList.Selected(options) != null ||
                           DafnyCore.ModularTerminationRuntimeTrust.Selected(options) != null;
      return target == null
        ? (checkedLibrary ? CheckedStandardLibrariesDooUri : StandardLibrariesDooUri)
        : (checkedLibrary ? CheckedStandardLibrariesDooUriTarget : StandardLibrariesDooUriTarget)[target];
    }

    /// <summary>
    /// The well-founded orders of --decreases-orders (https://github.com/erniecohen/dafny/issues/245), loaded with the
    /// standard library under that option.  It needs --general-traits=datatype, so it is not part of the standard library itself.
    /// </summary>
    public static readonly Uri StandardLibrariesOrdersInternalUri = new("dllresource://DafnyPipeline/DafnyStandardLibraries-orders.doo");
    public static readonly Uri StandardLibrariesOrdersDooUri = DafnyFile.ExposeInternalUri("DafnyStandardLibraries-orders.dfy",
      StandardLibrariesOrdersInternalUri);

    static DafnyMain() {
      foreach (var target in new[] { "cs", "java", "go", "py", "js", "notarget" }) {
        StandardLibrariesDooUriTarget[target] = DafnyFile.ExposeInternalUri($"DafnyStandardLibraries-{target}.dfy",
          new($"dllresource://DafnyPipeline/DafnyStandardLibraries-{target}.doo"));
        CheckedStandardLibrariesDooUriTarget[target] = DafnyFile.ExposeInternalUri($"DafnyStandardLibraries-checked-{target}.dfy",
          new($"dllresource://DafnyPipeline/DafnyStandardLibraries-checked-{target}.doo"));
      }
    }

    public static void MaybePrintProgram(Program program, string filename, bool afterResolver) {
      if (filename == null) {
        return;
      }

      using var tw = filename == "-" ? program.Options.OutputWriter.StatusWriter() : new StreamWriter(filename);
      var pr = new Printer(tw, program.Options, program.Options.PrintMode);
      pr.PrintProgramLargeStack(program, afterResolver);
    }

    /// <summary>
    /// Returns null on success, or an error string otherwise.
    /// </summary>
    public static async Task<(Program Program, string Error)> ParseCheck(TextReader stdIn,
        IReadOnlyList<DafnyFile /*!*/> /*!*/ files, string /*!*/ programName,
        DafnyOptions options)
    //modifies Bpl.options.XmlSink.*;
    {
      var (program, err) = await Parse(files, programName, options);
      if (err != null) {
        return (program, err);
      }

      return (program, Resolve(program));
    }

    public static async Task<(Program Program, string Error)> Parse(IReadOnlyList<DafnyFile> files,
      string programName, DafnyOptions options) {
      Contract.Requires(programName != null);
      Contract.Requires(files != null);

      ErrorReporter reporter = options.DiagnosticsFormat switch {
        DafnyOptions.DiagnosticsFormats.PlainText => new ConsoleErrorReporter(options),
        DafnyOptions.DiagnosticsFormats.JSON => new JsonConsoleErrorReporter(options),
        _ => throw new ArgumentOutOfRangeException()
      };

      var parseResult = await new ProgramParser(NullLogger<ProgramParser>.Instance, OnDiskFileSystem.Instance).
        ParseFiles(programName, files, reporter, CancellationToken.None);
      var program = parseResult.Program;
      var errorCount = program.Reporter.ErrorCount;
      if (errorCount != 0) {
        return (program, $"{errorCount} parse errors detected in {program.Name}");
      }
      return (program, null);
    }

    public static readonly TaskScheduler LargeThreadScheduler =
      CustomStackSizePoolTaskScheduler.Create(0x10000000, Environment.ProcessorCount);

    public static readonly TaskFactory LargeStackFactory = new(CancellationToken.None,
      TaskCreationOptions.DenyChildAttach, TaskContinuationOptions.None, LargeThreadScheduler);

    public static string Resolve(Program program) {
      if (program.Options.NoResolve || program.Options.NoTypecheck) {
        return null;
      }

      var programResolver = new ProgramResolver(program);
#pragma warning disable VSTHRD002
      LargeStackFactory.StartNew(() => programResolver.Resolve(CancellationToken.None)).Wait();
#pragma warning restore VSTHRD002
      MaybePrintProgram(program, program.Options.DafnyPrintResolvedFile, true);

      var errorCount = program.Reporter.CountExceptVerifierAndCompiler(ErrorLevel.Error);
      if (errorCount != 0) {
        return $"{errorCount} resolution/type errors detected in {program.Name}";
      }

      return null; // success
    }

    public static async Task<(PipelineOutcome Outcome, PipelineStatistics Statistics)> BoogieOnce(
      ErrorReporter errorReporter, DafnyOptions options,
      TextWriter output,
      ExecutionEngine engine,
      string baseFile,
      string moduleName,
      Boogie.Program boogieProgram, string programId) {
      var result = await VerifyOnce(options, output, engine, baseFile, moduleName, boogieProgram, programId);
      return BoogieProgramVerificationReporting.GetNative(result);
    }

    public static async Task<VerificationProgramResult> VerifyOnce(DafnyOptions options,
      TextWriter output, ExecutionEngine engine, string baseFile, string moduleName,
      Boogie.Program boogieProgram, string programId) {
      IVerificationProgramBackend<BoogieProgramVerificationRequest> backend =
        new BoogieProgramVerificationBackend(options, output, engine);
      return await backend.VerifyAsync(BoogieProgramVerificationBackend.CreateModuleRequest(
        options, baseFile, moduleName, boogieProgram, programId));
    }

    public static string BoogieProgramSuffix(string printFile, string suffix) {
      var baseName = Path.GetFileNameWithoutExtension(printFile);
      var dirName = Path.GetDirectoryName(printFile);

      return Path.Combine(dirName, baseName + "_" + suffix + Path.GetExtension(printFile));
    }

    public static bool IsBoogieVerified(PipelineOutcome outcome, PipelineStatistics statistics) {
      return BoogieProgramVerificationReporting.Wrap(outcome, statistics).Succeeded;
    }
  }
}
