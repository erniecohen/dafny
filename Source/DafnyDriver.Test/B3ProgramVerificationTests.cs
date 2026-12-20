using System.Reactive.Linq;
using DafnyB3.Backend;
using Microsoft.Dafny;
using Xunit;
using Bpl = Microsoft.Boogie;

namespace DafnyDriver.Test;

/// <summary>
/// The B3 verification of the compiling commands, where the CLI cannot reach: a module that cannot be prepared,
/// and a work item that ends without a result, are tool errors and never verified.
/// </summary>
public class B3ProgramVerificationTests {
  [Fact]
  public async Task AModuleThatCannotBePreparedIsNotVerified() {
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    options.Set(B3Options.Worker, new FileInfo(Path.Combine(AppContext.BaseDirectory, "DafnyB3.Worker.dll")));
    Assert.Equal(0, Bpl.Parser.Parse("procedure Q(); implementation Q() { assert undeclared == 1; }", "input.bpl",
      out var program));
    var reporter = new BatchErrorReporter(options);
    var result = await B3ProgramVerification.VerifyAsync(options, reporter, [Tuple.Create("M", program)]);
    Assert.False(result.Verified);
    Assert.Equal(1, result.ModuleStatistics["M"].SolverExceptionCount);
    Assert.Equal(0, result.ModuleStatistics["M"].VerifiedCount);
    Assert.Contains("could not prepare module M", Assert.Single(reporter.AllMessages).Message);
  }

  [Theory]
  [InlineData("error")]
  [InlineData("empty")]
  [InlineData("unstarted")]
  [InlineData("incomplete")]
  public async Task AWorkItemWithoutAResultIsAToolError(string ending) {
    var work = new EndingWork(ending);
    var result = await B3ProgramVerification.RunAsync(work);
    Assert.Equal(VerificationOutcome.ToolError, result.Result.Outcome);
    Assert.False(result.Result.IsVerified);
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    var reporter = new BatchErrorReporter(options);
    result.ReportDiagnostics(options, "Q", reporter);
    Assert.Contains("The B3 backend could not verify Q", Assert.Single(reporter.AllMessages).Message);
  }

  private sealed class EndingWork(string ending) : IVerificationWork {
    public VerificationSource Source => new(new VerificationWorkId("Q", 0), Token.NoToken, Token.NoToken);
    public VerificationWorkStatus CacheStatus => new VerificationWorkStale();
    public bool IsIdle => true;
    public IVerificationWork FromSeed(int seed) => this;
    public IObservable<VerificationWorkStatus>? TryRun() => ending switch {
      "error" => Observable.Throw<VerificationWorkStatus>(new InvalidOperationException("broken")),
      "empty" => Observable.Empty<VerificationWorkStatus>(),
      "unstarted" => null,
      _ => Observable.Return<VerificationWorkStatus>(new VerificationWorkRunning())
    };
    public IObservable<VerificationWorkStatus>? TryRunForScheduling() => TryRun();
    public void Cancel() { }
  }
}
