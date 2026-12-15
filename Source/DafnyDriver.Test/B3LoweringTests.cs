using System.Diagnostics;
using DafnyB3;
using DafnyB3.Backend;
using Microsoft.Dafny;
using Xunit;
using Bpl = Microsoft.Boogie;

namespace DafnyDriver.Test;

/// <summary>
/// Controls for the B3 lowering on hand-written Boogie, for what Dafny's translation never emits but the
/// lowering must still get right: each program goes through the lowering, the B3 worker and the pinned
/// Z3, and is compared with what Boogie itself concludes.
/// </summary>
public class B3LoweringTests {
  /// <summary>
  /// A call constrains its outputs by the callee's formals, as Boogie does, never by the where clause of
  /// the caller's target. Boogie fails the assertion: P promises nothing about r. A lowering that kept x
  /// (no havoc) would prove it too, from the where clause assumed on entry.
  /// </summary>
  [Fact]
  public async Task ACallOutputIsConstrainedByTheCalleeNotByTheCallersWhereClause() {
    const string caller = "procedure Q(); implementation Q() { var x: int where x >= 0; call x := P(); assert x >= 0; }";
    Assert.Equal(VerificationOutcome.Failed, await Verify("procedure P() returns (r: int);\n" + caller));
    // The callee's own where clause is assumed.
    Assert.Equal(VerificationOutcome.Verified, await Verify("procedure P() returns (r: int where r >= 0);\n" + caller));
  }

  /// <summary>An axiom the fragment cannot lower is dropped whole, never weakened to a part of it.</summary>
  [Fact]
  public async Task AnAxiomWithAnUnlowerableAntecedentIsDroppedWhole() {
    const string program = "function F(x: int): int;\nconst M: [int]int;\naxiom {0} ==> F(1) == 1;\n" +
                           "procedure Q(); implementation Q() { assert F(1) == 1; }";
    Assert.Equal(VerificationOutcome.Failed, await Verify(program.Replace("{0}", "M[0] == 0")));
    // Control: the same axiom with a lowerable antecedent is used.
    Assert.Equal(VerificationOutcome.Verified, await Verify(program.Replace("{0}", "0 == 0")));
  }

  /// <summary>{:identity} is trusted only where the program defines the function as the identity.</summary>
  [Fact]
  public async Task TheIdentityAttributeAloneIsNotTrusted() {
    const string check = "\nprocedure Q(); implementation Q() { assert G(1) == 1; }";
    Assert.Equal(VerificationOutcome.Failed, await Verify("function {:identity} G(x: int): int;" + check));
    Assert.Equal(VerificationOutcome.Failed,
      await Verify("function {:identity} G(x: int): int;\naxiom (forall x: int :: G(x) >= x);" + check));
    Assert.Equal(VerificationOutcome.Verified,
      await Verify("function {:identity} G(x: int): int;\naxiom (forall x: int :: G(x) == x);" + check));
    Assert.Equal(VerificationOutcome.Verified, await Verify("function {:identity} G(x: int): int { x }" + check));
  }

  private static async Task<VerificationOutcome> Verify(string text) {
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    Assert.Equal(0, Bpl.Parser.Parse(text, "input.bpl", out var program));
    Assert.Equal(0, program.Resolve(options));
    Assert.Equal(0, program.Typecheck(options));
    var configuration = new B3Configuration(new WorkerCommand(Dotnet,
      [Path.Combine(AppContext.BaseDirectory, "DafnyB3.Worker.dll"), "--protocol-v2", "--solver", Z3,
        "--goal-deadline-seconds", "60"]), 60, null);
    var implementation = Assert.Single(B3VerificationBackend.SelectedImplementations(options, program));
    var result = await new B3VerificationWork(options, configuration, program, implementation)
      .RunAsync(CancellationToken.None);
    Assert.Null(result.Unsupported);
    return result.Outcome;
  }

  private static string Dotnet => Environment.GetEnvironmentVariable("DOTNET_HOST_PATH") is { Length: > 0 } host
    ? host : Process.GetCurrentProcess().MainModule!.FileName;

  private static string Z3 => Path.Combine(AppContext.BaseDirectory, "z3", "bin",
    "z3-5.1.0" + (OperatingSystem.IsWindows() ? ".exe" : ""));
}
