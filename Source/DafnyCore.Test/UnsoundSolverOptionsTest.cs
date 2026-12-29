using Microsoft.Dafny;

namespace DafnyCore.Test;

/// <summary>
/// The spellings of a prover option that select Z3's int-blasting bit-vector solver, which can prove
/// false assertions (https://github.com/erniecohen/dafny/issues/618), and the ones that do not.
/// </summary>
public class UnsoundSolverOptionsTest {
  [Theory]
  [InlineData("O:smt.bv.solver=2")]
  [InlineData("smt.bv.solver=2")]
  [InlineData("o:smt.bv.solver=2")]
  [InlineData("O:SMT.BV.SOLVER=2")]
  [InlineData("O:Smt.Bv.Solver=2")]
  [InlineData(" O:smt.bv.solver = 2 ")]
  [InlineData("O::smt.bv.solver=2")]
  [InlineData("O:smt.bv.solver=02")]
  [InlineData("O:smt.bv.solver=\"2\"")]
  [InlineData("O:smt.bv.solver=2.0")]
  [InlineData("O:smt.bv.solver=#x2")]
  [InlineData("O:smt.bv.solver=#X02")]
  [InlineData("O:smt.bv.solver=#b10")]
  [InlineData("O:smt.bv.solver=two")]
  [InlineData("O:smt.bv.solver=")]
  [InlineData("O:smt.bv.solver=-2")]
  [InlineData("O:smt.bv.solver=2.5")]
  [InlineData("O:smt.bv.solver=4294967298")] // Z3 keeps the low 32 bits
  [InlineData("C:smt.bv.solver=2")]
  [InlineData("c:smt.bv.solver=2")]
  [InlineData("C:SMT.Bv.Solver=02")]
  [InlineData("C::smt.bv.solver=2")]
  [InlineData("C: smt.bv.solver=2 ")]
  [InlineData("C:-nw smt.bv.solver=2")]
  [InlineData("C:smt.bv.solver=1\tsmt.bv.solver=2 -v:0")]
  [InlineData("C:\"smt.bv.solver=2\"")]
  [InlineData("C:smt.bv.\"solver\"=2")]
  [InlineData("C:smt.bv.solver=4294967298")]
  [InlineData("C:smt.bv.solver=two")]
  [InlineData("C:smt.bv.solver=")]
  [InlineData("\u200dC:smt.bv.solver=2")] // Boogie's test for the prefix ignores the first character
  [InlineData("\u200dO:smt.bv.solver=2")]
  [InlineData("\0C:smt.bv.solver=2")]
  public void SelectsTheIntBlastingSolver(string option) {
    Assert.True(UnsoundSolverOptions.SelectsIntBlastingBvSolver(option), option);
  }

  [Theory]
  [InlineData("O:smt.bv.solver=0")]
  [InlineData("O:smt.bv.solver=1")]
  [InlineData("O:smt.bv.solver=3")]
  [InlineData("O:smt.bv.solver=12")]
  [InlineData("O:smt.bv.solver=20")]
  [InlineData("O:smt.bv.solver=#x12")]
  [InlineData("O:smt.bv.solver=#b1")]
  [InlineData("O:smt.bv.solver=1.0")]
  [InlineData("O:smt.arith.solver=2")]
  [InlineData("O:sat.bv.solver=2")]
  [InlineData("O:smt.bv.solvers=2")]
  [InlineData("O:smt.bv.enable_int2bv=true")]
  [InlineData("PROVER_PATH=/z3/smt.bv.solver=2")]
  [InlineData("SOLVER=z3")]
  [InlineData("O:smt.bv.solver")]
  [InlineData("O:smt.qi.eager_threshold=30")]
  [InlineData("O:smt.qi.eager_threshold=30.5")]
  [InlineData("O:smt.refine_inj_axioms=true")]
  [InlineData("O::smt.arith.solver=2")]
  [InlineData("O:trace_file_name=\"a b.log\"")]
  [InlineData("O:smt.bv.solver=4294967297")]
  [InlineData("C:")]
  [InlineData("C:-v:0")]
  [InlineData("C:-T:100 -memory:4000 -nw")]
  [InlineData("C:--st")]
  [InlineData("C:smt.bv.solver=0")]
  [InlineData("C:smt.bv.solver=1")]
  [InlineData("C:smt.bv.solver=12")]
  [InlineData("C:smt.arith.solver=2")]
  [InlineData("C::smt.arith.solver=2 smt.random_seed=3 smt.qi.eager_threshold=30.5 auto_config=false")]
  [InlineData("C:sat.bv.solver=2")]
  [InlineData("LOGIC=ALL")]
  [InlineData("LOGIC:QF_BV")]
  [InlineData("LOGIC=")]
  [InlineData("LOG_FILE=/tmp/a b (1).smt2")]
  [InlineData("PROVER_PATH=/a b/(z3)")]
  [InlineData("BATCH_MODE=true")]
  [InlineData("VERBOSITY=1")]
  public void DoesNotSelectTheIntBlastingSolver(string option) {
    Assert.False(UnsoundSolverOptions.SelectsIntBlastingBvSolver(option), option);
    Assert.False(UnsoundSolverOptions.HasUnreadableForm(option), option);
    Assert.Empty(UnsoundSolverOptions.Find([option]));
  }

  /// <summary>
  /// Forms in which an option can give Z3 commands or files that the check does not read
  /// (https://github.com/erniecohen/dafny/issues/970).
  /// </summary>
  [Theory]
  [InlineData("C:commands.smt2")]
  [InlineData("C:/tmp/commands.smt2 --")]
  [InlineData("C:-- commands.smt2")]
  [InlineData("C:--")]
  [InlineData("C:-file:commands.smt2")]
  [InlineData("C:--file:commands.smt2")]
  [InlineData("C:@arguments")]
  [InlineData("C:a=b.smt2")]
  [InlineData("C:a=b/c")]
  [InlineData("C:/smt.arith.solver=2")]
  [InlineData("C:tactic.default_tactic=(using-params")]
  [InlineData("C:\"-v:0\"")]
  [InlineData("C:\"-v:0")]
  [InlineData("C:-v:0\\")]
  [InlineData("O:smt.arith.solver=2) (set-option :smt.bv.solver 2")]
  [InlineData("O:smt.arith.solver=2)(set-option")]
  [InlineData("O:smt.arith.solver 2) (set-option :smt.random_seed=2")]
  [InlineData("O:smt.arith.solver=2 ;")]
  [InlineData("O:smt.arith.solver=|2|")]
  [InlineData("O:tactic.default_tactic=\"(using-params smt :bv.solver 2)\"")]
  [InlineData("O:trace_file_name=\"a\" \"b\"")]
  [InlineData("LOGIC=ALL) (set-option :smt.bv.solver 2")]
  [InlineData("LOGIC:ALL)(exit")]
  [InlineData("\u200dLOGIC=ALL) (exit")]
  public void RejectsAFormThatItDoesNotRead(string option) {
    Assert.True(UnsoundSolverOptions.HasUnreadableForm(option), option);
    Assert.Equal([option], UnsoundSolverOptions.Find([option]));
  }

  [Fact]
  public void FindsEachOffendingOptionOnce() {
    var found = UnsoundSolverOptions.Find(["O:smt.arith.solver=2", "O:smt.bv.solver=2", "O:smt.bv.solver=2", "O:smt.bv.solver=1"]);
    Assert.Equal(["O:smt.bv.solver=2"], found);
  }
}
