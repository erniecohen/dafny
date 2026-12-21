// The worker's entry point into the checked B3 snapshot. It runs the same front end as B3's own
// driver (parse, resolve, type check, static consistency) before verifying exactly one procedure,
// and returns B3's structured report instead of relying on printed diagnostics.
module B3Unit {
  import opened Std.Wrappers
  import Parser
  import SB = Std.Parsers.StringBuilders
  import Resolver
  import TypeChecker
  import StaticConsistency
  import Verifier

  method VerifyUnit(source: string, unit: string) returns (r: Result<Verifier.UnitReport, string>) {
    var parsed := SB.Apply(Parser.TopLevel, source);
    var raw :- match parsed {
      case ParseSuccess(value, _) => Success(value)
      case ParseFailure(_, data) => Failure("B3 could not parse the unit: " + data.message)
    };
    var b3 :- Resolver.Resolve(raw);
    var outcome := TypeChecker.TypeCheck(b3);
    if outcome.IsFailure() {
      return Failure(outcome.error);
    }
    outcome := StaticConsistency.CheckConsistent(b3);
    if outcome.IsFailure() {
      return Failure(outcome.error);
    }
    // No command-line options: no solver logging, no alternative solver, nothing printed beyond
    // B3's own diagnostics.
    r := Verifier.VerifyUnit(b3, unit, map[]);
  }
}
