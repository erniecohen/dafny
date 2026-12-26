using System.Collections.Generic;
using System.Numerics;

namespace Microsoft.Dafny;

/// <summary>
/// Reports integer literals in attributes that are too large for the verifier, which converts them to machine
/// integers, and strings in {:resource_limit} that are not resource counts. The attributes that Dafny generates for
/// {:timeLimitMultiplier}, whose names start with an underscore, are included.
/// </summary>
internal static class IntegerAttributeRanges {
  // Boogie reads its integer attributes as a signed 32-bit integer
  private const long MaxBoogieInteger = int.MaxValue;

  private static readonly Dictionary<string, long> Maximum = new() {
    // Given in seconds, and converted to an unsigned 32-bit number of milliseconds
    ["timeLimit"] = DafnyOptions.MaxTimeLimit,
    ["_timeLimit"] = DafnyOptions.MaxTimeLimit,
    // Given in thousands of resource units
    ["rlimit"] = MaxBoogieInteger / 1000,
    ["_rlimit"] = MaxBoogieInteger,
    ["resource_limit"] = MaxBoogieInteger,
    // The high fuel is by default one more than the low fuel
    ["fuel"] = int.MaxValue - 1,
    ["subsumption"] = MaxBoogieInteger,
    ["testInline"] = MaxBoogieInteger,
    ["vcs_max_cost"] = MaxBoogieInteger,
    ["vcs_max_keep_going_splits"] = MaxBoogieInteger,
    ["vcs_max_splits"] = MaxBoogieInteger,
    ["weight"] = MaxBoogieInteger,
  };

  public static void Check(ErrorReporter reporter, Attributes attribute) {
    if (attribute.Args == null || !Maximum.TryGetValue(attribute.Name, out var maximum)) {
      return;
    }

    foreach (var arg in attribute.Args) {
      if (attribute is { Name: "resource_limit", Args.Count: 1 } && arg.AsStringLiteral() is { } text &&
          !DafnyOptions.TryParseResourceCount(text, out _)) {
        // Verifying with another limit instead would hide the mistake
        reporter.Error(MessageSource.Resolver, arg.Origin,
          $"cannot parse the argument \"{text}\" of {{:resource_limit}} as a resource count (the maximum is {maximum})");
        continue;
      }

      if (attribute is { Name: "rlimit", Args.Count: 1 } &&
          arg is NegationExpression { E: LiteralExpr { Value: BigInteger { Sign: > 0 } magnitude } }) {
        // Unlike the other limits, this one is converted to an unsigned integer before it is found not to be usable
        reporter.Error(MessageSource.Resolver, arg.Origin, $"the argument -{magnitude} of {{:rlimit}} is negative");
        continue;
      }

      if (!TryGetValue(attribute.Name, arg, out var value) || value <= maximum) {
        continue;
      }

      var what = attribute.Name switch {
        "_timeLimit" => $"the time limit that {{:timeLimitMultiplier}} results in, {value} seconds,",
        "_rlimit" => $"the resource limit that {{:timeLimitMultiplier}} results in, {value},",
        _ => $"the argument {value} of {{:{attribute.Name}}}"
      };
      reporter.Error(MessageSource.Resolver, arg.Origin, $"{what} is too large (the maximum is {maximum})");
    }
  }

  private static bool TryGetValue(string name, Expression arg, out BigInteger value) {
    if (name == "resource_limit" && arg.AsStringLiteral() is { } text) {
      var success = DafnyOptions.TryParseResourceCount(text, out var count);
      value = count;
      return success;
    }
    return Expression.IsIntLiteral(arg, out value);
  }
}
