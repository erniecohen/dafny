#nullable enable
using System.Collections.Generic;
using Microsoft.Boogie;

namespace DafnyB3.Backend;

/// <summary>What the B3 lowering does with a Boogie attribute.</summary>
public enum B3Disposition {
  /// <summary>The lowering implements the attribute's meaning where it occurs.</summary>
  Honored,
  /// <summary>
  /// The attribute only names, reports, steers the search, or splits or selects work. Ignoring
  /// it changes no fact the solver may use, except to make B3 check what Boogie would not.
  /// </summary>
  Ignored,
  /// <summary>
  /// The attribute changes meaning in a way the lowering does not model. What carries it is not modeled: an
  /// assumption or axiom is dropped, a check is unsupported, a symbol or variable is left out, and an
  /// implementation, a call or an assignment makes the whole implementation unsupported.
  /// </summary>
  Rejected
}

/// <summary>One row of the disposition table: an attribute, what the lowering does with it, and why.</summary>
public sealed record B3AttributeRule(string Name, B3Disposition Disposition, string Effect);

/// <summary>
/// The disposition of every attribute the lowering accepts: each attribute that Dafny's translation and its
/// prelude emit, and the ones Boogie interprets that they could carry. An attribute that is not in the table
/// is rejected, so an unknown attribute never passes silently.
/// </summary>
public static class B3Attributes {
  private const string Naming = "names or reports a site; no fact depends on it";
  private const string Steering = "steers the solver's search or instantiation; a fact never depends on it";
  private const string Splitting =
    "splits, selects or focuses Boogie's checks; B3 checks every site of the implementation, so at most it checks more";

  public static readonly IReadOnlyDictionary<string, B3AttributeRule> Table = Rows(
    // Honored where they occur.
    new("identity", B3Disposition.Honored,
      "a call of a one-argument function is its argument, only where the program defines the function as the identity"),
    new("inline", B3Disposition.Honored,
      "a call of a function is expanded to its body, in a trigger too, as natively; a call to an inlined procedure makes the implementation unsupported"),
    new("always_assume", B3Disposition.Honored, "a free requires or ensures is assumed only with it, as natively"),
    new("verify", B3Disposition.Honored, "selects implementations exactly as natively"),
    new("include_dep", B3Disposition.Honored,
      "an axiom becomes relevant through any symbol it mentions, as in Boogie's pruning"),
    new("weight", B3Disposition.Honored,
      "the solver gets a quantifier's weight, as natively; it only steers instantiation"),
    new("timeLimit", B3Disposition.Honored,
      "the wall-clock limit in seconds of each obligation of the implementation, in place of the run's, as natively; outside 1 to 600 the implementation is unsupported"),
    new("rlimit", B3Disposition.Honored,
      "the resource limit of each obligation of the implementation, in place of the run's, as natively; 0 is no limit"),
    // Ignored: pruning. Leaving out an axiom that Boogie would keep only weakens what the solver may use.
    new("keep", B3Disposition.Ignored, "forces Boogie's pruning to keep a declaration; B3's relevance may leave it out, which only weakens"),
    // Ignored: naming and reporting.
    new("id", B3Disposition.Ignored, Naming),
    new("verboseName", B3Disposition.Ignored, Naming),
    new("checksum", B3Disposition.Ignored, Naming),
    new("captureState", B3Disposition.Ignored, Naming),
    new("qid", B3Disposition.Ignored, Naming),
    new("skolemid", B3Disposition.Ignored, Naming),
    new("error", B3Disposition.Ignored, Naming),
    new("msg", B3Disposition.Ignored, Naming),
    new("extern", B3Disposition.Ignored, "marks a symbol as implemented elsewhere; no verification meaning"),
    // Ignored: search steering.
    new("never_pattern", B3Disposition.Ignored, Steering),
    new("nopats", B3Disposition.Ignored, Steering),
    new("trigger", B3Disposition.Ignored, "Boogie itself ignores this attribute; the patterns are the quantifier's triggers"),
    new("smt_option", B3Disposition.Ignored, Steering),
    new("subsumption", B3Disposition.Ignored,
      "whether a checked assertion is assumed afterwards; B3 assumes it, which its own proof justifies"),
    new("minimize", B3Disposition.Ignored, "orders counterexamples; the assumption it decorates is kept"),
    new("maximize", B3Disposition.Ignored, "orders counterexamples; the assumption it decorates is kept"),
    // Ignored: splitting and selection of checks.
    new("split_here", B3Disposition.Ignored, Splitting),
    new("split", B3Disposition.Ignored, Splitting),
    new("isolate", B3Disposition.Ignored, Splitting),
    new("focus", B3Disposition.Ignored, Splitting),
    new("partition", B3Disposition.Ignored, Splitting),
    new("vcs_split_on_every_assert", B3Disposition.Ignored, Splitting),
    new("isolate_assertions", B3Disposition.Ignored, Splitting),
    new("allow_path_isolation", B3Disposition.Ignored, Splitting),
    new("vcs_max_cost", B3Disposition.Ignored, Splitting),
    new("vcs_max_keep_going_splits", B3Disposition.Ignored, Splitting),
    new("vcs_max_splits", B3Disposition.Ignored, Splitting),
    new("selective_checking", B3Disposition.Ignored, Splitting),
    new("start_checking_here", B3Disposition.Ignored, Splitting),
    new("testEntry", B3Disposition.Ignored, "test generation only"),
    new("testInline", B3Disposition.Ignored, "test generation only"),
    // Rejected.
    new("builtin", B3Disposition.Rejected, "a symbol with a solver interpretation that the lowering does not model"),
    new("bvbuiltin", B3Disposition.Rejected, "accepted only on a function call with a supported bitvector interpretation and signature"),
    new("ignore", B3Disposition.Rejected, "its effect on what Boogie includes is not modeled"),
    new("assumption", B3Disposition.Rejected, "an assumption variable, whose treatment is not modeled"),
    new("assumption_variable_initialization", B3Disposition.Rejected, "initializes an assumption variable"));

  private static Dictionary<string, B3AttributeRule> Rows(params B3AttributeRule[] rows) {
    var table = new Dictionary<string, B3AttributeRule>();
    foreach (var row in rows) { table.Add(row.Name, row); }
    return table;
  }

  public static B3Disposition Disposition(string name) =>
    Table.TryGetValue(name, out var rule) ? rule.Disposition : B3Disposition.Rejected;

  /// <summary>Whether the attributes split, select or focus Boogie's checks (the rows whose effect is splitting).</summary>
  public static bool Splits(QKeyValue? attributes) {
    for (var attribute = attributes; attribute != null; attribute = attribute.Next) {
      // Boogie's structured translation puts {:partition} on the assumptions of every branch and loop guard, for its
      // variable dependence analysis. It splits nothing.
      if (attribute.Key != "partition" && Table.TryGetValue(attribute.Key, out var rule) && rule.Effect == Splitting) {
        return true;
      }
    }
    return false;
  }

  /// <summary>Why the attributes make what carries them unsupported, or null when every one is honored or ignored.</summary>
  public static string? Rejection(QKeyValue? attributes, QKeyValue? interpretedBuiltin = null) {
    for (var attribute = attributes; attribute != null; attribute = attribute.Next) {
      if (attribute != interpretedBuiltin && Disposition(attribute.Key) == B3Disposition.Rejected) {
        return Table.ContainsKey(attribute.Key)
          ? $"the attribute {{:{attribute.Key}}} ({Table[attribute.Key].Effect})"
          : $"the unknown attribute {{:{attribute.Key}}}";
      }
    }
    return null;
  }
}
