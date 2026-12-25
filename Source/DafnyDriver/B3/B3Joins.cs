#nullable enable
using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Text.RegularExpressions;

namespace DafnyB3.Backend;

/// <summary>
/// Rewrites an emitted procedure body so that its paths join again after a branch (issue 806).
///
/// B3 explores each arm of a branch with the whole rest of the program as its continuation, so <c>n</c> branches in a row
/// before the check give up to <c>2^n</c> goals. The joined form has no branch. A fresh Boolean, the path predicate,
/// stands for each arm and each join, and the arms follow one another:
/// - the predicate of an arm implies the predicate of the point before the branch, and the arm's guard;
/// - in the arm, <c>assume A</c> becomes <c>assume p ==> A</c>, and <c>check C</c> becomes <c>check p ==> C</c>;
/// - an assignment stays as it is. A later arm that needs the value from before the branch gets it back from a copy;
/// - the predicate of the join implies that one of the arms' ends was reached, and each variable that the arms leave with
///   different values becomes arbitrary, and equal to its value at the end of each arm whose predicate holds.
///
/// No violation is lost: given an execution that violates the check, make exactly the predicates on its path true. The
/// guarded assumptions on the other arms then say nothing, the assignments there define values that nothing else
/// constrains (every B3 expression has a value), and the check's <c>p ==> C</c> is false.
///
/// None is invented: where the predicate of a join holds, so does that of one of its edges, and with it everything that
/// was assumed on the way there and the values that arrive from there. By induction, the assumptions contain those of one
/// whole path. That is why each edge equates all the variables, and why no variable is merged by itself.
///
/// The body only moves forward and each of its lines is run at most once, so a variable that no later line mentions needs
/// neither a copy nor a value.
/// </summary>
public static class B3Joins {
  private const string Assume = "assume ";
  private const string Check = "check ";
  private const string Reinit = "reinit ";
  private const string Becomes = " := ";

  private enum Kind { Statement, Branch }

  /// <summary>
  /// A statement, or a branch with its arms. <paramref name="Start"/> and <paramref name="End"/> are its first and last
  /// lines. <paramref name="Assigned"/> has the variables it may change.
  /// </summary>
  private sealed record Node(Kind Kind, string Text, int Start, int End, IReadOnlyList<Arm> Arms, IReadOnlySet<string> Assigned);

  /// <summary>The statements of an arm. <paramref name="Start"/> is the line before the first.</summary>
  private sealed record Arm(int Start, IReadOnlyList<Node> Nodes) {
    public IReadOnlySet<string> Assigned { get; } = Nodes.SelectMany(node => node.Assigned).ToHashSet();
  }

  /// <summary>
  /// The body in joined form, if B3 would ask the solver more than <paramref name="threshold"/> questions about
  /// <paramref name="body"/>; otherwise, or with a negative threshold, <paramref name="body"/> itself. The body's names
  /// are unique, as those of the emitter of <see cref="B3Lowering"/> are: the result declares all of them in one block.
  /// </summary>
  public static IReadOnlyList<string> Apply(IReadOnlyList<string> body, int threshold) {
    if (threshold < 0) { return body; }
    if (Parse(body) is not { } nodes || Goals(nodes) <= threshold) { return body; }
    return new Joiner(body).Join(nodes);
  }

  /// <summary>The number of goals B3 makes of <paramref name="body"/>: how many paths there are to each check, in all.</summary>
  public static BigInteger Goals(IReadOnlyList<string> body) =>
    Goals(Parse(body) ?? throw new NotSupportedException("this B3 body has jumps"));

  private static BigInteger Goals(IReadOnlyList<Node> body) {
    var goals = BigInteger.Zero;

    // How many paths reach the end of the list, given how many reach its start.
    BigInteger Count(IReadOnlyList<Node> nodes, BigInteger paths) {
      foreach (var node in nodes) {
        if (node.Kind == Kind.Branch) {
          paths = node.Arms.Aggregate(BigInteger.Zero, (sum, arm) => sum + Count(arm.Nodes, paths));
        } else if (node.Text.StartsWith(Check)) {
          goals += paths;
        }
      }
      return paths;
    }

    Count(body, BigInteger.One);
    return goals;
  }

  /// <summary>Whether the line is a statement that changes a variable, and which.</summary>
  private static string? Target(string line) =>
    line.StartsWith(Reinit) ? line[Reinit.Length..]
    : Regex.Match(line, @"^([^\s:]+) := ") is { Success: true } match ? match.Groups[1].Value : null;

  /// <summary>The body's statements and branches, or null if it has a jump.</summary>
  private static IReadOnlyList<Node>? Parse(IReadOnlyList<string> body) {
    var next = 0;
    var jumps = false;

    Arm List() {
      var start = next - 1;
      var nodes = new List<Node>();
      while (next < body.Count && body[next].Trim() is var line && !line.StartsWith('}')) {
        var first = next++;
        if (!line.EndsWith('{')) {
          jumps |= line == "return" || line.StartsWith("exit ") || line.EndsWith(": {}");
          nodes.Add(new Node(Kind.Statement, line, first, first, [], Target(line) is { } target ? new HashSet<string> { target } : []));
          continue;
        }
        jumps |= line.EndsWith(": {");
        var arms = new List<Arm> { List() };
        while (next < body.Count && body[next].Trim() is "} else {" or "} or {") {
          next++;
          arms.Add(List());
        }
        if (next == body.Count) { throw new InvalidOperationException($"unclosed B3 block: {line}"); }
        nodes.Add(new Node(Kind.Branch, line, first, next++, arms,
          arms.SelectMany(arm => arm.Assigned).ToHashSet()));
      }
      return new Arm(start, nodes);
    }

    var result = List().Nodes;
    if (next != body.Count) { throw new InvalidOperationException("unbalanced B3 block"); }
    return jumps ? null : result;
  }

  private sealed class Joiner(IReadOnlyList<string> body) {
    private static readonly Regex Identifier = new(@"[A-Za-z%][A-Za-z0-9_$.%]*");

    /// <summary>The end of an arm: its predicate, and the version and a copy of each variable that is joined.</summary>
    private sealed record Edge(string Path, IReadOnlyDictionary<string, (int Version, string Copy)> Values);

    private readonly List<string> output = [];
    private readonly Dictionary<string, int> lastMention = Mentions(body);
    private readonly Dictionary<string, string> types = [];
    // Which of the values it has had each variable has now. Equal versions are equal values.
    private readonly Dictionary<string, int> versions = [];
    private readonly Dictionary<int, string> copies = [];
    private int nextVersion;
    private int nextPath;

    public List<string> Join(IReadOnlyList<Node> nodes) {
      List(nodes, null);
      return output;
    }

    /// <summary>The last line that mentions each name, as a value or as the target of an assignment.</summary>
    private static Dictionary<string, int> Mentions(IReadOnlyList<string> body) {
      var result = new Dictionary<string, int>();
      for (var i = 0; i < body.Count; i++) {
        foreach (Match match in Identifier.Matches(body[i])) { result[match.Value] = i; }
      }
      return result;
    }

    private void Line(string text) => output.Add("  " + text);

    private void Assumption(string? path, string condition) =>
      Line(path == null ? $"{Assume}{condition}" : $"{Assume}({path} ==> ({condition}))");

    private string NewPath() {
      var path = B3Names.Generated("path", nextPath++);
      Line($"var {path}: bool");
      return path;
    }

    /// <summary>
    /// The variables of <paramref name="assigned"/> that a line after <paramref name="line"/> mentions. One that is not
    /// declared yet is declared among the lines that assign it, and is of no interest to the others.
    /// </summary>
    private IEnumerable<string> LiveAfter(IEnumerable<string> assigned, int line) =>
      assigned.Where(name => versions.ContainsKey(name) && lastMention[name] > line).Order(StringComparer.Ordinal);

    private void Changed(string variable) => versions[variable] = nextVersion++;

    /// <summary>A name for the value the variable has now.</summary>
    private (int Version, string Copy) Save(string variable) {
      var version = versions[variable];
      if (!copies.TryGetValue(version, out var copy)) {
        copies[version] = copy = B3Names.Generated("saved", copies.Count);
        Line($"val {copy}: {types[variable]} := {variable}");
      }
      return (version, copy);
    }

    private void Restore(string variable, (int Version, string Copy) value) {
      if (versions[variable] == value.Version) { return; }
      Line($"{variable} := {value.Copy}");
      versions[variable] = value.Version;
    }

    /// <summary>
    /// Emits the statements, of which <paramref name="path"/> says whether they are run (null: they are). Returns the
    /// predicate for the point after them.
    /// </summary>
    private string? List(IReadOnlyList<Node> nodes, string? path) {
      foreach (var node in nodes) {
        if (node.Kind == Kind.Branch) {
          path = Branch(node, path);
        } else {
          Statement(node, path);
        }
      }
      return path;
    }

    private void Statement(Node node, string? path) {
      var line = node.Text;
      if (path != null && line.StartsWith(Assume)) {
        Assumption(path, line[Assume.Length..]);
        return;
      }
      if (path != null && line.StartsWith(Check)) {
        Line($"{Check}({path} ==> ({line[Check.Length..]}))");
        return;
      }
      Line(line);
      if (Target(line) is { } target) {
        Changed(target);
      } else if (Regex.Match(line, "^(?:var|val) ([^:]+): (.*)$") is { Success: true } declaration) {
        var variable = declaration.Groups[1].Value;
        if (!types.TryAdd(variable, declaration.Groups[2].Value.Split(Becomes)[0])) {
          throw new InvalidOperationException($"{variable} is declared twice in one B3 body");
        }
        Changed(variable);
      }
    }

    private string? Branch(Node node, string? path) {
      // What an arm changes and a later line can see. The next arm starts with the values from before the branch.
      var before = new Dictionary<string, (int Version, string Copy)>();
      for (var i = 1; i < node.Arms.Count; i++) {
        foreach (var name in LiveAfter(node.Arms[i - 1].Assigned, node.Arms[i].Start)) { before[name] = Save(name); }
      }
      var joined = LiveAfter(node.Assigned, node.End).ToList();
      var guard = node.Text.StartsWith("if ") ? node.Text["if ".Length..^" {".Length] : null;
      var paths = node.Arms.Select(_ => NewPath()).ToList();
      for (var i = 0; i < paths.Count; i++) {
        if (path != null) { Line($"{Assume}({paths[i]} ==> {path})"); }
        if (guard != null) { Assumption(paths[i], i == 0 ? guard : $"!({guard})"); }
      }
      var edges = new List<Edge>();
      for (var i = 0; i < paths.Count; i++) {
        foreach (var name in LiveAfter(before.Keys, node.Arms[i].Start)) { Restore(name, before[name]); }
        var end = List(node.Arms[i].Nodes, paths[i])!;
        edges.Add(new Edge(end, joined.ToDictionary(name => name, Save)));
      }
      return Meet(edges, joined);
    }

    /// <summary>The point where all of the edges lead, and nothing else does.</summary>
    private string Meet(List<Edge> edges, List<string> joined) {
      if (edges is [var only]) {
        foreach (var name in joined) { Restore(name, only.Values[name]); }
        return only.Path;
      }
      var path = NewPath();
      Line($"{Assume}({path} ==> ({string.Join(" || ", edges.Select(edge => edge.Path))}))");
      foreach (var name in joined) {
        if (edges.Select(edge => edge.Values[name].Version).Distinct().Count() == 1) {
          Restore(name, edges[0].Values[name]);
          continue;
        }
        Line($"{Reinit}{name}");
        Changed(name);
        foreach (var edge in edges) { Line($"{Assume}({edge.Path} ==> ({name} == {edge.Values[name].Copy}))"); }
      }
      return path;
    }
  }
}
