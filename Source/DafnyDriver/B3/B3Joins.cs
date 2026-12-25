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
/// A labeled block ends in such a join too, with an edge for every <c>exit</c> to its label and one for its end. A path that
/// returns, as one cut at a loop's back edge does, has no edge anywhere, and where no edge leads the program ends.
///
/// Several implicit returns can lead to the same check, each through a label that says which one it is, and the worker
/// reports the last label before a goal that fails. The joined form keeps, for each of those labels, the condition that it
/// was the last on the path, and repeats the check under each label with its condition: a goal for each such return.
///
/// The body only moves forward and each of its lines is run at most once, so a variable that no later line mentions needs
/// neither a copy nor a value.
/// </summary>
public static class B3Joins {
  private const string Assume = "assume ";
  private const string Check = "check ";
  private const string Reinit = "reinit ";
  private const string Becomes = " := ";

  private const string Exit = "exit ";
  private const string Return = "return";
  private const string Opens = ": {";

  private enum Kind { Statement, Exit, Return, Marker, Branch, Label }

  /// <summary>
  /// A statement, a branch with its arms, or a labeled block, which has one. <paramref name="Start"/> and <paramref name="End"/> are its first and last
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
    var nodes = Parse(body);
    return Goals(nodes) <= threshold ? body : new Joiner(body).Join(nodes);
  }

  /// <summary>The number of goals B3 makes of <paramref name="body"/>: how many paths there are to each check, in all.</summary>
  public static BigInteger Goals(IReadOnlyList<string> body) => Goals(Parse(body));

  private static BigInteger Goals(IReadOnlyList<Node> body) {
    var goals = BigInteger.Zero;
    var exits = new Dictionary<string, BigInteger>();

    // How many paths reach the end of the list, given how many reach its start.
    BigInteger Count(IReadOnlyList<Node> nodes, BigInteger paths) {
      foreach (var node in nodes) {
        switch (node.Kind) {
          case Kind.Branch:
            paths = node.Arms.Aggregate(BigInteger.Zero, (sum, arm) => sum + Count(arm.Nodes, paths));
            break;
          case Kind.Label:
            exits.Add(node.Text, BigInteger.Zero);
            paths = Count(node.Arms[0].Nodes, paths) + exits[node.Text];
            exits.Remove(node.Text);
            break;
          case Kind.Exit:
            exits[node.Text] += paths;
            return BigInteger.Zero;
          case Kind.Return:
            return BigInteger.Zero;
          default:
            if (node.Text.StartsWith(Check)) { goals += paths; }
            break;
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

  /// <summary>The body's statements. The text of an <c>exit</c> and of a labeled block is the label.</summary>
  private static IReadOnlyList<Node> Parse(IReadOnlyList<string> body) {
    var next = 0;

    Arm List() {
      var start = next - 1;
      var nodes = new List<Node>();
      while (next < body.Count && body[next].Trim() is var line && !line.StartsWith('}')) {
        var first = next++;
        if (!line.EndsWith('{')) {
          var kind = line == Return ? Kind.Return : line.StartsWith(Exit) ? Kind.Exit : line.EndsWith(": {}") ? Kind.Marker : Kind.Statement;
          nodes.Add(new Node(kind, kind == Kind.Exit ? line[Exit.Length..] : line, first, first, [],
            Target(line) is { } target ? new HashSet<string> { target } : []));
          continue;
        }
        var arms = new List<Arm> { List() };
        while (next < body.Count && body[next].Trim() is "} else {" or "} or {") {
          next++;
          arms.Add(List());
        }
        if (next == body.Count) { throw new InvalidOperationException($"unclosed B3 block: {line}"); }
        var isLabel = line.EndsWith(Opens);
        nodes.Add(new Node(isLabel ? Kind.Label : Kind.Branch, isLabel ? line[..^Opens.Length] : line, first, next++, arms,
          arms.SelectMany(arm => arm.Assigned).ToHashSet()));
      }
      return new Arm(start, nodes);
    }

    var result = List().Nodes;
    if (next != body.Count) { throw new InvalidOperationException("unbalanced B3 block"); }
    return result;
  }

  private sealed class Joiner(IReadOnlyList<string> body) {
    private static readonly Regex Identifier = new(@"[A-Za-z%][A-Za-z0-9_$.%]*");

    /// <summary>
    /// A point that some path reaches, with its predicate, or null where every path so far is at this point, and the
    /// markers of implicit returns that can be the last on the way.
    /// </summary>
    private sealed record Point(string? Path, IReadOnlyList<Source> Sources);

    /// <summary>
    /// The paths on which <paramref name="Marker"/> is the last marker, or on which there is none. Where the point is reached
    /// and <paramref name="Condition"/> holds, it is reached on one of these; without a condition it always is.
    /// </summary>
    private sealed record Source(string? Marker, string? Condition);

    /// <summary>
    /// The end of an arm, or a jump to the end of a block, with the version and a copy of each variable that is joined.
    /// </summary>
    private sealed record Edge(Point From, IReadOnlyDictionary<string, (int Version, string Copy)> Values);

    private readonly List<string> output = [];
    private readonly Dictionary<string, int> lastMention = Mentions(body);
    private readonly Dictionary<string, string> types = [];
    // Which of the values it has had each variable has now. Equal versions are equal values.
    private readonly Dictionary<string, int> versions = [];
    private readonly Dictionary<int, string> copies = [];
    // The labels of the enclosing blocks, with the variables their ends join and the edges found so far.
    private readonly Dictionary<string, (IReadOnlyList<string> Joined, List<Edge> Edges)> labels = [];
    private int nextVersion;
    private int nextPath;

    public List<string> Join(IReadOnlyList<Node> nodes) {
      List(nodes, new Point(null, [new Source(null, null)]));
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
    /// Emits the statements that start at <paramref name="point"/>. Returns the point after them, or null if no path gets
    /// there.
    /// </summary>
    private Point? List(IReadOnlyList<Node> nodes, Point point) {
      foreach (var node in nodes) {
        switch (node.Kind) {
          case Kind.Return:
            return null;
          case Kind.Exit:
            var (joined, edges) = labels[node.Text];
            edges.Add(EdgeFrom(point, joined));
            return null;
          case Kind.Statement:
            Statement(node, point);
            break;
          case Kind.Marker:
            point = point with { Sources = [new Source(node.Text, null)] };
            break;
          default:
            if ((node.Kind == Kind.Label ? Label(node, point) : Branch(node, point)) is not { } next) { return null; }
            point = next;
            break;
        }
      }
      return point;
    }

    private Edge EdgeFrom(Point point, IReadOnlyList<string> joined) =>
      new(point, joined.ToDictionary(name => name, Save));

    private Point? Label(Node node, Point point) {
      var joined = LiveAfter(node.Assigned, node.End).ToList();
      var edges = new List<Edge>();
      labels.Add(node.Text, (joined, edges));
      if (List(node.Arms[0].Nodes, point) is { } end) { edges.Add(EdgeFrom(end, joined)); }
      labels.Remove(node.Text);
      return Meet(edges, joined);
    }

    private void Statement(Node node, Point point) {
      var (line, path) = (node.Text, point.Path);
      if (path != null && line.StartsWith(Assume)) {
        Assumption(path, line[Assume.Length..]);
        return;
      }
      if (line.StartsWith(Check)) {
        // B3 has no way to end a marker, so the goal without one comes first.
        foreach (var source in point.Sources.OrderBy(source => source.Marker != null)) {
          if (source.Marker != null) { Line(source.Marker); }
          var conditions = new[] { path, source.Condition }.Where(condition => condition != null).ToList();
          Line(conditions switch {
            [] => line,
            [var only] => $"{Check}({only} ==> ({line[Check.Length..]}))",
            _ => $"{Check}(({string.Join(" && ", conditions)}) ==> ({line[Check.Length..]}))"
          });
        }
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
      } else if (!line.StartsWith(Assume)) {
        // Without its path predicate, a statement this pass does not know would hold on every path.
        throw new InvalidOperationException($"unknown B3 statement: {line}");
      }
    }

    private Point? Branch(Node node, Point point) {
      var path = point.Path;
      // What an arm changes and a later line can see. The next arm starts with the values from before the branch.
      var before = new Dictionary<string, (int Version, string Copy)>();
      for (var i = 1; i < node.Arms.Count; i++) {
        foreach (var name in LiveAfter(node.Arms[i - 1].Assigned, node.Arms[i].Start)) { before[name] = Save(name); }
      }
      var joined = LiveAfter(node.Assigned, node.End).ToList();
      var guard = node.Text.StartsWith("if ") ? node.Text["if ".Length..^" {".Length] : null;
      // An arm that only returns matters to nothing, so it has no predicate.
      var paths = node.Arms.Select(arm => arm.Nodes is [{ Kind: Kind.Return }, ..] ? null : NewPath()).ToList();
      for (var i = 0; i < paths.Count; i++) {
        if (paths[i] == null) { continue; }
        if (path != null) { Line($"{Assume}({paths[i]} ==> {path})"); }
        if (guard != null) { Assumption(paths[i], i == 0 ? guard : $"!({guard})"); }
      }
      var edges = new List<Edge>();
      for (var i = 0; i < paths.Count; i++) {
        if (paths[i] == null) { continue; }
        foreach (var name in LiveAfter(before.Keys, node.Arms[i].Start)) { Restore(name, before[name]); }
        if (List(node.Arms[i].Nodes, new Point(paths[i], point.Sources)) is { } end) { edges.Add(EdgeFrom(end, joined)); }
      }
      return Meet(edges, joined);
    }

    /// <summary>The point where all of the edges lead, and nothing else does; null without an edge.</summary>
    private Point? Meet(List<Edge> edges, IReadOnlyList<string> joined) {
      if (edges.Count == 0) { return null; }
      if (edges is [var only]) {
        foreach (var name in joined) { Restore(name, only.Values[name]); }
        return only.From;
      }
      var path = NewPath();
      Line($"{Assume}({path} ==> ({string.Join(" || ", edges.Select(edge => edge.From.Path))}))");
      foreach (var name in joined) {
        if (edges.Select(edge => edge.Values[name].Version).Distinct().Count() == 1) {
          Restore(name, edges[0].Values[name]);
          continue;
        }
        Line($"{Reinit}{name}");
        Changed(name);
        foreach (var edge in edges) { Line($"{Assume}({edge.From.Path} ==> ({name} == {edge.Values[name].Copy}))"); }
      }
      return new Point(path, Sources(edges));
    }

    /// <summary>The last markers at a join. One goal for each is enough, whichever edges it comes from.</summary>
    private IReadOnlyList<Source> Sources(List<Edge> edges) {
      var first = edges[0].From.Sources;
      if (edges.All(edge => ReferenceEquals(edge.From.Sources, first))) { return first; }
      var arrivals = edges.SelectMany(edge => edge.From.Sources, (edge, source) => (Edge: edge.From.Path, Source: source))
        .GroupBy(arrival => arrival.Source.Marker).ToList();
      if (arrivals.Count == 1) { return [new Source(arrivals[0].Key, null)]; }
      return arrivals.Select(group => {
        if (group.ToList() is [(var edge, { Condition: null })]) { return new Source(group.Key, edge); }
        var condition = NewPath();
        Line($"{Assume}({condition} ==> ({string.Join(" || ", group.Select(arrival =>
          arrival.Source.Condition == null ? arrival.Edge : $"({arrival.Edge} && {arrival.Source.Condition})"))}))");
        return new Source(group.Key, condition);
      }).ToList();
    }
  }
}
