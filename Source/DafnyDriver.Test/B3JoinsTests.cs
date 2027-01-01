#nullable enable
using System.Numerics;
using System.Text.RegularExpressions;
using DafnyB3.Backend;
using Xunit;

namespace DafnyDriver.Test;

/// <summary>
/// The joined form of an emitted B3 body (issue 806) asks about the same executions as its paths do. An interpreter runs
/// both over small domains, so no solver takes part: a check can fail in the joined form exactly where some path makes it
/// fail. The solver controls are in <see cref="B3LoweringTests"/>.
/// </summary>
public class B3JoinsTests {
  private const string Declarations = "var x: int; var y: int; var b: bool; var c: bool; ";

  private static List<string> Lines(string body) => body.Split("; ").ToList();

  private static string Joined(string body, int threshold = 0) =>
    string.Join("; ", B3Joins.Apply(Lines(body), threshold).Select(line => line.Trim()));

  [Fact]
  public void AnUnknownStatementIsRejected() {
    const string body = "var x: int; var b: bool; if b {; STATEMENT; }; check x == 0";
    Assert.Contains("x == 1", Joined(body.Replace("STATEMENT", "assume x == 1")));
    Assert.Throws<InvalidOperationException>(() => Joined(body.Replace("STATEMENT", "assert x == 1")));
  }

  // An int has the values 0, 1 and 2, and is added modulo 3. A bool is 0 or 1.
  private const int Ints = 3;

  /// <summary>What a run of a body shows about its checks.</summary>
  private sealed record Run(int Goals, IReadOnlySet<string> Failures);

  /// <summary>
  /// Runs every path of a body as B3 explores it (<c>Process</c> in ThirdParty/B3/src/Verifier/Verifier.dfy), from every
  /// state. Each path to the check is one goal. A failure is named by the return path marker B3 would report with it, or by
  /// nothing. A body in joined form is run in the same way, and has one path.
  /// </summary>
  private static Run Execute(IReadOnlyList<string> body) {
    var lines = body.Select(line => line.Trim()).ToList();
    var closing = new Dictionary<int, int>(); // each line that opens or divides a block, to the line that closes it
    var arms = new Dictionary<int, List<int>>(); // each line that opens a block, with those that divide it
    var labels = new Dictionary<string, int>();
    var lastMention = new Dictionary<string, int>();
    var index = new Dictionary<string, int>();
    var isBool = new List<bool>();
    var open = new Stack<int>();
    for (var i = 0; i < lines.Count; i++) {
      foreach (Match name in Regex.Matches(lines[i], @"[A-Za-z][\w.]*")) { lastMention[name.Value] = i; }
      if (Regex.Match(lines[i], @"^(?:var|val) (\S+): (int|bool)") is { Success: true } declaration) {
        index.Add(declaration.Groups[1].Value, isBool.Count); // a name is declared once
        isBool.Add(declaration.Groups[2].Value == "bool");
      }
      if (lines[i] == "}") {
        foreach (var arm in arms[open.Pop()]) { closing[arm] = i; }
      } else if (lines[i].StartsWith('}')) {
        arms[open.Peek()].Add(i);
      } else if (lines[i].EndsWith('{')) {
        open.Push(i);
        arms[i] = [i];
        if (lines[i].EndsWith(": {")) { labels[lines[i][..^3]] = i; }
      }
    }
    Assert.Empty(open);
    // The variables that no later line mentions are forgotten, to keep the sets of states small.
    var forgotten = index.ToLookup(entry => lastMention[entry.Key], entry => entry.Value);
    Assert.Contains(lines, line => line.StartsWith("check "));
    var goals = 0;
    var failures = new HashSet<string>();

    IEnumerable<int[]> Set(IEnumerable<int[]> states, int variable, Func<int[], IEnumerable<int>> values) =>
      states.SelectMany(state => values(state).Select(value => {
        var next = (int[])state.Clone();
        next[variable] = value;
        return next;
      }));

    List<int[]> Step(int i, List<int[]> states) {
      var line = lines[i];
      IEnumerable<int[]> next = states;
      if (line.StartsWith("assume ")) {
        var condition = Compile(line[7..], index);
        next = states.Where(state => condition(state) != 0);
      } else if (Regex.Match(line, @"^(?:reinit (\S+)|var (\S+): \S+)$") is { Success: true } havoc) {
        var variable = index[havoc.Groups[1].Value + havoc.Groups[2].Value];
        next = Set(states, variable, _ => Enumerable.Range(0, isBool[variable] ? 2 : Ints));
      } else if (Regex.Match(line, @"^(?:val )?(\S+?)(?:: \S+)? := (.*)$") is { Success: true } assignment) {
        var value = Compile(assignment.Groups[2].Value, index);
        next = Set(states, index[assignment.Groups[1].Value], state => [value(state)]);
      } else {
        Assert.StartsWith("check ", line);
      }
      if (forgotten.Contains(i)) {
        next = forgotten[i].Aggregate(next, (current, variable) => Set(current, variable, _ => [0]));
      }
      return next.DistinctBy(state => string.Concat(state)).ToList();
    }

    void Walk(int i, List<int[]> states, string marker) {
      for (; i < lines.Count && lines[i] != "return"; i++) {
        var line = lines[i];
        if (line.StartsWith("exit ")) {
          i = closing[labels[line[5..]]];
        } else if (line.EndsWith(": {}")) {
          marker = line[..^4];
        } else if (line.StartsWith("} ")) {
          i = closing[i];
        } else if (line.EndsWith('{') && !line.EndsWith(": {")) {
          foreach (var arm in arms[i]) {
            var guard = line.StartsWith("if ") ? Compile(line[3..^2], index) : null;
            Walk(arm + 1, guard == null ? states : states.Where(state => guard(state) != 0 == (arm == i)).ToList(), marker);
          }
          return;
        } else if (line != "}" && !line.EndsWith(": {")) {
          if (line.StartsWith("check ")) {
            goals++;
            var condition = Compile(line[6..], index);
            if (states.Any(state => condition(state) == 0)) { failures.Add(marker); }
          }
          states = Step(i, states);
        }
      }
    }

    Walk(0, [new int[isBool.Count]], "");
    return new Run(goals, failures);
  }

  /// <summary>An expression over the integers, with 0 for false and 1 for true. <c>==></c> binds least, then <c>||</c>.</summary>
  private static Func<int[], int> Compile(string text, IReadOnlyDictionary<string, int> variables) {
    var tokens = Regex.Matches(text, @"==>|\|\||&&|==|!=|<|\+|!|\(|\)|[A-Za-z][\w.]*|\d+").Select(match => match.Value).ToList();
    Assert.Equal(text.Replace(" ", ""), string.Concat(tokens));
    var next = 0;
    string[] operators = ["==>", "||", "&&", "== != <", "+"];

    Func<int[], int> Binary(int level) {
      if (level == operators.Length) { return Unary(); }
      var left = Binary(level + 1);
      while (next < tokens.Count && operators[level].Split(' ').Contains(tokens[next])) {
        var (first, op) = (left, tokens[next++]);
        var second = Binary(level + 1);
        left = op switch {
          "==>" => s => first(s) == 0 || second(s) != 0 ? 1 : 0,
          "||" => s => first(s) | second(s),
          "&&" => s => first(s) & second(s),
          "==" => s => first(s) == second(s) ? 1 : 0,
          "!=" => s => first(s) != second(s) ? 1 : 0,
          "<" => s => first(s) < second(s) ? 1 : 0,
          _ => s => (first(s) + second(s)) % Ints
        };
      }
      return left;
    }

    Func<int[], int> Unary() {
      var token = tokens[next++];
      if (token == "!") {
        var operand = Unary();
        return s => 1 - operand(s);
      }
      if (token == "(") {
        var inner = Binary(0);
        Assert.Equal(")", tokens[next++]);
        return inner;
      }
      if (int.TryParse(token, out var number)) { return _ => number; }
      if (token is "true" or "false") { return _ => token == "true" ? 1 : 0; }
      var variable = variables[token];
      return s => s[variable];
    }

    var result = Binary(0);
    Assert.Equal(tokens.Count, next);
    return result;
  }

  /// <summary>Asserts that both forms fail alike, and returns the run of <paramref name="body"/> itself.</summary>
  private static Run SameFailures(IReadOnlyList<string> body) {
    Assert.Single(body, line => line.Trim().StartsWith("check ")); // as in every obligation's program
    var joined = B3Joins.Apply(body, 0);
    var (paths, join) = (Execute(body), Execute(joined));
    var text = $"{string.Join("; ", body)}\n{string.Join("; ", joined)}\n";
    Assert.Equal(text + string.Join(", ", paths.Failures.Order().Select(marker => $"failed {marker}")), text + string.Join(", ", join.Failures.Order().Select(marker => $"failed {marker}")));
    Assert.Equal(new BigInteger(paths.Goals), B3Joins.Goals(body));
    Assert.Equal(paths.Goals != 0, join.Goals != 0);
    Assert.DoesNotContain(joined, line => line.TrimEnd().EndsWith('{'));
    return paths;
  }

  /// <summary>Small bodies whose check holds, or can fail, for a reason that a wrong join loses or makes up.</summary>
  public static TheoryData<string, string, bool> Joins => new() {
    { "each arm's value", "if b {; x := 1; } else {; x := 2; }; check x != 0", false },
    { "the first arm's value", "if b {; x := 1; } else {; x := 2; }; check x != 1", true },
    { "the second arm's value", "if b {; x := 1; } else {; x := 2; }; check x != 2", true },
    { "a value of neither arm", "if b {; x := 1; } else {; x := 2; }; assume x == 0; check false", false },
    { "values that go together", "if b {; x := 1; y := 1; } else {; x := 2; y := 2; }; check x == y", false },
    { "a guard that is still known", "if b {; x := 1; } else {; x := 2; }; check b == (x == 1)", false },
    { "what one arm assumes", "x := 0; if b {; assume c; x := 1; } else {; }; check x == 1 ==> c", false },
    { "what the other arm does not", "if b {; assume c; } else {; }; check c", true },
    { "contradictory arms", "if b {; assume c; } else {; assume !c; }; check false", true },
    { "one feasible arm", "if b {; assume false; } else {; }; check false", true },
    { "the check in one arm", "if b {; assume x == 0; } else {; check x == 0; }", true },
    { "the value from before, in the other arm", "x := 0; if b {; x := 1; } else {; y := x; assume y != 0; }; check b", false },
    { "the value from before, after the branch", "x := 0; if b {; x := 1; } else {; }; check x == 0", true },
    { "a value read once, by the other arm", "x := 0; if b {; x := 1; } else {; check x == 0; }", false },
    { "three arms", "choose {; x := 0; } or {; x := 1; } or {; x := 2; }; check x != 2", true },
    { "a choice of facts", "choose {; assume x == 0; } or {; assume x == 1; }; check x != 2", false },
    { "a branch in a branch", "x := 0; if b {; if c {; x := 1; } else {; x := 2; }; y := x; } else {; y := 0; }; check y == 0 ==> !b", false },
    { "the outer guard of an inner arm", "x := 0; if b {; if c {; x := 1; } else {; }; } else {; }; check x == 1 ==> b", false },
    { "the inner guard in the outer arm only", "if b {; if c {; assume x == 0; } else {; assume x == 1; }; } else {; }; check x != 2", true },
    { "an arbitrary value", "x := 0; if b {; reinit x; } else {; }; check x == 0", true },
    { "a jump past an assignment", "x := 0; L: {; if b {; exit L; } else {; }; x := 1; }; check b", true },
    { "a jump past an assumption", "L: {; if b {; exit L; } else {; }; assume c; }; check c", true },
    { "a jump that keeps what it knows", "L: {; if b {; assume c; exit L; } else {; }; assume c; }; check c", false },
    { "only the jump fails", "x := 0; L: {; if b {; x := 1; exit L; } else {; }; if c {; exit L; } else {; }; x := 0; }; check x == 0", true },
    { "the values of each jump", "L: {; if b {; x := 1; y := 1; exit L; } else {; }; x := 2; y := 2; }; check x == y", false },
    { "a jump out of two blocks", "x := 0; M: {; L: {; if b {; exit M; } else {; }; if c {; exit L; } else {; }; x := 1; }; assume x == 0; }; check x == 0", false },
    { "a jump to the outer block, not the inner", "x := 0; M: {; L: {; if b {; exit M; } else {; }; }; x := 1; }; check x == 1", true },
    { "a return is no way to the check", "if b {; x := 1; return; } else {; x := 0; }; check x == 0", false },
    { "after a return, only the other arm", "if b {; return; } else {; }; check b", true },
    { "a return keeps its guard", "if b {; return; } else {; }; check !b", false },
    { "a return in a branch in a branch", "x := 0; if b {; x := 1; if c {; return; } else {; }; } else {; }; check x == 1 ==> !c", false },
    { "one way to a block's end", "L: {; if b {; assume x == 0; exit L; } else {; return; }; }; check false", true },
    { "one way to a block's end, and its value", "x := 0; L: {; if b {; x := 1; exit L; } else {; x := 2; return; }; }; check x == 1", false },
    { "no way to a block's end", "x := 0; if c {; L: {; if b {; return; } else {; return; }; }; x := 1; } else {; }; check x == 0 && !c", false },
    { "a variable that one way uses", "x := 0; L: {; if b {; x := 1; exit L; } else {; }; y := x; assume y != 0; }; check b && x == 1", false },
    { "all paths jump", "L: {; x := 1; exit L; }; check x == 1", false },
    { "one marker of two", "if b {; x := 0; G.returnpath0: {}; } else {; x := 1; G.returnpath1: {}; }; check x == 0", true },
    { "both markers", "if b {; G.returnpath0: {}; } else {; G.returnpath1: {}; }; check x == 0", true },
    { "neither marker", "if b {; x := 0; G.returnpath0: {}; } else {; x := 1; G.returnpath1: {}; }; check x < 2", false },
    { "no marker on one way", "if b {; x := 0; G.returnpath0: {}; } else {; x := 1; }; check x == 0", true },
    { "the last marker counts", "if b {; G.returnpath0: {}; } else {; G.returnpath1: {}; }; if c {; G.returnpath2: {}; } else {; }; check c", true },
    { "a marker before a branch", "G.returnpath0: {}; if b {; x := 0; } else {; x := 1; }; if c {; G.returnpath1: {}; } else {; }; check x == 0 || c", true },
    { "one marker from two arms", "choose {; x := 0; G.returnpath0: {}; } or {; x := 1; G.returnpath1: {}; } or {; x := 2; G.returnpath0: {}; }; check x == 1", true },
    { "markers with a jump", "L: {; if b {; x := 0; G.returnpath0: {}; exit L; } else {; }; if c {; return; } else {; }; x := 1; G.returnpath1: {}; }; check x == 0 || c", true },
    { "a variable of one arm", "if b {; var z: int; z := x; x := z + 1; z := 0; } else {; }; check x == 0", true },
  };

  [Theory]
  [MemberData(nameof(Joins))]
  public void AJoinKeepsEachPathsFacts(string row, string body, bool fails) {
    Assert.NotNull(row);
    Assert.Equal(fails, SameFailures(Lines(Declarations + body)).Failures.Count != 0);
  }

  /// <summary>
  /// Over generated bodies, for each check in turn, with the others before it assumed, as the lowering has them: the
  /// joined form fails the check exactly where a path does, after the same markers.
  /// </summary>
  [Fact]
  public void TheJoinedFormFailsWhereAPathDoes() {
    var random = new Random(806);
    var next = 0;
    var (failing, holding, branching, jumping) = (0, 0, 0, 0);
    var (markers, marked) = (false, 0);
    var labels = new List<string>(); // of the enclosing blocks

    string Pick(IReadOnlyList<string> from) => from[random.Next(from.Count)];
    string Int(IReadOnlyList<string> scope) => random.Next(3) switch {
      0 => $"{random.Next(Ints)}",
      1 => $"{Pick(scope)} + {random.Next(1, Ints)}",
      _ => Pick(scope)
    };
    string Condition(IReadOnlyList<string> scope) => random.Next(6) switch {
      0 => Pick(["b", "c", "!b", "!c"]),
      1 => $"{Pick(["b", "c"])} ==> {Int(scope)} == {Int(scope)}",
      2 => $"{Int(scope)} < {Int(scope)}",
      3 => $"{Int(scope)} != {Int(scope)}",
      _ => $"{Int(scope)} == {Int(scope)}"
    };

    // An arm, or the body of a block. It can end in a jump out of an enclosing block, or in a return.
    void Block(List<string> body, List<string> scope, int depth) {
      List(body, scope, depth, 3);
      if (labels.Count != 0 && random.Next(3) == 0) {
        body.Add("exit " + Pick(labels));
      } else if (random.Next(8) == 0) {
        body.Add("return");
      }
    }

    void List(List<string> body, List<string> scope, int depth, int most) {
      scope = [.. scope];
      for (var n = random.Next(most + 1); n > 0; n--) {
        if (markers && random.Next(5) == 0) { body.Add($"G.returnpath{random.Next(3)}: {{}}"); }
        switch (random.Next(depth == 0 ? 8 : 16)) {
          case 0 or 1:
            body.Add($"{Pick(["x", "y"])} := {Int(scope)}");
            break;
          case 2:
            body.Add($"{Pick(["b", "c"])} := {Condition(scope)}");
            break;
          case 3:
            body.Add("reinit " + Pick(["x", "y", "b", "c"]));
            break;
          case 4:
            body.Add("assume " + Condition(scope));
            break;
          case 5:
            body.Add("check " + Condition(scope));
            break;
          case 6:
            body.Add($"val t{next}: int := {Int(scope)}");
            scope.Add($"t{next++}");
            break;
          case 7:
            body.Add($"var z{next}: int");
            body.Add($"z{next} := {Int(scope)}");
            scope.Add($"z{next++}");
            break;
          case 8 or 9 or 10:
            body.Add($"if {Condition(scope)} {{");
            Block(body, scope, depth - 1);
            body.Add("} else {");
            Block(body, scope, depth - 1);
            body.Add("}");
            break;
          case 11 or 12 or 13:
            labels.Add($"L{next++}");
            body.Add(labels[^1] + ": {");
            Block(body, scope, depth - 1);
            labels.RemoveAt(labels.Count - 1);
            body.Add("}");
            break;
          default:
            body.Add("choose {");
            for (var more = random.Next(3); more > 0; more--) {
              Block(body, scope, depth - 1);
              body.Add("} or {");
            }
            Block(body, scope, depth - 1);
            body.Add("}");
            break;
        }
      }
    }

    for (var i = 0; i < 2000; i++) {
      var body = Lines(Declarations.TrimEnd(' ', ';'));
      markers = i % 2 == 0;
      List(body, ["x", "y"], 3, 5);
      body.Add("check " + Condition(["x", "y"]));
      foreach (var target in Enumerable.Range(0, body.Count).Where(line => body[line].StartsWith("check ")).TakeLast(2)) {
        var one = body.Select((line, k) => k != target && line.StartsWith("check ") ? "assume " + line[6..] : line).ToList();
        one = B3DeadCode.Remove(one, new HashSet<int>());
        if (one.Count == 0) { continue; }
        var run = SameFailures(one);
        (run.Failures.Count != 0 ? ref failing : ref holding)++;
        if (run.Goals > 1) { branching++; }
        if (run.Goals > 1 && one.Any(line => line.Contains("exit "))) { jumping++; }
        if (run.Failures.Count > 1) { marked++; }
      }
    }
    // The bodies are not trivial.
    Assert.True(failing > 500 && holding > 500 && branching > 700 && jumping > 200 && marked > 50,
      $"{failing} failing, {holding} holding, {branching} with several paths, {jumping} of them with jumps, {marked} failing with several markers");
  }

  private static string Branches(int n) =>
    string.Join("; ", Enumerable.Repeat("choose {; x := x + 1; } or {; x := x + 2; }", n));

  /// <summary>
  /// The threshold counts goals. Up to it the body is left alone, and above it one goal is left. Twenty branches in a row
  /// have a million paths, and two hundred more than any machine integer counts.
  /// </summary>
  [Fact]
  public void OnlyMoreGoalsThanTheThresholdAreJoined() {
    var body = Lines($"{Declarations}{Branches(3)}; check x == y");
    Assert.Equal(8, B3Joins.Goals(body));
    foreach (var threshold in new[] { -1, 8, 9, int.MaxValue }) { Assert.Same(body, B3Joins.Apply(body, threshold)); }
    foreach (var threshold in new[] { 0, 1, 7 }) {
      Assert.Single(B3Joins.Apply(body, threshold), line => line.Contains("check "));
      Assert.DoesNotContain("choose", Joined(string.Join("; ", body), threshold));
    }
    Assert.Equal(1 << 20, B3Joins.Goals(Lines($"{Declarations}{Branches(20)}; check x == y")));
    var deep = Lines($"{Declarations}{Branches(200)}; check x == y");
    Assert.Equal(BigInteger.Pow(2, 200), B3Joins.Goals(deep));
    Assert.Same(deep, B3Joins.Apply(deep, -1));
    Assert.NotSame(deep, B3Joins.Apply(deep, int.MaxValue));
  }

  /// <summary>The joined form itself: predicates imply one way only, and what no later line mentions is not joined.</summary>
  [Fact]
  public void WhatAJoinEmits() {
    Assert.Equal("var x: int; var y: int; var b: bool; val G.saved0: int := x; var G.path0: bool; var G.path1: bool; " +
                 "assume (G.path0 ==> (b)); assume (G.path1 ==> (!(b))); x := 1; y := 1; assume (G.path0 ==> (y == x)); " +
                 "val G.saved1: int := x; x := G.saved0; var G.path2: bool; assume (G.path2 ==> (G.path0 || G.path1)); " +
                 "reinit x; assume (G.path0 ==> (x == G.saved1)); assume (G.path1 ==> (x == G.saved0)); " +
                 "check (G.path2 ==> (x == 1))",
      Joined("var x: int; var y: int; var b: bool; if b {; x := 1; y := 1; assume y == x; } else {; }; check x == 1"));
    // A goal for each of the markers that can be the last, and first for the paths without one.
    Assert.EndsWith("check ((G.path2 && G.path1) ==> (x == 1)); G.returnpath0: {}; check ((G.path2 && G.path0) ==> (x == 1))",
      Joined("var x: int; var b: bool; if b {; G.returnpath0: {}; } else {; }; check x == 1"));
    const string straight = "var x: int; x := 1; assume x == 1; check x == 1";
    Assert.Equal(straight, Joined(straight));
  }
}
