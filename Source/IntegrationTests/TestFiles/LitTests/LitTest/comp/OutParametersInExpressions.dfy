// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// In C#, a match expression that is part of another expression, or of a guard, could not use an out-parameter of the
// method: the code did not compile (error CS1628). Every value printed is asserted first.

datatype D = P(x: int) | Pair(first: D, y: int) | Q

method Guards(d: D) returns (r: int, t: int, b: bool)
  requires d == P(3)
  ensures r == 3 && t == 13 && b
{
  r, t := 3, 0;
  if {
    case (match d case P(x) => x == r case _ => false) => t := 1;
    case d.Q? => t := 2;
  }
  while t < 5 && (match d case P(x) => t < r case _ => false)
    invariant 1 <= t <= 3
  {
    t := t + 1;
  }
  if match d case P(x) => x == r case _ => false {
    t := t + 10;
  }
  b := !(match d case P(3) => r != 3 case P(y) => y == r case _ => true);
}

method Operands(d: D) returns (r: int, s: seq<int>, ghost g: int, u: int)
  ensures r == 4 && s == [r, 1]
  ensures u == (match d case P(x) => x + r case Pair(P(3), y) => y + 2 case Pair(_, y) => r * y case Q => r + r) + 1
{
  r, s, g := 4, [], 0;
  s := [r] + (match d case Q => [1] case _ => [r - 3]);
  u := (match d
        case P(x) => r + x
        case Pair(P(3), y) => (var z := r; y + z - 2)
        case Pair(_, y) => (match d.first case P(_) => r * y case _ => s[0] * y)
        case Q => (var z := r; z + z)) + 1;
}

// The match expression is evaluated anew each time, after the out-parameter has changed.
method Changes(d: D) returns (r: int, total: int)
  requires d == P(3)
  ensures r == 3 && total == 3 + 4 + 5
{
  r, total := 0, 0;
  while r < 3
    invariant 0 <= r <= 3 && total == 3 * r + r * (r - 1) / 2
  {
    total := total + (match d case P(x) => x + r case _ => 0);
    r := r + 1;
  }
}

// controls: without an out-parameter, and in a position where the match expression is not part of another expression
method Controls(d: D) returns (r: int, t: int)
  requires d == P(3)
  ensures r == 7 && t == 10
{
  var n := 3;
  n := n + 1;
  r := (match d case P(x) => x + n case _ => 0) + 0;
  t := match d case P(x) => x + r case _ => 0;
}

method Main() {
  var r, t, b := Guards(P(3));
  print r, " ", t, " ", b, "\n";
  var ds := [P(3), Pair(P(3), 5), Pair(Q, 5), Q];
  for i := 0 to |ds| {
    var r1, s1, _, u1 := Operands(ds[i]);
    print r1, " ", s1, " ", u1, "\n";
  }
  var r2, t2 := Changes(P(3));
  print r2, " ", t2, "\n";
  var r4, t4 := Controls(P(3));
  print r4, " ", t4, "\n";
}
