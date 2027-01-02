// RUN: %testDafnyForEachCompiler "%s"

// A compiled match may bind the ghost arguments of a constructor, and test its other arguments.

datatype Pair = Pair(a: int, b: int)
datatype F = F(ghost p: Pair, y: int) | G(ghost p: Pair, q: Pair)

function Bindings(f: F): int {
  match f
  case F(p, 0) => 0
  case F(p, y) => y
  case G(_, Pair(3, c)) => c
  case G(_, Pair(d, _)) => d
}

method Statement(f: F) returns (r: int) {
  match f {
    case F(p, 0) => ghost var g := p.a + p.b; r := 10;
    case F(_, y) => r := y;
    case G(_, Pair(3, c)) => r := c;
    case G(p, q) => r := q.a;
  }
}

method GhostTest(f: F) returns (ghost r: int) {
  match f {
    case F(Pair(1, _), _) => r := 1;
    case _ => r := 2;
  }
}

method Main() {
  var p := Pair(1, 2);
  var s0 := Statement(F(p, 0));
  var s1 := Statement(G(p, Pair(3, 7)));
  var s2 := Statement(G(p, Pair(4, 7)));
  ghost var g := GhostTest(F(p, 0));
  print Bindings(F(p, 0)), " ", Bindings(F(p, 5)), " ", Bindings(G(p, Pair(3, 7))), " ", Bindings(G(p, Pair(4, 7))), "\n";
  print s0, " ", s1, " ", s2, "\n";
}
