// RUN: %testDafnyForEachCompiler "%s"

// Parameters whose names look like the temporary variables of the target code

datatype Inner = A(v: int) | B
datatype D = C(x: Inner, y: Inner)

method Disjunctive(n: int, disjunctiveMatch0: int) returns (r: int) {
  match n {
    case 1 | 2 => r := disjunctiveMatch0;
    case _ => r := 0;
  }
}

method Nested(d: D, match0: int, x0: int, arg0: int, x1: int) returns (r: int) {
  match d {
    case C(A(v), A(w)) => r := match0 + x0 + arg0 + x1;
    case C(_, _) => r := 0;
  }
}

function Seq(i0: int, arr0: int, dim0: int): seq<int> {
  seq(3, j => i0 + arr0 + dim0)
}

method SeqInMethod(i0: int, arr0: int, dim0: nat) returns (s: seq<int>) {
  s := seq(2, j => i0 + arr0 + dim0);
}

method ArrowArray(x0: int, x1: int) returns (r: int) {
  var a := new (int -> int)[2];
  a[1] := y => y + 1;
  r := a[1](x0 + x1);
}

method Main() {
  var r := Disjunctive(1, 42);
  var s := Nested(C(A(7), A(8)), 1, 42, 100, 1000);
  print r, " ", s, "\n";
  assert Seq(1, 2, 4)[0] == 7;
  var q := SeqInMethod(10, 20, 30);
  print Seq(1, 2, 4), " ", q, "\n";
  var a := ArrowArray(1, 2);
  print a, "\n";
}
