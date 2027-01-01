// See ../github-issue-1160.dfy. With --legacy-unchecked-ghost-targets, this program verifies, but its assertions do not hold.

class Cell {
  var f: int
  ghost var g: int
  constructor() ensures f == g == 0 { f, g := 0, 0; }
  constructor Set(c: Cell) modifies c ensures c.f == 1 { c.f := 1; }
}

lemma One() returns (r: int) ensures r == 1 { r := 1; }
lemma Two() returns (r: int, s: int) ensures r == 1 && s == 2 { r, s := 1, 2; }
lemma Need(c: Cell) requires c.g == 1 ensures c.g == 1 { }

method Variable(ghost b: bool) returns (x: int) ensures b ==> x == 1 { x := 0; if b { x := One(); } }
method Variables(ghost b: bool) returns (x: int, y: int) ensures b ==> x == 1 && y == 2 { x, y := 0, 0; if b { x, y := Two(); } }
method Field(ghost b: bool, c: Cell) modifies c ensures b ==> c.f == 1 { if b { c.f := One(); } }
method Element(ghost b: bool, a: array<int>) requires a.Length > 0 modifies a ensures b ==> a[0] == 1 { if b { a[0] := One(); } }
ghost method Constructor(c: Cell) returns (d: Cell) modifies c ensures c.f == 1 { d := new Cell.Set(c); }

method Main() {
  var x := Variable(true);
  var y, z := Variables(true);
  var c := new Cell();
  Field(true, c);
  var a := new int[1](_ => 0);
  Element(true, a);
  assert x == y == c.f == a[0] == 1 && z == 2;
  print x, y, z, c.f, a[0], "\n"; // 00000
}

// ----- these prove false

method SuchThat(c: Cell) requires c.f == 0 modifies c ensures false { SuchThatCallee(c); }
ghost method SuchThatCallee(c: Cell) modifies c ensures c.f == 1 { c.f :| assume {:axiom} c.f == 1; }
method ByGhostField(c: Cell) requires c.g == 0 modifies c ensures false { assert c.g == 1 by { c.g := One(); } }
method ByField(c: Cell) requires c.f == 0 modifies c ensures false { assert c.f == 1 by { c.f := One(); } }
method ByElement(a: array<int>) requires a.Length > 0 && a[0] == 0 modifies a ensures false { assert a[0] == 1 by { a[0] := One(); } }
method BySuchThat(c: Cell) requires c.g == 0 modifies c ensures false { assert c.g == 1 by { c.g :| assume {:axiom} c.g == 1; } }
method ByOfCall(c: Cell) requires c.g == 0 modifies c ensures false { Need(c) by { c.g := One(); } }
method Forall(c: Cell) requires c.g == 0 modifies c ensures false { forall i: int ensures c.g == 1 { c.g := One(); } assert c.g == 1; }
method Hint(c: Cell) requires c.g == 0 modifies c ensures false { calc { c.g; { c.g := One(); } 1; } }
