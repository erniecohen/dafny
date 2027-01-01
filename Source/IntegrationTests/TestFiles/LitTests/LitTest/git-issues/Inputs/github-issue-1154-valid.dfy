// See ../github-issue-1154.dfy. The option allows these updates in a method or an iterator, checked against its modifies clause (issue 1160).

class Cell { ghost var g: int  constructor() { } }

lemma One() returns (r: int) ensures r == 1 { r := 1; }
lemma Two() returns (r: int, s: int) ensures r == 1 && s == 2 { r, s := 1, 2; }

// ----- these verify

method LemmaCall(c: Cell) modifies c { assert true by { c.g := One(); assert c.g == 1; } }
method ArrayElement(a: array<int>) requires a.Length > 0 modifies a { assert true by { a[0] := One(); assert a[0] == 1; } }
method SuchThat(c: Cell) modifies c { assert true by { c.g :| assume {:axiom} c.g == 1; assert c.g == 1; } }
method InHint(c: Cell) modifies c { calc { 1; { c.g := One(); } 1; } }
method InForall(c: Cell) modifies c { forall i: int ensures i == i { c.g := One(); } }
method InLambda(c: Cell) modifies c { var f := (x: int) => assert true by { if false { c.g := One(); } } x; }
method NewObject() { var c := new Cell(); assert true by { c.g := One(); } }
method Requires(c: Cell) requires assert true by { c.g := One(); } true modifies c { }
method Default(c: Cell, y: int := assert true by { c.g := One(); } 3) modifies c { }
method Unreachable(c: Cell) { assert true by { if false { c.g := One(); } } }
lemma UnreachableInLemma(c: Cell) { if false { c.g := One(); } }
function ByMethod(c: Cell): int { 0 } by method { assert true by { if false { c.g := One(); } } return 0; }
iterator Iterator(c: Cell) yields (y: int) modifies c { assert true by { c.g := One(); } yield 3; }
iterator IteratorRequires(c: Cell) yields (y: int) requires assert true by { if false { c.g := One(); } } true { }

function Locals(): int {
  assert true by {
    var y, z;
    y := One();
    y, z := Two();
    assert y == 1 && z == 2;
    z :| z == 3;
    assert z == 3;
  }
  0
}

// ----- these do not

method NoEffectAfterProof(c: Cell) requires c.g == 0 modifies c {
  assert true by { c.g := One(); }
  assert c.g == 1; // error
}
method NotVacuous(c: Cell) modifies c {
  assert true by { c.g := One(); assert false; } // error
}
method NotModified(c: Cell) {
  assert true by { c.g := One(); } // error
}
function LocalsNotVacuous(): int {
  assert true by { var y := One(); assert false; } // error
  0
}
iterator IteratorNotVacuous(c: Cell) yields (y: int) modifies c {
  assert true by { c.g := One(); assert false; } // error
}
