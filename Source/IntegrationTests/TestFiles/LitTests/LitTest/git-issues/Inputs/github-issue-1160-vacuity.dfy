// See ../github-issue-1160.dfy. The allowed calls do not make their contexts vacuous: each assertion fails.

class Cell { ghost var g: int  constructor() { }  ghost constructor Ghost() { } }
lemma One() returns (r: int) ensures r == 1 { r := 1; }

method Branch(ghost b: bool) { if b { var x := One(); assert false; } } // error
method After(ghost b: bool) returns (ghost x: int) { x := 0; if b { x := One(); } assert x == 1; } // error
method Field(ghost b: bool, c: Cell) modifies c { if b { c.g := One(); assert false; } } // error
method Proof() { assert true by { var x := One(); assert false; } } // error
ghost method Ghost() returns (x: int) { x := One(); assert false; } // error
ghost method New() returns (c: Cell) { c := new Cell.Ghost(); assert false; } // error
