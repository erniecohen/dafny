// A control for github-issue-979.dfy: with an accepted replacement, neither the replacement nor the client proves false.
replaceable module A {
  trait T extends object { method m() returns (r: int) ensures r >= 0 { r := 1; } method n() returns (r: int) }
  method Use(t: T)
}
module B replaces A {
  trait T ... { method m() returns (r: int) ensures r > 0 lemma Positive(x: nat) ensures x + 1 > 0 { } }
  method Use(t: T) { var r := t.m(); t.Positive(r); assert r > 0; assert false; } // error
}
module C { import A
  class K extends A.T { constructor() {} method n() returns (r: int) { r := 0; } }
  method M() { var k := new K(); var r := k.m(); A.Use(k); assert r > 0; } // error: A promises less
}
