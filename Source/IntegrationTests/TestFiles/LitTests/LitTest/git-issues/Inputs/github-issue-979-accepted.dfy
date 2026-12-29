// Replacements that change nothing that a client owes.  See github-issue-979.dfy.

// The client does not extend the trait whose contract is stronger, and relies on nothing that changes.
replaceable module Unextended {
  trait T extends object { method m() returns (r: int) }
  class K extends T { constructor() { } method m() returns (r: int) }
  function f(x: int): int
  method Get() returns (r: int)
}
module UnextendedImpl replaces Unextended {
  trait T ... { method m() returns (r: int) ensures r > 0 }
  class K ... { method m() returns (r: int) ensures r > 0 { r := 1; } }
  function f(x: int): int ensures f(x) > x { x + 1 }
  method Get() returns (r: int) ensures r > 0 { var k := new K(); r := k.m(); }
}
module UnextendedClient { import Unextended
  method Use(t: Unextended.T) { var r := t.m(); print r, "\n"; }
  method M() { var k := new Unextended.K(); Use(k); var r := Unextended.Get(); print r, " ", Unextended.f(1), "\n"; }
}

// The client extends the trait, and what the replacement adds asks nothing of it: a body of a method, a stronger
// contract of a method that has a body already, static members, a ghost field that may have any value, a constant with
// a value, and a member that is defined where it is added.
replaceable module Defined {
  trait T extends object {
    method m() returns (r: int) ensures r >= 0 { r := 1; }
    function g(): int { 3 }
    function f(): int
    method n() returns (r: int) ensures r >= 0
  }
  method Use(t: T)
}
module DefinedImpl replaces Defined {
  trait T ... {
    method m() returns (r: int) ensures r > 0
    function g(): int ensures g() == 3
    ghost var count: int
    static method Five() returns (r: int) ensures r == 5 { r := 5; }
    static const Six: int := 6
    lemma SameG() ensures g() == 3 { }
  }
  method Use(t: T) {
    var r := t.m();
    assert r > 0;
    t.SameG();
    var five := T.Five();
    var n := t.n();
    print 10 / r, " ", t.f(), " ", n, " ", five + T.Six, "\n";
  }
}
module DefinedClient { import Defined
  class K extends Defined.T {
    constructor() { }
    function f(): int { 7 }
    method n() returns (r: int) ensures r >= 0 { r := 7; }
  }
  class Unrelated { constructor() { } function SameG(): bool { true } }
}

// A plain refinement strengthens the contract: the clients of the refined module keep that module.
module Base { trait T extends object { method m() returns (r: int) } }
module Refined refines Base { trait T ... { method m() returns (r: int) ensures r > 0 } }
module BaseClient { import Base
  class K extends Base.T { constructor() { } method m() returns (r: int) { r := 0; } }
}

// {:autoReq} infers nothing beyond the written precondition.
replaceable module NoPre {
  function Div(x: int): int requires x != 0 { 10 / x }
  function {:autoReq} f(x: int): int requires Div(if x == 0 then 1 else x) == 10
}
module NoPreImpl replaces NoPre {
  function {:autoReq} f(x: int): int { x + 1 }
}
module NoPreClient { import NoPre
  method M() { print NoPre.f(1), "\n"; }
}

method Main() {
  UnextendedClient.M();
  var k := new DefinedClient.K();
  DefinedClient.Defined.Use(k);
  NoPreClient.M();
}
