// RUN: %testDafnyForEachResolver "%s"

// https://github.com/erniecohen/dafny/issues/1047: the module Client sees that M.T<int> is int. The refreshed resolver
// still treated the type of a member of Library, a module that sees M.T only as an opaque type, as an opaque type.

module M {
  export Opaque provides T, Pair, Nat, Num, Mk, Res, MkRes
  export reveals T, Pair, Nat, Num, Res, Outcome, Outcome.IsFailure, Outcome.PropagateFailure, Outcome.Extract provides Mk, MkRes
  type T(==)<X(==)> = X
  type Pair(==)<X(==)> = (X, int)
  type Nat = x: int | 0 <= x
  newtype Num = x: int | 0 <= x < 100
  function Mk(x: int): T<int> { x }
  type Res = Outcome
  function MkRes(): Res { Good(1) }
  datatype Outcome = Bad | Good(v: int) {
    predicate IsFailure() { Bad? }
    function PropagateFailure(): Outcome { Bad }
    function Extract(): int requires Good? { v }
  }
}

module Library {
  import M`Opaque
  datatype D = D(x: M.T<int>, p: M.Pair<bool>, n: M.Nat, u: M.Num)
  datatype G<X(==)> = G(g: X, h: M.T<X>)
  datatype Result = Fail | Ok(v: M.T<int>) {
    predicate IsFailure() { Fail? }
    function PropagateFailure(): Result { Fail }
    function Extract(): M.T<int> requires Ok? { v }
  }
  type Subset = s: seq<M.T<int>> | true
  trait Tr<X(==)> extends object { var w: M.T<X> }
  class C {
    var f: M.T<int>
    const k: M.T<int> := M.Mk(3)
    const inferred := M.Mk(4)
    constructor(x: M.T<int>) { f := x; }
    method Me(a: M.T<int>, s: seq<M.T<int>>) returns (b: M.T<int>, c: seq<M.Pair<int>>) { b := a; c := []; }
    function F(a: M.T<int>, m: map<int, M.T<bool>>): seq<M.T<int>> { [a] }
    ghost predicate Q(h: M.T<int> -> M.T<bool>) { true }
  }
  function Default(a: M.T<int> := M.Mk(1)): M.T<int> { a }
  lemma Lemma(x: M.T<int>) returns (y: M.T<int>) { y := x; }
  method Get(x: M.T<int>) returns (r: Result, s: M.T<int>) { r, s := Ok(x), x; }
  method Try() returns (r: M.Res) { r := M.MkRes(); }
  iterator It(x: M.T<int>) yields (b: bool) { yield true; }
}

module Client {
  import M
  import Library

  method Fields(d: Library.D, g: Library.G<int>, c: Library.C, t: Library.Tr<int>) modifies c, t {
    var x: int := d.x;
    var p: (bool, int) := d.p;
    var n: nat := d.n;
    var u: M.Num := d.u;
    var sum := d.x + d.p.1 + d.n + d.u as int + g.h + c.k + c.inferred + c.f;
    c.f := sum;
    t.w := c.f + 1;
  }

  method Construct() returns (c: Library.C) {
    var d := Library.D(3, (true, 4), 5, 6);
    d := d.(x := 6);
    var g: Library.G<int> := Library.G(1, 2);
    c := new Library.C(d.x + 7);
  }

  method Patterns(d: Library.D, g: Library.G<int>) returns (r: int) {
    match d {
      case D(5, _, _, _) => r := 5;
      case D(x, (b, i), n, u) => var c: bool := b; r := x + i + n;
    }
    var G(a, h) := g;
    r := r + a + h + match g case G(_, z) => z + 1;
  }

  method Calls(c: Library.C, t: Library.Tr<int>) returns (r: int) {
    var b, s := c.Me(5, [1, 2]);
    var i: int, ps: seq<(int, int)> := b, s;
    var q: seq<int> := c.F(5, map[1 := true]);
    var f: (int, map<int, bool>) -> seq<int> := c.F;
    ghost var h := c.Q((x: int) => true);
    r := Library.Default() + Library.Default(4) + b;
    var it := new Library.It(3);
    r := r + it.x;
    ghost var z: int := Library.Lemma(3);
  }

  method Subsets(s: Library.Subset) returns (r: int) {
    var t: seq<int> := s;
    r := if |s| > 0 then s[0] + 1 else 0;
    var u := set x <- s :: x + 1;
  }

  method Failures() returns (r: Library.Result, t: int) {
    var y: int;
    y, t :- Library.Get(2);
    return Library.Ok(y + t), t;
  }

  method Failure() returns (r: M.Outcome) {
    var y: int :- Library.Try();
    r := M.Good(y);
  }

  class K extends Library.Tr<int> {
    constructor() { w := 3; }
    method Y(x: int) returns (r: int) { r := x + w; }
  }
}
