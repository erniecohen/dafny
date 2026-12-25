// The types of refined local variables: inherited, repeated, spelled differently, and replaced with the
// abstract types they come from.
abstract module A {
  type T(==, 0)
  type U(0)
  type Elem(0)
  type Pair<X> = (X, nat)
  datatype D<X> = Nil | Cons(x: X, d: D<X>)
  class C<X> { }
  method Omitted() returns (r: int) ensures r >= 0 {
    var x: nat :| true;
    r := x;
  }
  method Repeated() returns (r: int) ensures r >= 0 {
    var x: nat, y: int := *, *;
    r := x;
  }
  method Synonym() returns (r: nat) {
    var p: Pair<int> := *;
    r := p.1;
  }
  method Abstract(t: T, u: U, e: Elem) {
    var a: T := *;
    var b: seq<U> := *;
    var d: D<Elem> := *;
  }
  method Inferred(t: T, s: set<nat>) requires s != {} {
    var a :| a == t;
    var n :| n in s;
  }
  method Generic<G(0)>(g: G, c: C<G>) {
    var h: G := *;
    var k: C<G> := *;
    var m: C?<G> := *;
    var f: G -> bool := *;
  }
}

module B refines A {
  type T = int
  datatype U = U1 | U2
  type Elem = nat
  method Omitted... {
    var x := 5;
  }
  method Repeated... {
    var x: nat, y: int := 1, -1;
  }
  method Synonym... {
    var p: (int, nat) := (-1, 2);
  }
  method Abstract... {
    var a: int := 3;
    var b: seq<U> := [U1];
    var d: D<nat> := Cons(4, Nil);
  }
  method Inferred... {
    var a := t;
    ...;
  }
  method Generic... {
    var h: G := g;
    var k: C<G> := c;
    var m: C?<G> := null;
    var f := (x: G) => true;
  }
}

method Main() {
  var o := B.Omitted();
  var r := B.Repeated();
  var s := B.Synonym();
  print o, " ", r, " ", s, "\n";
}
