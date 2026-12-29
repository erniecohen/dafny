// RUN: %testDafnyForEachCompiler --compilers cs,java,js,go "%s" -- --type-system-refresh=true --general-traits=datatype
// NONUNIFORM: The option for replaceable modules is specific to Python
// RUN: %baredafny translate py --no-verify --python-reorder-replacements --type-system-refresh=true --general-traits=datatype --include-runtime --output "%t.dir/program" "%s"
// RUN: python3 "%t.dir/program-py/__main__.py" > "%t"
// RUN: %diff "%s.expect" "%t"

replaceable module A {
  import Low
  trait Tr {
    function V(): int
    function Heir(): int { 13 }
  }
  trait Up extends Tr {
    function W(): int { 1 }
  }
  type T extends Tr {
    function V(): int
  }
  type G extends Up {
    function V(): int
  }
  trait Generic<X> {
    function Q(): int
  }
  type P<X> extends Generic<X> {
    function Q(): int
  }
  type H extends Low.Base
  method MakeT() returns (t: T)
  method MakeG() returns (g: G)
  method MakeP() returns (p: P<int>)
  method MakeH() returns (h: H)

  // In Go, both names are capitalized
  datatype pair = pair(x: int, y: int)
  datatype Pair = Pair(z: int)
  class box {
    constructor () {}
    function F(): int { 20 }
  }
  class Box {
    constructor () {}
    function F(): int { 21 }
  }

  // The module that replaces this one also has a class "Late"
  class late {
    constructor () {}
    function F(): int { 22 }
  }
}

module Low {
  trait Base {
    const c: int := 9
  }
}

module Client {
  import A
  import Low

  datatype Own extends A.Up = Own {
    function V(): int { 12 }
  }

  // The member of the trait is emitted for the module that replaces A
  class V extends A.Tr {
    constructor () {}
    function V(): int { 14 }
  }

  class Heir extends A.Tr {
    constructor () {}
    function V(): int { 15 }
  }

  method Run() {
    var t := A.MakeT();
    var u: A.Tr := t;
    print u.V(), "\n";
    var g := A.MakeG();
    var v: A.Up := g;
    var w: A.Tr := g;
    var x: A.Tr := v;
    print v.V(), " ", v.W(), " ", w.V(), " ", x.V(), "\n";
    var p := A.MakeP();
    var q: A.Generic<int> := p;
    print q.Q(), "\n";
    var h := A.MakeH();
    var b: Low.Base := h;
    print b.c, "\n";
    var o: A.Tr := Own;
    print o.V(), "\n";
    var c := new V();
    var d := new Heir();
    var ts: seq<A.Tr> := [t, g, Own, c, d];
    for i := 0 to |ts| {
      print ts[i].V(), " ", ts[i].Heir(), " ";
    }
    print c.V(), " ", d.Heir(), "\n";
    var f: A.T -> A.Tr := (a: A.T) => a;
    print f(t).V(), "\n";
    print A.pair(1, 2).y, " ", A.Pair(3).z, "\n";
    var box := new A.box();
    var Box := new A.Box();
    var late := new A.late();
    print box.F(), " ", Box.F(), " ", late.F(), "\n";
  }
}

module B replaces A {
  datatype T = T(i: int) {
    function V(): int { i }
  }
  datatype G = G(x: int) | NoG {
    function V(): int { 8 }
  }
  datatype P<X> = P(x: X) | NoP {
    function Q(): int { 10 }
  }
  datatype H = H(i: int) | NoH
  class Late {
    constructor () {}
    function F(): int { 23 }
  }
  method MakeT ... { t := T(7); }
  method MakeG ... { g := G(7); }
  method MakeP ... { p := P(7); }
  method MakeH ... { h := NoH; }
}

method Main() {
  Client.Run();
}
