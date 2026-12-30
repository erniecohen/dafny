// RUN: %testDafnyForEachCompiler --compilers cs,java,go "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=datatype

// https://github.com/erniecohen/dafny/issues/1112: modules whose names differ only in case were one package in Java, where the file system ignores case,
// and Go did not allow to import both.

abstract module Body {
  function F(): int { 3 }
  datatype D<X> = D(x: X)
  datatype E = E1(n: nat) | E2
  codatatype Stream = Next(head: int, tail: Stream)
  function Up(n: int): Stream { Next(n, Up(n + 1)) }
  newtype Small = x: int | 0 <= x < 10
  newtype Odd = x: int | x % 2 == 1 witness 7
  trait T extends object {
    function G(): int
    static function S(): int { 4 }
  }
  class C extends T {
    var f: Small
    static const c := 5
    constructor () { f := 6; }
    function G(): int { 7 }
  }
}
module Util refines Body { }
module util refines Body { function Which(): int { 1 } }
module UTIL refines Body { function Which(): int { 2 } }
module Dafny { function F(): int { 5 } } // the package of the Java runtime library is "dafny"
module Outer {
  module inner { function F(): int { 1 } }
  module Inner {
    module Deep { function F(): int { 2 } }
    module deep { function F(): int { 3 } }
  }
}
module outer {
  import util
  module Inner { function F(): int { 4 } }
  function F(): int { util.Which() }
}

method Main() {
  print Util.F(), Util.D(true).x, Util.E1(2).n, Util.E.E2.E1?, Util.Up(1).tail.head, forall x: Util.Small {:trigger} :: x < 9, Util.T.S(), Util.C.c, " ";
  var c0 := new Util.C();
  var c0': Util.T := c0;
  var c0'' := new Util.Odd[1];
  print c0.f, c0'.G(), c0''[0], "\n";

  print util.F(), util.D(true).x, util.E1(2).n, util.E.E2.E1?, util.Up(1).tail.head, forall x: util.Small {:trigger} :: x < 9, util.T.S(), util.C.c, " ";
  var c1 := new util.C();
  var c1': util.T := c1;
  var c1'' := new util.Odd[1];
  print c1.f, c1'.G(), c1''[0], "\n";

  print UTIL.F(), UTIL.D(true).x, UTIL.E1(2).n, UTIL.E.E2.E1?, UTIL.Up(1).tail.head, forall x: UTIL.Small {:trigger} :: x < 9, UTIL.T.S(), UTIL.C.c, " ";
  var c2 := new UTIL.C();
  var c2': UTIL.T := c2;
  var c2'' := new UTIL.Odd[1];
  print c2.f, c2'.G(), c2''[0], "\n";
  print Outer.inner.F(), Outer.Inner.Deep.F(), Outer.Inner.deep.F(), outer.Inner.F(), " ", outer.F(), UTIL.Which(), Dafny.F(), "\n";
}
