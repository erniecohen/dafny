// RUN: %testDafnyForEachCompiler --compilers cs,java,js,go,py "%s" -- --type-system-refresh=true --general-traits=datatype

// A type may come before the traits that it extends.
class Early extends Trait {
  constructor () {}
}

class Both extends Generic<int>, Trait {
  constructor () {}
}

datatype Data extends Named = Empty | Full(x: int)

datatype Option<X> extends Generic<X> = None | Some(value: X)

trait Trait extends Parent {
  method M() {
    print "Trait ";
    P();
  }
}

trait Parent {
  method P() {
    print "Parent\n";
  }
}

trait Generic<X> {
  function Id(x: X): X { x }
}

trait Named {
  const size := 5
  function F(): int { 7 }
}

class Late extends Trait {
  constructor () {}
}

module Outer {
  class C extends Inner.InnerTrait, OuterTrait {
    constructor () {}
  }

  trait OuterTrait {
    const c := 5
  }

  module Inner {
    class D extends InnerTrait {
      constructor () {}
    }

    trait InnerTrait {
      static const s := 6
      function H(): int { s }
    }
  }
}

// The only parent of this datatype comes later
module DatatypeFirst {
  datatype D extends T = D(x: int) {
    function Get(): int { x }
  }

  trait T {
    function Get(): int
  }
}

// The parent comes first in the source, but a refinement that redeclares the type puts the type before the traits it inherits
abstract module Abstract {
  trait Tr {
    function V(): int
  }

  type T extends Tr {
    function V(): int
  }
}

module Refined refines Abstract {
  datatype T = T(i: int) {
    function V(): int { i }
  }
}

method Main() {
  var early := new Early();
  early.M();
  var both := new Both();
  both.M();
  var late := new Late();
  late.M();
  print both.Id(4), " ", Some(true).Id(false), "\n";

  var data := Full(1);
  var named: Named := Empty;
  print data.F(), " ", named.F(), " ", named.size, "\n";

  var c := new Outer.C();
  var d := new Outer.Inner.D();
  print c.H(), " ", c.c, " ", d.H(), "\n";

  var first: DatatypeFirst.T := DatatypeFirst.D(3);
  var refined: Refined.Tr := Refined.T(7);
  print first.Get(), " ", refined.V(), "\n";
}
