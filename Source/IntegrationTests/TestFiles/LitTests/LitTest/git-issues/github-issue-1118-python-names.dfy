// RUN: %testDafnyForEachCompiler --compilers js,py "%s" -- --type-system-refresh=true --general-traits=datatype

// The files of these modules would hide modules of Python that the runtime loads, or would never be loaded

module copy {
  class C { static const c := 3 }
}
module time { function F(): int { 4 } }
module typing { datatype D = D(int) | E }
module itertools { function F(): int { 5 } }
module math { newtype byte = x: int | 0 <= x < 256 }
module sys { function F(): int { 6 } }
module dafnyArgs {
  import copy
  import Everything
  // A type or a parameter must not hide a module that is used here
  datatype time = T(x: int) {
    function F(): int { x + copy.C.c }
  }
  function Parameters(copy: int, T: int): int { copy + time.T(T).x }
  method {:main} Run() {
    print copy.C.c, " ", T(1).F(), " ", Parameters(3, 4), "\n";
    Everything.Run();
  }
}

// These types have the names of things that are imported from modules of Python

module Classes {
  datatype floor = A(x: int) | B
  class count { constructor () {} }
  datatype Any = A2(x: int) | B2
  datatype Callable = A3(f: int -> int) | B3
  datatype TypeVar<T> = A4(x: T) | B4
  datatype NamedTuple = A5(x: int) | B5
  codatatype Stream = Next(NamedTuple: int, tail: Stream)

  method Default<T(0)>() returns (t: T) { t := *; }

  method Test() {
    var r := 2.5;
    var c := new count();
    var n: nat :| n > 2 && n < 4;
    var f: int -> int := x => x + 1;
    var d := Default<TypeVar<int>>();
    print r.Floor, " ", n, " ", A(3), " ", A2(4), " ", A3(f).f(4), " ", A4(6), " ", A5(7), " ", d.B4?, "\n";
  }
}

module Parameters {
  import math

  datatype D = Pair(self: int, x: int)

  function Sum(floor: real, count: int, D: int): int {
    floor.Floor + count + Pair(1, D).x
  }

  method Search(count: int, math: math.byte) returns (floor: int)
    requires count > 2
  {
    floor := math as int;
    var n: nat :| n == count + 1;
    print n, " ";
    floor := floor + 2.5.Floor;
  }

  trait T {
    method Instance(self: int) returns (r: int) { r := self + 1; }
    function Function(self: int): int { self + 2 }
  }

  class C extends T {
    var n: int
    constructor (self: int) ensures n == self { n := self; }
    method Out() returns (self: int) { self := n; }
    static function Static(self: int): int { self }
  }

  newtype N = int {
    function Receiver(self: int): int { self + this as int }
  }

  iterator Iterate(self: int) yields (x: int) {
    yield self + 1;
  }

  method Test() {
    print Sum(2.5, 3, 4), " ";
    var s := Search(5, 6);
    var c := new C(7);
    var i := c.Instance(8);
    var o := c.Out();
    var it := new Iterate(9);
    var more := it.MoveNext();
    print s, " ", i, " ", o, " ", c.Function(10), " ", C.Static(11), " ", Pair(12, 13).self, " ", (14 as N).Receiver(1), " ", it.x, " ", it.self, "\n";
  }
}

module Everything {
  import time
  import typing
  import itertools
  import math
  import sys
  import Classes
  import Parameters

  method Run() {
    var bytes := set b: math.byte {:trigger b as int} | 3 <= b < 5;
    print time.F(), " ", typing.D(3), " ", typing.D.E.E?, " ", itertools.F(), " ", |bytes|, " ", sys.F(), "\n";
    Classes.Test();
    Parameters.Test();
  }
}
