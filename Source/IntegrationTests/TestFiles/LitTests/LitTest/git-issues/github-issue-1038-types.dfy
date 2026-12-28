// RUN: %testDafnyForEachCompiler --compilers cs,java,js,go,py "%s" -- --type-system-refresh=true --general-traits=datatype

module Types {
  class c {
    constructor () {}
    function F(): int { 1 }
    static method S() { print "c "; }
  }
  class C {
    constructor () {}
    function F(): int { 2 }
    static method S() { print "C\n"; }
  }

  datatype d = a(x: int) | A(x: int) | b {
    function F(): int { if a? then 1 else if A? then 2 else 3 }
  }
  datatype D = a(x: int) | A(y: int)
  datatype r = r(z: int)
  datatype R<X> = r(z: X)

  trait t extends object {
    function F(): int
    const q: int := 3
  }
  trait T extends object {
    function F(): int
    const q: int := 4
  }
  class e extends t {
    constructor () {}
    function F(): int { 5 }
  }
  class E extends T {
    constructor () {}
    function F(): int { 6 }
  }

  newtype n = x: int | 0 <= x < 100 {
    function F(): int { 7 }
  }
  newtype N = x: int | 0 <= x < 200 {
    function F(): int { 8 }
  }

  type s = x: int | x > 4 witness 5
  type S = x: int | x > 5 witness 6
  type synonym = c
  type Synonym = C
}

module Other {
  // Three types whose names are equal if case is ignored
  class cC {
    constructor () {}
    const z: int := 10
  }
  class CC {
    constructor () {}
    const z: int := 11
  }
  class Cc {
    constructor () {}
    const z: int := 12
  }
}

// The file of the class of the predefined type "nat" is nat.java
class nAT {
  constructor () {}
  const z: int := 9
}

method Classes() {
  Types.c.S();
  Types.C.S();
  var c := new Types.c();
  var C: Types.C := new Types.C();
  print c.F(), " ", C.F(), "\n";
  var o: object := c;
  print o is Types.c, " ", o is Types.C, "\n";
  var array_ := new Types.c[1](_ => c);
  var synonym: Types.synonym := c;
  var other: Types.Synonym := C;
  print array_[0].F(), " ", synonym.F(), " ", other.F(), "\n";
  var x := new Other.cC();
  var y := new Other.CC();
  var z := new Other.Cc();
  var n := new nAT();
  var small: nat := 3;
  print x.z, " ", y.z, " ", z.z, " ", n.z, " ", small, "\n";
}

method Datatypes() {
  var v := [Types.d.a(1), Types.d.A(2), Types.d.b];
  for i := 0 to 3 {
    print v[i], " ", v[i].F(), " ", v[i].a?, " ", v[i].A?, " ";
    match v[i] {
      case a(x) => print "a", x, "\n";
      case A(x) => print "A", x, "\n";
      case b => print "b\n";
    }
  }
  print v[0].x, " ", v[1].x, " ", v[0] == Types.d.A(1), " ", v[1].(x := 5), "\n";
  var w := [Types.D.a(1), Types.D.A(2)];
  print w, " ", w[1].y, "\n";
  print Types.r.r(4), " ", Types.R.r(true).z, " ", Types.R<int>.r(5), "\n";
}

method Default<X(0)>() {
  var x: X := *;
  print x, " ";
}

method Main() {
  Classes();
  Datatypes();
  var t: Types.t := new Types.e();
  var T: Types.T := new Types.E();
  print t.F(), " ", T.F(), " ", t.q, " ", T.q, "\n";
  var n: Types.n := 3;
  var N: Types.N := 4;
  print n.F(), " ", N.F(), "\n";
  Default<Types.s>();
  Default<Types.S>();
  Default<Types.n>();
  Default<Types.d>();
  print "\n";
}
