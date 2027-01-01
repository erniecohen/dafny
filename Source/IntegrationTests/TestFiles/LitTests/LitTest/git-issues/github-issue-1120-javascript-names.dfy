// RUN: %testDafnyForEachCompiler --compilers js,py "%s" -- --type-system-refresh=true --general-traits=datatype

// Inside a JavaScript class, its own name hides that of a module or of something that the generated code uses. So do parameters.

class BigNumber {
  static function F(): int { 3 }
  static method New() returns (a: array<int>) ensures a.Length == 2 {
    a := new int[2](i => i + 4);
  }
}

module Arrays {
  class Array {
    var a: array<int>
    constructor () ensures fresh(a) && a.Length == 3 { a := new int[3]; new; a[1] := 1; }
  }
  trait Number {
    function F(): real { 2.5 }
  }
  class Implementer extends Number {
    constructor () {}
  }
  method Test() {
    var c := new Array();
    var n := new Implementer();
    print c.a[1], " ", n.F(), "\n";
  }
}

module A {
  function F(): int { 40 }
  datatype X = X(int)
}

module B {
  import Imported = A

  class A {
    var x: Imported.X
    constructor () { x := Imported.X(3); }
    method Test() { print Imported.F(), " ", x, "\n"; }
  }

  function Sum(A: int, BigNumber: int, Array: int): int {
    A + BigNumber + Array + Imported.F() + 1000
  }

  method Parameters(A: int, BigNumber: int, Array: int) returns (Object: int) {
    var a := new int[3];
    print Imported.X(A), " ";
    Object := a.Length + Sum(A, BigNumber, Array);
  }

  datatype Formals = Formals(A: int, BigNumber: int, Array: seq<int>) {
    function Total(): int { A + BigNumber + |Array| + Imported.F() }
  }

  codatatype dt = dt(initializer: int, tail: dt) {
    static function From(n: int): dt { dt(n, From(n + 1)) }
  }

  codatatype initializer = More(dt: int, tail: initializer) {
    static function From(n: int): initializer { More(n, From(n + 1)) }
  }

  iterator Iterate(BigNumber: int, A: int) yields (Array: int) {
    var a := new int[3];
    yield BigNumber + A + a.Length + Imported.F() + 1000;
  }
}

method Main() {
  var a := BigNumber.New();
  print BigNumber.F(), " ", a[1], "\n";
  Arrays.Test();
  var c := new B.A();
  c.Test();
  var r := B.Parameters(1, 2, 3);
  print r, "\n";
  print B.Formals(1, 2, [3]), " ", B.Formals(1, 2, [3]).Total(), " ", B.Formals(1, 2, [3]).BigNumber, "\n";
  print B.dt.From(5).tail.initializer, " ", B.initializer.From(6).tail.dt, "\n";
  var i := new B.Iterate(1, 2);
  var more := i.MoveNext();
  print more, " ", i.Array, " ", i.BigNumber, "\n";
}
