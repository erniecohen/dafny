// RUN: %testDafnyForEachCompiler --compilers cs,go "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=datatype

// https://github.com/erniecohen/dafny/issues/1122: C# programs did not compile, or used the wrong module, if a module had the name of a type of .NET that
// the runtime or the generated code uses, of a method of "object", or of something that is declared where the module is used.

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
module Console refines Body { }
module Math refines Body { }
module BigInteger refines Body { }
module Exception refines Body { }
module Attribute refines Body { }
module Action refines Body { }
module Tuple refines Body { }
module Int32 refines Body { }
module FuncExtensions refines Body { }
module GetType refines Body { }
module Equals refines Body { }
module MemberwiseClone refines Body { }

// Declarations that hide the module
module B {
  function F(): int { 3 }
  datatype D = D(x: int)
}
module A {
  import X = B
  module B { function F(): int { 4 } }
  function G(): int { 10 * X.F() + B.F() }
}
module A' {
  import X = B
  function G(B: int): int { B + X.F() + X.D(1).x }
  class B {
    constructor () { }
    function H(): int { X.F() + X.D(2).x }
  }
}

method Main() {
  print Console.F(), Console.D(true).x, Console.E1(2).n, Console.E.E2.E1?, Console.Up(1).tail.head, forall x: Console.Small {:trigger} :: x < 9, Console.T.S(), Console.C.c, " ";
  var c0 := new Console.C();
  var c0': Console.T := c0;
  var c0'' := new Console.Odd[1];
  print c0.f, c0'.G(), c0''[0], "\n";

  print Math.F(), Math.D(true).x, Math.E1(2).n, Math.E.E2.E1?, Math.Up(1).tail.head, forall x: Math.Small {:trigger} :: x < 9, Math.T.S(), Math.C.c, " ";
  var c1 := new Math.C();
  var c1': Math.T := c1;
  var c1'' := new Math.Odd[1];
  print c1.f, c1'.G(), c1''[0], "\n";

  print BigInteger.F(), BigInteger.D(true).x, BigInteger.E1(2).n, BigInteger.E.E2.E1?, BigInteger.Up(1).tail.head, forall x: BigInteger.Small {:trigger} :: x < 9, BigInteger.T.S(), BigInteger.C.c, " ";
  var c2 := new BigInteger.C();
  var c2': BigInteger.T := c2;
  var c2'' := new BigInteger.Odd[1];
  print c2.f, c2'.G(), c2''[0], "\n";

  print Exception.F(), Exception.D(true).x, Exception.E1(2).n, Exception.E.E2.E1?, Exception.Up(1).tail.head, forall x: Exception.Small {:trigger} :: x < 9, Exception.T.S(), Exception.C.c, " ";
  var c3 := new Exception.C();
  var c3': Exception.T := c3;
  var c3'' := new Exception.Odd[1];
  print c3.f, c3'.G(), c3''[0], "\n";

  print Attribute.F(), Attribute.D(true).x, Attribute.E1(2).n, Attribute.E.E2.E1?, Attribute.Up(1).tail.head, forall x: Attribute.Small {:trigger} :: x < 9, Attribute.T.S(), Attribute.C.c, " ";
  var c4 := new Attribute.C();
  var c4': Attribute.T := c4;
  var c4'' := new Attribute.Odd[1];
  print c4.f, c4'.G(), c4''[0], "\n";

  print Action.F(), Action.D(true).x, Action.E1(2).n, Action.E.E2.E1?, Action.Up(1).tail.head, forall x: Action.Small {:trigger} :: x < 9, Action.T.S(), Action.C.c, " ";
  var c5 := new Action.C();
  var c5': Action.T := c5;
  var c5'' := new Action.Odd[1];
  print c5.f, c5'.G(), c5''[0], "\n";

  print Tuple.F(), Tuple.D(true).x, Tuple.E1(2).n, Tuple.E.E2.E1?, Tuple.Up(1).tail.head, forall x: Tuple.Small {:trigger} :: x < 9, Tuple.T.S(), Tuple.C.c, " ";
  var c6 := new Tuple.C();
  var c6': Tuple.T := c6;
  var c6'' := new Tuple.Odd[1];
  print c6.f, c6'.G(), c6''[0], "\n";

  print Int32.F(), Int32.D(true).x, Int32.E1(2).n, Int32.E.E2.E1?, Int32.Up(1).tail.head, forall x: Int32.Small {:trigger} :: x < 9, Int32.T.S(), Int32.C.c, " ";
  var c7 := new Int32.C();
  var c7': Int32.T := c7;
  var c7'' := new Int32.Odd[1];
  print c7.f, c7'.G(), c7''[0], "\n";

  print FuncExtensions.F(), FuncExtensions.D(true).x, FuncExtensions.E1(2).n, FuncExtensions.E.E2.E1?, FuncExtensions.Up(1).tail.head, forall x: FuncExtensions.Small {:trigger} :: x < 9, FuncExtensions.T.S(), FuncExtensions.C.c, " ";
  var c8 := new FuncExtensions.C();
  var c8': FuncExtensions.T := c8;
  var c8'' := new FuncExtensions.Odd[1];
  print c8.f, c8'.G(), c8''[0], "\n";

  print GetType.F(), GetType.D(true).x, GetType.E1(2).n, GetType.E.E2.E1?, GetType.Up(1).tail.head, forall x: GetType.Small {:trigger} :: x < 9, GetType.T.S(), GetType.C.c, " ";
  var c9 := new GetType.C();
  var c9': GetType.T := c9;
  var c9'' := new GetType.Odd[1];
  print c9.f, c9'.G(), c9''[0], "\n";

  print Equals.F(), Equals.D(true).x, Equals.E1(2).n, Equals.E.E2.E1?, Equals.Up(1).tail.head, forall x: Equals.Small {:trigger} :: x < 9, Equals.T.S(), Equals.C.c, " ";
  var c10 := new Equals.C();
  var c10': Equals.T := c10;
  var c10'' := new Equals.Odd[1];
  print c10.f, c10'.G(), c10''[0], "\n";

  print MemberwiseClone.F(), MemberwiseClone.D(true).x, MemberwiseClone.E1(2).n, MemberwiseClone.E.E2.E1?, MemberwiseClone.Up(1).tail.head, forall x: MemberwiseClone.Small {:trigger} :: x < 9, MemberwiseClone.T.S(), MemberwiseClone.C.c, " ";
  var c11 := new MemberwiseClone.C();
  var c11': MemberwiseClone.T := c11;
  var c11'' := new MemberwiseClone.Odd[1];
  print c11.f, c11'.G(), c11''[0], "\n";
  var b := new A'.B();
  print A.G(), " ", A'.G(1), " ", b.H(), "\n";
}
