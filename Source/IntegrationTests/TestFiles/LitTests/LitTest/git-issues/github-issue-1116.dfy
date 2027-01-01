// RUN: %testDafnyForEachCompiler --compilers java,go "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=datatype

// https://github.com/erniecohen/dafny/issues/1116: Java programs with a module named like a class of java.lang, or "java", did not compile.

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
module Math refines Body { }
module Object refines Body { }
module String refines Body { }
module Integer refines Body { }
module System refines Body { }
module Record refines Body { }
module Exception refines Body { }
module java refines Body { }

// Only the first part of the name of a package can mean a class
module Outer {
  module Math { function F(): int { 8 } }
}
module Thread {
  module Error { function F(): int { 9 } }
}

method Main() {
  print Math.F(), Math.D(true).x, Math.E1(2).n, Math.E.E2.E1?, Math.Up(1).tail.head, forall x: Math.Small {:trigger} :: x < 9, Math.T.S(), Math.C.c, " ";
  var c0 := new Math.C();
  var c0': Math.T := c0;
  var c0'' := new Math.Odd[1];
  print c0.f, c0'.G(), c0''[0], "\n";

  print Object.F(), Object.D(true).x, Object.E1(2).n, Object.E.E2.E1?, Object.Up(1).tail.head, forall x: Object.Small {:trigger} :: x < 9, Object.T.S(), Object.C.c, " ";
  var c1 := new Object.C();
  var c1': Object.T := c1;
  var c1'' := new Object.Odd[1];
  print c1.f, c1'.G(), c1''[0], "\n";

  print String.F(), String.D(true).x, String.E1(2).n, String.E.E2.E1?, String.Up(1).tail.head, forall x: String.Small {:trigger} :: x < 9, String.T.S(), String.C.c, " ";
  var c2 := new String.C();
  var c2': String.T := c2;
  var c2'' := new String.Odd[1];
  print c2.f, c2'.G(), c2''[0], "\n";

  print Integer.F(), Integer.D(true).x, Integer.E1(2).n, Integer.E.E2.E1?, Integer.Up(1).tail.head, forall x: Integer.Small {:trigger} :: x < 9, Integer.T.S(), Integer.C.c, " ";
  var c3 := new Integer.C();
  var c3': Integer.T := c3;
  var c3'' := new Integer.Odd[1];
  print c3.f, c3'.G(), c3''[0], "\n";

  print System.F(), System.D(true).x, System.E1(2).n, System.E.E2.E1?, System.Up(1).tail.head, forall x: System.Small {:trigger} :: x < 9, System.T.S(), System.C.c, " ";
  var c4 := new System.C();
  var c4': System.T := c4;
  var c4'' := new System.Odd[1];
  print c4.f, c4'.G(), c4''[0], "\n";

  print Record.F(), Record.D(true).x, Record.E1(2).n, Record.E.E2.E1?, Record.Up(1).tail.head, forall x: Record.Small {:trigger} :: x < 9, Record.T.S(), Record.C.c, " ";
  var c5 := new Record.C();
  var c5': Record.T := c5;
  var c5'' := new Record.Odd[1];
  print c5.f, c5'.G(), c5''[0], "\n";

  print Exception.F(), Exception.D(true).x, Exception.E1(2).n, Exception.E.E2.E1?, Exception.Up(1).tail.head, forall x: Exception.Small {:trigger} :: x < 9, Exception.T.S(), Exception.C.c, " ";
  var c6 := new Exception.C();
  var c6': Exception.T := c6;
  var c6'' := new Exception.Odd[1];
  print c6.f, c6'.G(), c6''[0], "\n";

  print java.F(), java.D(true).x, java.E1(2).n, java.E.E2.E1?, java.Up(1).tail.head, forall x: java.Small {:trigger} :: x < 9, java.T.S(), java.C.c, " ";
  var c7 := new java.C();
  var c7': java.T := c7;
  var c7'' := new java.Odd[1];
  print c7.f, c7'.G(), c7''[0], "\n";
  print Outer.Math.F(), Thread.Error.F(), "\n";
}
