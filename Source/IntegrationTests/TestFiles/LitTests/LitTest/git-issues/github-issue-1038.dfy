// RUN: %testDafnyForEachCompiler --compilers cs,java,js,go,py "%s" -- --type-system-refresh=true --general-traits=datatype

module Library {
  trait T {
    function K(): int
    method M(x: int) returns (r: int)
  }

  trait U extends T {
    function J(): int { 9 }
  }

  class Other extends T {
    constructor () {}
    function K(): int { 44 }
    method M(x: int) returns (r: int) { r := x + 2; }
  }

  trait Generic<X> {
    function P(x: X): X
  }
}

// The trait is in another module, and is a parent of the parent of this class
class K extends Library.U {
  constructor () {}
  function K(): int { 33 } by method { return 33; }
  method M(x: int) returns (r: int) { r := x + 1; }
}

class M extends Library.T {
  constructor () {}
  function K(): int { 55 } by method { return 55; }
  method M(x: int) returns (r: int) { r := x + 3; }
}

class P<Y> extends Library.Generic<Y> {
  constructor () {}
  function P(x: Y): Y { x }
}

method Methods() {
  var k := new K();
  var m := new M();
  var o := new Library.Other();
  var ts: seq<Library.T> := [k, m, o];
  for i := 0 to 3 {
    var t := ts[i];
    var r := t.M(10);
    var f := t.K;
    print t.K(), " ", r, " ", f(), "\n";
  }
  var r := k.M(1);
  print k.K(), " ", r, " ", k.J(), "\n";
  var p := new P<int>();
  var g: Library.Generic<int> := p;
  print g.P(4), " ", p.P(5), "\n";
}

// Constants and fields, which these classes inherit
trait Fields extends object {
  const Constant: int := 3
  var Field: int
  const Late: int
}

class Constant extends Fields {
  constructor () { Late := 1; Field := 2; }
}

class Field extends Fields {
  constructor () { Late := 4; Field := 5; }
}

class Late extends Fields {
  constructor () { Late := 6; Field := 7; }
}

method Constants() {
  var c := new Constant();
  var f := new Field();
  var l := new Late();
  c.Field := c.Field + 10;
  f.Field := f.Field + 10;
  var ts: seq<Fields> := [c, f, l];
  for i := 0 to 3
    modifies set t <- ts
  {
    var t := ts[i];
    t.Field := t.Field + 100;
    print t.Constant, " ", t.Field, " ", t.Late, "\n";
  }
  print c.Constant, " ", c.Field, " ", c.Late, " ", f.Constant, " ", f.Field, " ", f.Late, " ", l.Constant, " ", l.Field, " ", l.Late, "\n";
}

// Methods with a body, which these types inherit
trait Bodies {
  function Heir(): int { 1 }
  function Data(): int { 2 }
  method Print() { print "Print "; }
}

class Heir extends Bodies {
  constructor () {}
}

class Print extends Bodies {
  constructor () {}
}

datatype Data extends Bodies = Data(x: int) | NoData

method Inherited() {
  var h := new Heir();
  var p := new Print();
  var ts: seq<Bodies> := [h, p, NoData];
  for i := 0 to 3 {
    ts[i].Print();
    print ts[i].Heir(), " ", ts[i].Data(), "\n";
  }
  h.Print();
  p.Print();
  print h.Heir(), " ", p.Heir(), " ", Data(3).Data(), "\n";
}

// The trait has the name of its own member
trait Self {
  function Self(): int
  const Child: int := 4
}

trait Child extends Self {
}

class Grandchild extends Child {
  constructor () {}
  function Self(): int { 5 }
}

datatype Variant extends Shape = Variant(x: int) | Other {
  function Variant(): int { 6 }
}

trait Shape {
  function Variant(): int
}

method Traits() {
  var g := new Grandchild();
  var s: Self := g;
  var c: Child := g;
  print s.Self(), " ", c.Self(), " ", g.Self(), " ", s.Child, " ", c.Child, " ", g.Child, "\n";
  var v: Shape := Other;
  print v.Variant(), " ", Variant(1).Variant(), "\n";
}

method Main() {
  Methods();
  Constants();
  Inherited();
  Traits();
}
