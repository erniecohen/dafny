// RUN: %testDafnyForEachCompiler --compilers js,py "%s" -- --type-system-refresh=true --general-traits=datatype

// A member with the name of its type has another name in Python, and constants must be declared and used with the same one

class C {
  const C: int := 3
  constructor () {}
}

trait T {
  const T: int
  const D: int := 7
  const list: int // this name is reserved in Python
}

class A extends T {
  constructor () { T := 5; list := 12; }
  method Print() { print this.T, " ", D, "\n"; }
}

class D extends T {
  constructor () { T := 6; list := 13; }
}

class Unassigned<X(0)> {
  const Unassigned: X
  const list: int
  constructor () { new; }
}

class Assigned {
  const list: int
  constructor () { list := 8; }
}

datatype E = E(x: int) {
  const E := x + 1
}

newtype N = int {
  const N := 9
  static const S := 10
}

trait S {
  static const S := 11
}

method Main() {
  var c := new C();
  var a := new A();
  a.Print();
  var d := new D();
  var t: T := d;
  print c.C, " ", d.D, " ", d.T, " ", t.D, " ", t.T, " ", a.list, " ", t.list, "\n";
  var u := new Unassigned<int>();
  var v := new Assigned();
  print u.Unassigned, " ", u.list, " ", v.list, "\n";
  print E(3).E, " ", (3 as N).N, " ", N.S, " ", S.S, "\n";
}
