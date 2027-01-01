// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 --compilers cs,js,go,py "%s"

// Regression (https://github.com/erniecohen/dafny/issues/1018): Go code did not compile for a function by method that overrides a
// function of a generic trait, for the function value of an override, for a trait or datatype whose name is not capitalized or is
// `String`, and for members whose names differ only in the case of the first letter.
// Java does not compile the overrides either (issue 992).

newtype u8 = x: int | 0 <= x < 256

trait Getter<X> {
  function Get(x: X): X
}

trait ByteGetter extends Getter<u8> {
  function Get(x: u8): u8 {
    x
  } by method {
    if x == 9 { return 9; }
    var r := x;
    return r;
  }
}

class InheritsByMethod extends ByteGetter {
  constructor() {}
}

class ByMethod extends Getter<u8> {
  constructor() {}
  function Get(x: u8): u8 { x } by method { return x; }
}

class Plain extends Getter<u8> {
  constructor() {}
  function Get(x: u8): u8 { x }
}

trait WithDescriptor<X> {
  function Make<T(0)>(x: X): X
}

class ExtendsWithDescriptor extends WithDescriptor<u8> {
  constructor() {}
  function Make<T(0)>(x: u8): u8 { x }
}

class Functions extends Getter<u8 -> u8> {
  constructor() {}
  function Get(f: u8 -> u8): u8 -> u8 { f } by method { return f; }
}

method Overrides() {
  var i := new InheritsByMethod();
  var g: Getter<u8> := i;
  print g.Get(200), " ", g.Get(9), " ", i.Get(201), " ";
  var f, h := i.Get, g.Get;
  print f(5), " ", h(6), "\n";

  var b := new ByMethod();
  g := b;
  f, h := b.Get, g.Get;
  print b.Get(1), " ", g.Get(2), " ", f(3), " ", h(4), "\n";

  var p := new Plain();
  f := p.Get;
  print f(5), "\n";

  var d := new ExtendsWithDescriptor();
  f := d.Make<int>;
  print f(6), "\n";

  var e := new Functions();
  var ge: Getter<u8 -> u8> := e;
  var ef := e.Get;
  print e.Get(x => x)(7), " ", ge.Get(x => x)(8), " ", ef(x => x)(9), "\n";
}

trait lower {
  const c: int
  function C(): int
}

class ExtendsLower extends lower {
  constructor() { c := 3; }
  function C(): int { 4 } by method { return 4; }
}

trait Lower2 extends lower {
  const e: int
  function E(): int
}

class Both extends Lower2 {
  constructor() { c := 5; e := 7; }
  function C(): int { 6 }
  function E(): int { 8 }
  function F(): int { 9 }
  const f: int := 10
}

class TwoByMethod {
  constructor() {}
  function c(): int { 11 } by method { return 11; }
  function C(): int { 12 } by method { return 12; }
}

method Capitals() {
  var l: lower := new ExtendsLower();
  print l.c, " ", l.C(), "\n";
  var b: Both := new Both();
  l := b;
  var l2: Lower2 := b;
  print l.c, " ", l.C(), " ", l2.e, " ", l2.E(), " ", b.c, " ", b.C(), " ", b.e, " ", b.E(), " ", b.F(), " ", b.f, "\n";
  var t := new TwoByMethod();
  print t.c(), " ", t.C(), "\n";
}

module Names {
  trait String {
    function F(): int { 3 }
  }
  class K extends String {
    constructor() {}
  }
}

module DatatypeNames {
  datatype String = String(x: int) | Other
}

method Main() {
  Overrides();
  Capitals();
  var s: Names.String := new Names.K();
  print s.F(), " ", DatatypeNames.String(4), "\n";
}
