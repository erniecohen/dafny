// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/962): a method of an erased datatype wrapper that uses the
// default of the wrapper's type parameter looked for the type descriptor in the receiver, which is just the wrapped value.

datatype Wrap<T(0)> = Wrap(x: T) {
  function Pair(): (T, int) { (x, 1) }
  method Default() returns (r: T) {
    var t: T := *;
    r := t;
  }
  static method StaticDefault() returns (r: T) {
    r := *;
  }
  method Forward() returns (r: T) {
    r := Default();
  }
  method Array() returns (r: array<T>)
    ensures r.Length == 2
  {
    r := new T[2];
  }
  method Two<R(0)>() returns (r: T, s: R) {
    r, s := *, *;
  }
  method Capture() returns (f: () -> T) {
    var t: T := *;
    f := () => t;
  }
  method Function() returns (f: int -> T) {
    f := *;
  }
  function Zero(): seq<T> { [] }
  function ByMethod(): int { 3 } by method {
    var t: T := *;
    return 3;
  }
}

// The wrapped type isn't the type parameter
datatype Sequence<T(0)> = Sequence(s: seq<T>) {
  method Default() returns (r: T) {
    r := *;
  }
}

datatype Outer<T(0)> = Outer(u: Wrap<T>) {
  method Default() returns (r: T) {
    r := u.Default();
  }
  method DefaultWrap() returns (r: Wrap<T>) {
    r := *;
  }
}

datatype Phantom<A(0), B(0)> = Phantom(x: B) {
  method Default() returns (a: A, b: B) {
    a, b := *, *;
  }
}

datatype GhostField<T(0)> = GhostField(x: T, ghost y: int) {
  method Default() returns (r: T) {
    r := *;
  }
}

datatype GhostConstructor<T(0)> = Compiled(x: T, y: int) | ghost Ghost(a: T, b: T) {
  method Default() returns (r: T) {
    r := *;
  }
  method Forward() returns (r: T) {
    r := Default();
  }
}

// These are not erased. A compiled constant is enough to keep the datatype.
datatype Constants<T(0)> = Constants(x: T) {
  const seven: int := 7
  const all: seq<T> := [x]
  static const four: int := 4
  method Default() returns (r: T) {
    r := *;
  }
}

datatype Record<T(0)> = Record(x: T, y: int) {
  method Default() returns (r: T) {
    r := *;
  }
}

class Class<T(0)> {
  constructor () { }
  method Default() returns (r: T) {
    r := *;
  }
}

method Generic<T(0)>(w: Wrap<T>) returns (r: T) {
  r := w.Default();
}

method Main() {
  var w := Wrap(3);
  var r := w.Default();
  print r, "\n";
  print w.Pair(), "\n";
  r := Wrap<int>.StaticDefault();
  print r, "\n";
  r := w.Forward();
  print r, "\n";
  var a := w.Array();
  print a.Length, " ", a[0], "\n";
  var x, y := w.Two<bool>();
  print x, " ", y, "\n";
  var f := w.Capture();
  print f(), "\n";
  var g := w.Function();
  print g(5), " ", w.Zero(), " ", w.ByMethod(), "\n";

  r := Sequence([1, 2]).Default();
  print r, "\n";
  var b := Outer(Wrap(true)).Default();
  print b, "\n";
  var o := Outer(Wrap(true)).DefaultWrap();
  print o.x, "\n";
  var p: Phantom<bool, int> := Phantom(5);
  var pa, pb := p.Default();
  print pa, " ", pb, "\n";
  r := GhostField(3, 4).Default();
  print r, "\n";
  r := Compiled(3, 4).Default();
  print r, "\n";
  r := Compiled(3, 4).Forward();
  print r, "\n";

  var k := Constants(3);
  r := k.Default();
  print r, " ", k.seven, " ", k.all, " ", Constants<int>.four, "\n";
  r := Record(3, 4).Default();
  print r, "\n";
  var c := new Class<int>();
  r := c.Default();
  print r, "\n";
  r := Generic(Wrap(9));
  print r, "\n";
}
