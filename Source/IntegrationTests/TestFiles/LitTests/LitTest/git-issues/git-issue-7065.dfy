// RUN: %testDafnyForEachCompiler "%s"

// A member function that is used as a value and applied at once

class C {
  const c: int
  constructor (x: int) ensures c == x { c := x; }
  static function F(x: int): int { x + 1 }
  static function G<T>(x: T): int { 3 }
  static function Ch<T>(x: T, c: char): char { c }
  function I(x: int): int { c + x }
}

datatype D<T> = D(t: T) {
  function U<V>(v: V, t: T): (V, T) { (v, t) }
}

function Id<T>(x: T): T { x }
function NoArg<T(0)>(): int { 4 }

method Main() {
  var o := new C(7);
  var b := o.c == 7;
  var d := D(3);
  print (C.G<int>)(0), " ", (C.F)(1), " ", (o.I)(2), " ", (C.Ch<int>)(3, 'x'), "\n";
  print (d.U<bool>)(true, 4), " ", (Id<char>)('q'), " ", (NoArg<int>)(), "\n";
  print (if b then C.F else o.I)(4), " ", (if b then if d.t == 4 then Id<int> else o.I else C.F)(4), "\n";
  print (if b then Id<int> else (x: int) => x)(3), " ", (var f := Id<int>; f)(9), "\n";
}
