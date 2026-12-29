// Names that other compilers do not accept. See ../github-issue-984.dfy.

class Object { }
datatype System<T> = MakeSystem(x: T) | OtherSystem(b: bv16)
newtype Integer = x: int | 0 <= x < 200
class String { }
datatype Deprecated<T> = MakeDeprecated(x: T) | OtherDeprecated(b: bv16)
newtype FunctionalInterface = x: int | 0 <= x < 200
class Enum { }

datatype Data<T> = Data(x: T, y: bv8, c: char, s: string) | Empty

trait Trait<T> extends object {
  function F(x: T): T
  const c: T
}

class Cell<T> extends Trait<T> {
  constructor (x: T) ensures c == x { c := x; }
  function F(x: T): T { x }
}

method Two<T>(x: T) returns (a: T, b: bool) ensures a == x && b { return x, true; }

method Main() {
  var a := new int[1];
  var b := a;
  assert a == b;
  print a == b, a != b, "\n";
  var o: object, n: object? := a, null;
  print o == a, n == null, n is object, "\n";
  var m := new bool[2, 2]((i, j) => i == j);
  var inner := new char[1]['z'];
  var outer := new array<char>[1](_ => inner);
  print m[0, 1], m[1, 1], outer[0][0], "\n";
  var d := Data(1, 2, 'c', "s");
  print d, d == Empty, d == d, {d}, Data(true, 2, 'c', ""), "\n";
  var chars := new Cell<char>('x');
  var bools := new Cell<bool>(true);
  var strings := new Cell<string>("ab");
  print chars.F('y'), chars.c, bools.F(false), bools.c, strings.F("cd"), strings.c, "\n";
  var x, y := Two(3);
  var z, w := Two('p');
  assert x == 3 && z == 'p' && y && w;
  print x, y, z, w, "\n";
  var f, g := (x: int, y: bool) => (x, y), (c: char) => c;
  print f(1, true), g('w'), "\n";
  print [1, 2], map[1 := true], multiset{'a'}, 1.5, "\n";
  print match d case Empty => 'e' case Data(_, _, c, _) => c, "\n";
  expect a.Length == 1, "the length is 1";
}
