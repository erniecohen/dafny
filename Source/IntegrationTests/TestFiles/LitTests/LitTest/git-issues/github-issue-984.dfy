// RUN: %testDafnyForEachCompiler --compilers cs,java,js,go,py "%s"
// RUN: %run --target java "%S/Inputs/github-issue-984-java.dfy" > "%t"
// RUN: %diff "%S/Inputs/github-issue-984-java.dfy.expect" "%t"

// Regression (https://github.com/erniecohen/dafny/issues/984): the Java code referred to classes of java.lang by their simple names,
// so that it did not compile, or used the wrong class, if the program declared a type with the same name.

class Object { }
datatype StringBuilder<T> = MakeStringBuilder(x: T) | OtherStringBuilder(b: bv16)
newtype Character = x: int | 0 <= x < 200
class Boolean { }
datatype Byte<T> = MakeByte(x: T) | OtherByte(b: bv16)
newtype Short = x: int | 0 <= x < 200
class Integer { }
datatype Long<T> = MakeLong(x: T) | OtherLong(b: bv16)
newtype Exception = x: int | 0 <= x < 200
class Override { }
datatype Class<T> = MakeClass(x: T) | OtherClass(b: bv16)
newtype Math = x: int | 0 <= x < 200
class Error { }
datatype Iterable<T> = MakeIterable(x: T) | OtherIterable(b: bv16)
newtype Comparable = x: int | 0 <= x < 200
class Number { }
datatype Void<T> = MakeVoid(x: T) | OtherVoid(b: bv16)
newtype Throwable = x: int | 0 <= x < 200
class Runnable { }
datatype Thread<T> = MakeThread(x: T) | OtherThread(b: bv16)
newtype Record = x: int | 0 <= x < 200
class AssertionError { }
datatype RuntimeException<T> = MakeRuntimeException(x: T) | OtherRuntimeException(b: bv16)
newtype SuppressWarnings = x: int | 0 <= x < 200
datatype java = MakeJava(java: string, n: int)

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
  var java := MakeJava("j", 1);
  print java, java.java, "\n";
  expect a.Length == 1, "the length is 1";
}
