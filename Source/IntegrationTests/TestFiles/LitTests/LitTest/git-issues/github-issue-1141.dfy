// RUN: %testDafnyForEachCompiler --compilers cs,java,go,js,py "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=datatype

// https://github.com/erniecohen/dafny/issues/1141: in JavaScript and Python, a member with the name of the generated member that
// returns the default value of a type was used in its place.

datatype Both = A(x: int) | B {
  static function default(): int { 1 }
  static function Default(): int { 2 }
}
datatype Generic<T> = A(x: T) | B(y: T) {
  static function default(x: T): int { 3 }
  static function Default(x: T): int { 4 }
}
datatype Constants = A(x: int) | B {
  static const default: int := 5
  static const Default: int := 6
}
datatype Instance = A(x: int) | B {
  function default(): int { 7 }
  function Default(): int { 8 }
}
datatype Descriptor<T> = A(x: T) | B {
  static function Rtd(): int { 9 }
}
datatype Field = A(default: int, Default: int) | B
datatype Simple = A(x: int) | B {
  static function theDefault(): int { 10 }
}
newtype Number = x: int | 3 <= x < 1000 witness 5 {
  static function default(): int { 11 }
  static function Default(): int { 12 }
}
newtype Unbounded = int {
  static const default: int := 13
  static const Default: int := 14
}
newtype Set<T(==)> = s: set<T> | |s| < 10 {
  static function default(): int { 15 }
  static function Default(): int { 16 }
}
codatatype Stream = Cons(head: int, tail: Stream) | Nil {
  static function default(): int { 17 }
  static function Default(): int { 18 }
}

// These have no member that clashes
datatype Plain = A(x: int) | B
newtype PlainNumber = x: int | 3 <= x < 1000 witness 6

method X<T(0)>() returns (t: T) { t := *; }

method Main() {
  var both := X<Both>();
  print Both.default(), Both.Default(), both, "\n";
  var generic := X<Generic<int>>();
  print Generic.default(true), Generic.Default(true), generic, "\n";
  var constants := X<Constants>();
  print Constants.default, Constants.Default, constants, "\n";
  var inst := X<Instance>();
  print inst.default(), inst.Default(), inst, "\n";
  var descriptor := X<Descriptor<bool>>();
  print Descriptor<bool>.Rtd(), descriptor, "\n";
  var field := X<Field>();
  print field, "\n";
  var simple := X<Simple>();
  print Simple.theDefault(), simple, "\n";
  var number := X<Number>();
  var numbers := new Number[2];
  print Number.default(), Number.Default(), number, "\n";
  var unbounded := X<Unbounded>();
  var pair := new Unbounded[2];
  print Unbounded.default, Unbounded.Default, unbounded, pair[1], "\n";
  var s := X<Set<int>>();
  print Set<int>.default(), Set<int>.Default(), s, "\n";
  var stream := X<Stream>();
  print Stream.default(), Stream.Default(), stream.Cons?, "\n";
  var plain := X<Plain>();
  var plainNumber := X<PlainNumber>();
  print plain, plainNumber, "\n";
}
