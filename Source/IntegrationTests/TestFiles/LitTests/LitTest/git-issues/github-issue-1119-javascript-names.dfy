// RUN: %testDafnyForEachCompiler --compilers js,py "%s" -- --type-system-refresh=true --general-traits=datatype

// "protected" is reserved in JavaScript classes, and static members cannot have the name "prototype"

datatype D = D(protected: int, package: int) {
  static function prototype(): int { 1 }
}

class protected {
  var protected: int
  constructor (protected: int) { this.protected := protected; }
  method prototype() returns (protected: int) { protected := this.protected; }
}

class Statics {
  static function prototype(x: int): int { x }
  static method name() { print "name"; }
}

class Constant {
  static const prototype := 2
}

trait T {
  function prototype(): int { 3 }
}

class Heir extends T {
  constructor () {}
}

// The members of these types are static in JavaScript
datatype Single = Single(int) {
  function prototype(x: int): int { x + 1 }
}
newtype N = int {
  const prototype := 5
}

iterator Iterate(protected: int) yields (next: int) {
  yield protected + 1;
}

method Generic<protected>(x: protected) returns (y: protected) {
  y := x;
}

function Parameter(protected: int): int { protected }

method TestMembers() {
  var c := new protected(3);
  var p := c.prototype();
  print p, " ", D(4, 5), " ", D(4, 5).protected, " ", D.prototype(), "\n";
  Statics.name();
  var f := Statics.prototype;
  var g := Single(6).prototype;
  var h := new Heir();
  print " ", f(5), " ", g(6), " ", Single(6).prototype(7), " ", Constant.prototype, " ", h.prototype(), " ", (1 as N).prototype, "\n";
  var i := new Iterate(8);
  var more := i.MoveNext();
  var y := Generic(9);
  print i.next, " ", i.protected, " ", y, " ", Parameter(10), "\n";
}

// The variable of a module hides a global name that the generated code or the runtime uses

module BigNumber {
  function F(): int { 1 }
  newtype byte = x: int | 0 <= x < 256
  datatype D = D(x: int)
}

module Array {
  function F(): int { 2 }
  codatatype Stream = Next(head: int, tail: Stream)
  function From(n: int): Stream { Next(n, From(n + 1)) }
}

module Math { function F(): int { 3 } }
module Object { function F(): int { 4 } }
module NaN { function F(): int { 5 } }
module isNaN { function F(): int { 6 } }
module process { function F(): int { 7 } }
module protected' { function F(): int { 8 } }

module Uses {
  import protected = protected'
  function F(): int { protected.F() + 1 }
}

method TestModules() {
  var bytes := set b: BigNumber.byte {:trigger b as int} | 3 <= b < 5;
  print BigNumber.F(), " ", BigNumber.D(3), " ", |bytes|, " ", Array.F(), " ", Array.From(3).tail.head, " ";
  print Math.F(), Object.F(), NaN.F(), isNaN.F(), process.F(), protected'.F(), Uses.F(), "\n";
}

method Main() {
  TestMembers();
  TestModules();
}
