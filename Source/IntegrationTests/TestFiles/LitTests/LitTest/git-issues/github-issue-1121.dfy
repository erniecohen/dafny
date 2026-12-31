// RUN: %testDafnyForEachCompiler --compilers cs,java,go "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=datatype

// https://github.com/erniecohen/dafny/issues/1121: Java programs with these names did not compile.

// Keywords, and names that only types cannot have
function Sum(boolean: int, protected: int, record: int, sealed: int, permits: int, dafny: int): int {
  boolean + 2 * protected + 3 * record + 4 * sealed + 5 * permits + 6 * dafny
}
function Append(dafny: seq<int>): seq<int> { dafny + [7] }
datatype Fields = Fields(boolean: int, protected: int, record: int, sealed: int, permits: int, dafny: int)
class Variables {
  var boolean: int
  var protected: int
  var record: int
  var dafny: int
  constructor () { boolean := 1; protected := 2; record := 3; dafny := 4; }
  function sealed(): int { 5 }
  static function permits(): int { 6 }
}
module boolean {
  datatype boolean = A(x: int) | B
  datatype protected = A(x: int) | B
  datatype record = A(x: int) | B
  codatatype sealed = A(x: int, tail: sealed)
  function Up(n: int): sealed { sealed.A(n, Up(n + 1)) }
  class permits { constructor () { } function F(): int { 7 } }
  trait T { function dafny(): int }
  datatype dafny extends T = A(x: int) | B { function dafny(): int { 8 } }
}
module protected {
  trait record { static function F(): int { 9 } }
  trait protected extends object { function Me(): int { 5 } }
  class Protected extends protected { constructor () { } }
  newtype sealed = x: int | 0 <= x < 10 witness 3
  class Generic<record(0), sealed(0), permits, dafny(0)> {
    var r: record
    var d: dafny
    constructor (r: record) { this.r := r; }
    function F(d: dafny, p: permits): (record, dafny, permits) reads this { (r, d, p) }
  }
}

// Members named like the methods of java.lang.Object
trait Parent extends object {
  function notify(): int
  method wait() returns (r: int)
  const getClass: int
  var notifyAll: int
}
class Child extends Parent {
  constructor () { getClass := 1; notifyAll := 2; }
  function notify(): int { 3 }
  method wait() returns (r: int) { return 4; }
  method finalize() { print "not called by the garbage collector\n"; }
  method clone() { }
  function hashCode(): int { 5 }
  function toString(): int { 6 }
}
class Static {
  static function notify(): int { 1 }
  static method wait() returns (r: int) { return 2; }
  static const getClass := 3
  static function finalize(): int { 4 }
  static function clone(): int { 5 }
}
newtype long = x: int | -0x8000_0000_0000_0000 <= x < 0x8000_0000_0000_0000
newtype int32 = x: int | -0x8000_0000 <= x < 0x8000_0000
datatype Parameters = Parameters(x: int) {
  function wait(x: long, y: int32): bool { true }
  function notify(x: int): int { x }
  function clone(): bool { false }
}
newtype Receiver = int { function notify(): int { 7 } }

// Destructors
datatype Destructors = Destructors(module_: int, my_module: int) | Other(a_module: int)
datatype Constructors = module_ | x_module(x: int)

method Main() {
  print Sum(1, 2, 3, 4, 5, 6), " ", Fields(1, 2, 3, 4, 5, 6), " ", Fields(1, 2, 3, 4, 5, 6).protected, "\n";
  var v := new Variables();
  print v.boolean, v.protected, v.record, v.dafny, v.sealed(), Variables.permits(), "\n";

  var p := new boolean.permits();
  var t: boolean.T := boolean.dafny.B;
  print boolean.boolean.A(1), boolean.protected.B, boolean.record.A(2).x, boolean.Up(3).tail.x, p.F(), boolean.dafny.A(4), t.dafny(), "\n";
  var s := new protected.sealed[1];
  var me := new protected.Protected();
  var g := new protected.Generic<int, bool, int, int>(1);
  print protected.record.F(), s[0], forall x: protected.sealed {:trigger} :: x < 9, g.F(2, 3), g.d, me.Me(), "\n";

  var child := new Child();
  var parent: Parent := child;
  var r := parent.wait();
  var r' := child.wait();
  parent.notifyAll := parent.notifyAll + 1;
  child.clone();
  print parent.notify(), child.notify(), r, r', parent.getClass, child.getClass, child.notifyAll, child.hashCode(), child.toString(), "\n";
  r := Static.wait();
  print Static.notify(), r, Static.getClass, Static.finalize(), Static.clone(), "\n";
  var q := Parameters(1);
  print q.wait(1, 2), q.notify(3), q.clone(), (4 as Receiver).notify(), "\n";

  var d := Destructors(1, 2);
  print d.module_, d.my_module, Other(3).a_module, module_.module_?, x_module(4).module_?, x_module(4) == module_, "\n";
  print Append([6]), "\n";
}
