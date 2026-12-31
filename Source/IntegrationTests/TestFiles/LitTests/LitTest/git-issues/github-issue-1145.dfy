// RUN: %testDafnyForEachCompiler --compilers cs,java,go,js,py "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=datatype --extended-newtype-bases=true

// https://github.com/erniecohen/dafny/issues/1145: the classes for datatypes and newtypes have generated members, like "create". A
// member in the program could have the same name. The character "'" is "_k" in the target, so "create'" has the name of the method that
// creates a value with the constructor "k".

module Create {
  datatype Record = Record(x: int) {
    static function create(x: int): Record { Record(x + 1) }
  }
  datatype Single = k(x: int) {
    static function create'(x: int): Single { Single.k(x + 2) }
  }
  datatype Several = k(x: int) | B {
    static function create'(x: int): Several { Several.k(x + 3) }
  }
  datatype Generic<T> = Generic(x: T, y: seq<T>) {
    static function create(x: T, y: seq<int>): (T, int) { (x, |y|) }
  }
  datatype Instance = Instance(x: int) {
    function create(x: int): int { this.x * x }
  }
  datatype Native = Native(x: Byte, y: bool) {
    static function create(x: Word, y: bool): Word { x }
  }
  datatype Wide = Wide(x: Word, y: bool) {
    static function create(x: Byte, y: bool): Byte { x }
  }
  newtype Byte = x: int | 0 <= x < 256
  newtype Word = x: int | 0 <= x < 65536
  trait Parent {
    function create(x: int): int { x + 4 }
  }
  datatype Child extends Parent = Child(x: int)

  // These methods have other parameters than the generated ones
  datatype Overloaded = Overloaded(x: int) {
    static function create(x: string, y: bool): int { if y then |x| else 0 }
  }
  datatype OtherType = OtherType(x: int) {
    static function create(x: bool): bool { !x }
  }

  codatatype Lazy = k(head: int, tail: Lazy) | B {
    static function create'(head: int, tail: Lazy): int { head + 5 }
    static function lazy'(head: int): Lazy { Lazy.k(head, lazy'(head + 1)) }
    function Get(): int { if B? then 0 else head }
  }
  codatatype Cell<+T> = Cell(Get: T, next: Cell<T>) {
    static function From(x: T): Cell<T> { Cell(x, From(x)) }
  }
  codatatype Cells = More(Get: int, next: Cells) | Done {
    static function Down(x: nat): Cells { if x == 0 then Done else More(x, Down(x - 1)) }
  }

  method Test() {
    print Record.create(3), " ", Record(3), "\n";
    print Single.create'(3), " ", Single.k(3), "\n";
    print Several.create'(3), " ", Several.k(3), " ", Several.B, "\n";
    print Generic.create(true, [1, 2]), " ", Generic(true, [false]), " ", Generic(1, [2]), "\n";
    print Instance(3).create(4), "\n";
    print Native.create(300, true), " ", Native(200, true), " ", Wide.create(100, true), " ", Wide(200, true), "\n";
    print Child(3).create(4), " ", Child(3), "\n";
    print Overloaded.create("abc", true), " ", Overloaded(3), "\n";
    print OtherType.create(true), " ", OtherType(3), "\n";
    print Lazy.create'(3, Lazy.B), " ", Lazy.lazy'(3).tail.Get(), " ", Lazy.lazy'(3).tail.k?, " ", Lazy.B.Get(), "\n";
    assert Cells.Down(1) == More(1, Cells.Down(0));
    print Cell.From(3).next.Get, " ", Cells.Down(2).next.Get, Cells.Down(2).next.More?, Cells.Down(1).next.Done?, "\n";
  }
}

module Queries {
  function Same<T>(x: T): T { x }

  datatype Check = k(x: int) | B {
    function is'(): int { 1 }
    function Is'(): int { 2 }
  }
  datatype StaticCheck = k(x: int) | B {
    static function is'(): int { 3 }
    static function Is'(): int { 4 }
  }
  datatype ConstantCheck = k(x: int) | B {
    const is': int := 5
    const Is': int := 6
  }
  datatype Destructor = A(k: int, j: int) | B(k: int) {
    function dtor'(): int { 7 }
    function Dtor'(): int { 8 }
  }
  datatype Fields = k(is': int, k: int, dtor': int) | B
  datatype Color = Red | Green | Blue {
    static function AllSingletonConstructors(): int { 9 }
  }
  datatype Shade = Light | Dark {
    const AllSingletonConstructors: int := 10
  }

  method Test() {
    var a, b := Check.k(0), Check.B;
    print a.is'(), a.Is'(), a.k?, a.B?, b.k?, b.B?, "\n";
    match a { case k(x) => print "k ", x, "\n"; case B => print "B\n"; }
    var c := StaticCheck.B;
    print StaticCheck.is'(), StaticCheck.Is'(), c.k?, c.B?, "\n";
    var d := ConstantCheck.k(0);
    print d.is', d.Is', d.k?, d.B?, "\n";
    var e, f := Destructor.A(1, 2), Destructor.B(3);
    print e.dtor'(), e.Dtor'(), e.k, e.j, f.k, "\n";
    var g, h := Fields.k(1, 2, 3), Fields.B;
    print g.is', g.k, g.dtor', g.k?, h.k?, "\n";
    print Color.AllSingletonConstructors(), " ", |set x: Color | Same(x) != Red|, "\n";
    print Light.AllSingletonConstructors, " ", |set x: Shade | Same(x) != Light|, "\n";
  }
}

module Newtypes {
  function Same<T>(x: T): T { x }

  newtype Small = x: int | 5 <= x < 100 witness 7 {
    static function IntegerRange(lo: int, hi: int): int { hi - lo }
    static function Witness(): int { 11 }
    static function Rtd(): int { 12 }
  }
  newtype Constants = x: int | 5 <= x < 100 witness 7 {
    static const IntegerRange: int := 13
    static const Witness: int := 14
    static const Rtd: int := 15
  }
  newtype Set<T(==)> = s: set<T> | |s| < 10 witness {} {
    static function Witness(): int { 16 }
    static function Rtd(): int { 17 }
  }

  method Default<T(0)>() returns (t: T) { t := *; }

  method Test() {
    print Small.IntegerRange(1, 3), Small.Witness(), Small.Rtd(), "\n";
    var s := Default<Small>();
    print s, " ", |set x: Small | 5 <= x < 9 && Same(x) != 6|, "\n";
    print Constants.IntegerRange, Constants.Witness, Constants.Rtd, "\n";
    var c := Default<Constants>();
    print c, " ", |set x: Constants | 5 <= x < 9 && Same(x) != 6|, "\n";
    print Set<int>.Witness(), Set<int>.Rtd(), "\n";
    var e := Default<Set<int>>();
    print e, "\n";
  }
}

module Clone {
  trait Animal { }
  datatype Dog extends Animal = Dog
  datatype Box<+T> = Box(value: T) {
    function DowncastClone<U>(f: T -> U): Box<U> { Box(f(value)) }
  }
  datatype Pair<+T> = Pair(first: T, second: T) | None {
    const DowncastClone: int := 18
  }

  method Test() {
    var b := Box(3);
    print b.DowncastClone(x => x + 1), "\n";
    var dogs: Box<Dog> := Box(Dog);
    var animals: Box<Animal> := dogs;
    print animals, "\n";
    var pair: Pair<Animal> := Pair(Dog, Dog) as Pair<Dog>;
    print pair, " ", pair.DowncastClone, "\n";
  }
}

method Main() {
  Create.Test();
  Queries.Test();
  Newtypes.Test();
  Clone.Test();
}
