// RUN: %testDafnyForEachCompiler --compilers cs,java,js,py "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=datatype

// https://github.com/erniecohen/dafny/issues/1146: in Java and C#, a field or parameter with the name of a type hides the type.

newtype Long = x: int | -9_000_000_000 <= x < 9_000_000_000
newtype Tiny = x: int | 3 <= x < 100 witness 7 {
  function Twice(): int { 2 * (this as int) }
}
newtype Large = x: int | 3 <= x witness 8
type Even = x: int | x % 2 == 0 witness 4
datatype List = Nil | Cons(head: int, tail: List)
datatype Wrapper = Wrapper(value: int, ghost note: int) {
  function Double(): int { 2 * value }
}
class Cell {
  var value: int
  constructor (value: int) { this.value := value; }
}

function Same<T>(x: T): T { x }
method Default<T(0)>() returns (t: T) { t := *; }

class Fields {
  var Long: Long
  var Tiny: int
  var Large: bool
  var Even: string
  var List: int
  var Cell: List
  var Wrapper: Wrapper

  constructor (wrapper: Wrapper) {
    Long, Tiny, Large, Even, List, Cell, Wrapper := 5, 6, true, "e", 7, Nil, wrapper;
  }

  method Test()
    modifies this
  {
    var a := new Long[2];
    a[0] := this.Long;
    print a[0], a[1], "\n";
    var tiny := Default<Tiny>();
    var large := Default<Large>();
    var even := Default<Even>();
    var list := Default<List>();
    print tiny, large, even, list, "\n";
    var t: Tiny := *;
    var e: Even := *;
    var l: List := *;
    print t, e, l, "\n";
    print t.Twice(), " ", this.Wrapper.Double(), "\n";
    print |set x: Tiny | 3 <= x < 9 && Same(x) != 4|, "\n";
    Cell := Cons(1, Nil);
    var c := new Cell(9);
    print c.value, Cell, Even, Large, Wrapper.value, "\n";
  }
}

// Only a parameter has the name of these types
datatype Number = Of(n: int, positive: bool)
function Make(Number: int): Number { Of(Number, Number > 0) }
newtype Count = x: int | 0 <= x < 100 {
  function Next(): int { (this as int) + 1 }
}
function After(Count: Count): int { Count.Next() }

function Prepend(List: int): List { Cons(List, Nil) }

method Parameters(Long: int, List: int, Cell: int) returns (Tiny: int) {
  var a := new Long[1];
  a[0] := 1;
  var list := Cons(List, Nil);
  var t := Seven();
  Tiny := t.Twice() + Cell;
  print a[0], list, "\n";
}

function Seven(): Tiny { 7 }

module Named {
  newtype Long = x: int | -9_000_000_000 <= x < 9_000_000_000
  datatype List = Nil | Cons(head: int, tail: List)
  class C {
    var Long: int
    var List: List
    constructor () { Long, List := 1, Nil; }
    method Test() modifies this {
      var a := new Long[2];
      a[1] := 3;
      List := Cons(Long, Nil);
      print a[1], List, "\n";
    }
  }
}

method Main() {
  var f := new Fields(Wrapper(8, 0));
  f.Test();
  print Prepend(3), " ", Make(4), " ", After(5), "\n";
  var t := Parameters(1, 2, 3);
  print t, "\n";
  var c := new Named.C();
  c.Test();
}
