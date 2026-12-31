// RUN: %testDafnyForEachCompiler --compilers go "%s" -- --type-system-refresh=true --general-traits=datatype

// https://github.com/erniecohen/dafny/issues/1150: in Go, a parameter with the name of a type hides the type.

datatype List = Nil | Cons(head: int, tail: List)
datatype lower = lower(value: int)
codatatype Stream = Next(value: int, rest: Stream)
trait Shape extends object { function Area(): int }
class Square extends Shape {
  const side: int
  constructor (Square: int) ensures side == Square { side := Square; }
  function Area(): int { side * side }
  static method Two(Square: int) returns (r: Square) { r := new Square(2 * Square); }
}

// In-parameters, out-parameters and parameters of functions
method Prepend(List: int) returns (r: List) {
  var l: List := Cons(List, Nil);
  r := l;
}
method Out() returns (List: int) {
  var l: List := Cons(4, Nil);
  List := l.head;
}
method OutOfType() returns (List: List) {
  List := Cons(5, Nil);
  var l: List := List;
  List := Cons(6, l);
}
function Head(List: List): int { match List case Nil => 0 case Cons(h, _) => h }
function Sum(List: nat, sum: List): List { if List == 0 then sum else Sum(List - 1, Cons(List, sum)) }
function ByMethod(List: int): int { List + 1 } by method {
  var l: List := Cons(List, Nil);
  return l.head + 1;
}

// Other kinds of types
method Capitalized(Lower: int) returns (r: int) {
  var l: lower := lower(Lower);
  r := l.value;
}
function From(n: int): Stream { Next(n, From(n + 1)) }
method Codatatype(Stream: int) returns (r: int) {
  var s: Stream := From(Stream);
  r := s.rest.value;
}
method Reference(Square: int, Shape: int) returns (r: int) {
  var square: Square := new Square(Square);
  var shape: Shape := square;
  var none: Shape? := null;
  r := shape.Area() + Shape;
  print none == null, " ", shape is Square, "\n";
}

// "Tree'node" is "Tree_knode" in Go, and that is also the name of the struct for the constructor "knode"
datatype Tree = knode(Tree'node: int) | knode2(Tree'node2: int, other: int)
method Constructor(Tree'node: int, tree: Tree) returns (r: int) {
  match tree
  case knode(n) => r := n + Tree'node;
  case knode2(n, _) => r := n - Tree'node;
}

// "m'kx" is "m_kkx" in Go, and that is also the name of the import for the module "kkx"
module kkx {
  datatype T = T(value: int)
  function F(n: int): T { T.T(n + 1) }
}
method Import(m'kx: int) returns (r: int) {
  r := kkx.F(m'kx).value;
}

// The predeclared "nil"
method Null(nil: int) returns (r: Square?) {
  r := null;
  print nil, "\n";
}

class Box {
  var list: List
  constructor (List: int) {
    list := Cons(List, Nil);
    new;
    var l: List := list;
    list := Cons(0, l);
  }
}
trait Generic<X> {
  method Same(List: X) returns (r: X) {
    var l: List := Nil;
    print l, "\n";
    r := List;
  }
  method Both(List: X, x: X) returns (r: X)
}
class Lists extends Generic<List> {
  constructor () { }
  method Both(List: List, x: List) returns (r: List) {
    var l: List := List;
    r := if l == Nil then x else l;
  }
}
iterator Iterate(Iterate: int, List: int) yields (Box: int) {
  var l: List := Cons(List, Nil);
  var b := new Box(Iterate);
  print b.list, "\n";
  yield l.head + Iterate;
}

// These variables have other names in Go
method Variables(p: (int, int)) {
  var List := 3;
  var l: List := Cons(List, Nil);
  var f := (List: int) => Cons(List, Nil);
  var s := set List | 0 <= List < 1 :: Cons(List, Nil);
  var (Square, Shape) := p;
  var q := new Square(Square);
  match l {
    case Cons(Stream, Lower) =>
      var t: Stream := From(Stream);
      var u: lower := lower(t.value);
      print l, f(2), s, q.side, Shape, u, Lower, "\n";
    case Nil =>
  }
}

method Main() {
  var l := Prepend(3);
  var o := Out();
  var t := OutOfType();
  print l, o, t, Head(t), Sum(2, Nil), "\n";
  var b := ByMethod(6);
  var c := Capitalized(8);
  var s := Codatatype(9);
  print b, " ", c, " ", s, "\n";
  var r := Reference(3, 4);
  var two := Square.Two(5);
  print r, " ", two.side, "\n";
  var x := Constructor(1, knode(2));
  var y := Constructor(1, knode2(3, 4));
  var i := Import(5);
  print x, " ", y, " ", i, "\n";
  var n := Null(7);
  var box := new Box(1);
  var lists := new Lists();
  var same := lists.Same(l);
  var both := lists.Both(Nil, l);
  print n == null, box.list, same, both, "\n";
  var iter := new Iterate(10, 20);
  var more := iter.MoveNext();
  if more { print iter.Box, "\n"; }
  Variables((1, 2));
}
