// RUN: %testDafnyForEachCompiler --compilers cs,java,js,go,py "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=datatype

// Regression (https://github.com/erniecohen/dafny/issues/945): in Java, "==" compared references if both operands were results of
// generic functions, so that equal bitvectors could be unequal. Also, a character that was matched in a value of a generic
// datatype, was the result of a match expression or a let-such-that expression, or was assigned to a field of a generic class,
// gave code that did not compile.

newtype u16 = x: int | 0 <= x < 0x1_0000
newtype Letter = c: char | c < 'z'
newtype Bits = b: bv16 | true

datatype Option<T> = None | Some(value: T)
datatype Color = Red | Blue
datatype Pair<A, B> = Pair(a: A, b: B)

class Cell<T> {
  var x: T
  const y: T
  constructor (x: T) ensures this.x == x && y == x { this.x := x; y := x; }
}

function Id<T>(x: T): T { x }

method Equalities() {
  var a: bv8, b: bv16, c: bv32, d: bv64, e: u16, f: Bits := 200, 50000, 3000000000, 0xFFFF_FFFF_FFFF_FFFF, 50000, 50000;
  assert Id(a) == Id(a) && Id(b) == Id(b) && Id(c) == Id(c) && Id(d) == Id(d) && Id(e) == Id(e) && Id(f) == Id(f);
  print Id(a) == Id(a), Id(b) == Id(b), Id(c) == Id(c), Id(d) == Id(d), Id(e) == Id(e), Id(f) == Id(f), "\n";
  print Id(a) != Id(a), Id(b) != Id(b), Id(c) != Id(c), Id(d) != Id(d), Id(e) != Id(e), Id(f) != Id(f), "\n";
  print Id(b) == Id(b + 1), Id(b) != Id(b + 1), Some(b).value == Some(b).value, [b][0] == [b][0], (b, 1).0 == (b, 2).0, "\n";
  var x := new Cell<bv16>(b);
  var y := new Cell<bv16>(b);
  assert x.x == y.x && x.y == y.y;
  print x.x == y.x, x.y == y.y, x.x != y.y, "\n";
  var o: object? := x;
  print Id(o) == Id(o), Id(o) == Id<object?>(null), Id(true) == Id(true), Id('\U{1F600}') == Id('\U{1F600}'), "\n";
}

method Matches() {
  var o, t, n, l := Some('b'), Pair('x', (1, 'y')), Some(Some('c')), Some('m' as Letter);
  match o { case Some(x) => assert x == 'b'; print x, x == 'b', "\n"; case None => print "none\n"; }
  match o { case Some('b') => print "b\n"; case _ => assert false; print "other\n"; }
  match t { case Pair(p, (_, q)) => print p, q, p == 'x', q == 'y', "\n"; }
  match n { case Some(Some(x)) => print x, "\n"; case _ => print "none\n"; }
  match l { case Some(x) => print x, x == 'm', x as int, "\n"; case None => print "none\n"; }
  var Pair(p, r) := t;
  print p, r, p < 'z', "\n";
}

method Expressions() {
  var o, t, e, s := Some('b'), Pair('x', (1, 'y')), Red, "ab";
  assert (match e case Red => 'a' case Blue => 'b') == 'a';
  print match e case Red => 'a' case Blue => 'b', (match e case Red => 'a' case Blue => 'b') == 'a',
    (match e case Red => 'a' case Blue => 'b') as int, "\n";
  print match o case Some(x) => x case None => 'n', [match o case Some(x) => x case None => 'n'], "\n";
  var nested: char := match e { case Red => (match o case Some(x) => x case None => 'n') case Blue => 'b' };
  print nested, var Pair(p, _) := t; p, "\n";
  var chosen := var c: char :| c in s && c == 'b'; c;
  assert chosen == 'b';
  print chosen, (var c: char :| c in s && c == 'b'; c) == 'b', "\n";
  var f := (e: Color) => match e case Red => 'a' case Blue => 'b';
  print f(Red), f(Blue) == 'b', "\n";
}

method Assignments() {
  var cell := new Cell('q');
  var x, y := 'a', 'b';
  cell.x := 'z';
  assert cell.x == 'z';
  print cell.x, cell.x == 'z';
  cell.x, x := y, cell.x;
  assert cell.x == 'b' && x == 'z';
  print cell.x, x, "\n";
}

method Main() {
  Assignments();
  Equalities();
  Matches();
  Expressions();
}
