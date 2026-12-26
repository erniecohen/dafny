// NONUNIFORM: Rust-specific regression, compared with C#.
// RUN: %baredafny run --target=cs --enforce-determinism "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %baredafny run --target=rs --enforce-determinism "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// A variable of an inner scope left the outer variable of the same name with the wrong value, or did not compile.

datatype Opt = None | Some(v: int)
class Cell { var v: int constructor(v: int) ensures this.v == v { this.v := v; } }

method Plain() {
  var x := 5;
  { var x := 6; print x, " "; { var x := 7; print x, " "; } print x, " "; }
  assert x == 5;
  print x, "\n";
}
method DiffType() {
  var k := 3;
  { var k := "inner"; print k, " "; }
  assert k == 3;
  print k + 1, "\n";
}
method Out() returns (r: int) ensures r == 5 {
  r := 5;
  { var r := 6; print r, " "; }
}
method OutLate() returns (r: int) ensures r == 5 {
  { var r := "s"; print r, " "; }
  r := 5;
}
method Param(p: int) ensures true {
  { var p := p + 1; print p, " "; }
  print p, "\n";
}
method Labelled(b: bool) {
  var x := 5;
  label L: { var x := 6; print x, " "; if b { break L; } print "nobreak "; }
  assert x == 5;
  print x, " ";
  label M: { var x := "s"; print x, " "; }
  print x + 1, "\n";
}
method Match(o: Opt) {
  var x := 5;
  match o {
    case None => { var x := 6; print x, " "; } print x, " ";
    case Some(x) => { var x := x + 10; print x, " "; } print x, " ";
  }
  assert x == 5;
  print x, "\n";
}
method MatchCaseVar(o: Opt, v: int) {
  match o {
    case None => print "none ";
    case Some(v) => print v, " "; var v := "q"; print v, " ";
  }
  print v, "\n";
}
method Ifs(b: bool) {
  var x := 5;
  if b { var x := 6; print x, " "; } else { var x := "e"; print x, " "; }
  if b { var x := 10; print x, " "; } else if x == 5 { var x := "elif"; print x, " "; }
  assert x == 5;
  print x, "\n";
}
method Loops() {
  var x := 5; var i := 100;
  for i := 0 to 2 { var x := i; print x, " "; }
  for i := 2 downto 0 { var x := "d"; print x, i, " "; }
  assert i == 100 && x == 5;
  var n := 0;
  while n < 2 { var x := n + 20; print x, " "; var n' := "z"; { var n := "w"; print n, " "; } n := n + 1; }
  while n < 4 { var x := n; print x, " "; n := n + 1; }
  assert x == 5;
  print x, " ", i, "\n";
}
method LoopOut() returns (i: int) ensures i == 42 {
  i := 42;
  for i := 0 to 2 { print i, " "; }
}
method Forall(a: array<int>) requires a.Length == 3 modifies a {
  var i := 77; var x := 5;
  forall i | 0 <= i < 3 { a[i] := i * 2; }
  assert i == 77;
  print a[0], a[1], a[2], " ", i, "\n";
}
method SuchThat() {
  var x := 5;
  { var x := var q :| q == 6; q; print x, " "; }
  { var x: int; x := 7; print x, " "; }
  { var x, y := "a", "b"; print x, y, " "; }
  var z := var z :| z == 8; z;
  { var z, x := (var z :| z == 1; z), true; print z, x, " "; }
  assert x == 5 && z == 8;
  print x, z, "\n";
}
method Lets() {
  var x := 5;
  var y := var x := 6; x + 1;
  var z := (var x := "s"; |x|) + x;
  var w := match Some(3) case Some(x) => x + 1 case None => x;
  var f := (x: int) => x + 1;
  var s := set x: int | 0 <= x < 3 :: x * 2;
  assert x == 5 && y == 7 && z == 6 && w == 4;
  print x, y, z, w, f(1), s == {0, 2, 4}, x, "\n";
}
function LetF(x: int): int { var y := (var x := x + 1; x * 2); y + x }
function MatchF(x: int, o: Opt): int { (match o case Some(x) => x + 1 case None => 0) + x }
method Keywords() {
  var type_ := 1; var fn := 5; var mut := 2; var u8 := 3; var hash := 4; var self := 9; var impl := "i";
  { var fn := 6; var mut := "m"; var u8 := "u"; var hash := "h"; var self := "s"; var impl := 0; print fn, mut, u8, hash, self, impl, " "; }
  assert fn == 5 && mut == 2 && u8 == 3 && hash == 4 && self == 9;
  print fn, mut, u8, hash, self, impl, "\n";
}
method Assigned(b: bool) returns (r: int) {
  var x: int;
  { var x := 6; print x, " "; x := 9; }
  { x := 7; }
  var y: int;
  if b { { y := 1; } } else { { var y := 5; print y; } y := 2; }
  print x, y, "\n";
  r := x;
}
method Closure() {
  var x := 5;
  var c := new Cell(1);
  { var c := new Cell(2); var x := [1, 2]; c.v := 3; print c.v, x, " "; }
  { var y := x; x := y + 1; }
  assert x == 6 && c.v == 1;
  print c.v, x, "\n";
}
method Moved() returns (s: seq<int>) {
  var t := [1, 2, 3];
  { var u := t; print u, " "; }
  { s := t + t; }
  print t, "\n";
}
method Early(b: bool) returns (s: seq<int>) {
  { var s := "x"; print s, " "; }
  { s := [1]; if b { return; } }
  s := s + [2];
}
method TailRec(n: nat, acc: int) returns (r: int) {
  { var n := "t"; var acc := "u"; print n, acc, " "; }
  if n == 0 { return acc; }
  { var acc := acc + n; r := TailRec(n - 1, acc); }
}
method Main() {
  Plain(); DiffType();
  var r := Out(); print r, "\n"; r := OutLate(); print r, "\n";
  Param(3); Labelled(true); Labelled(false); Match(None); Match(Some(1)); MatchCaseVar(None, 4); MatchCaseVar(Some(1), 4);
  Ifs(true); Ifs(false); Loops(); r := LoopOut(); print r, "\n";
  var a := new int[3](_ => 0); Forall(a); SuchThat(); Lets(); print LetF(3), " ", MatchF(3, Some(8)), "\n";
  Keywords(); r := Assigned(true); r := Assigned(false); print r, "\n"; Closure();
  var s := Moved(); print s, "\n"; s := Early(true); print s; s := Early(false); print s, "\n";
  r := TailRec(3, 0); print r, "\n";
}
