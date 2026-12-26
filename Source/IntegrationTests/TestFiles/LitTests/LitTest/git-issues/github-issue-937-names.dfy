// NONUNIFORM: Rust-specific regression, compared with C#.
// RUN: %baredafny run --target=cs --enforce-determinism "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %baredafny run --target=rs --enforce-determinism "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Names of variables in expressions, classes and comprehensions, and names that Rust reserves.

datatype Opt = None | Some(v: int)
datatype Two = Two(a: int, b: Opt)
method AssignLet() {
  var x := 5;
  x := var x := 6; x + 1;
  print x, " ";
  var s := "abc";
  s := var s := 3; [s as char, 'z'];
  print |s|, " ";
  var y := 1;
  y := var x := y + 1; var y := x + 1; var x := y * 2; x + y;
  assert x == 7 && y == 9;
  print x, y, "\n";
}
method AssignMatch(o: Opt) returns (r: int) ensures o.Some? ==> r == o.v + 1 {
  var x := 5;
  x := match o case Some(x) => x + 1 case None => x;
  print x, " ";
  var q := match Two(x, o) case Two(x, Some(o)) => x + o case Two(o, None) => o + 1;
  print q, " ";
  r := match o case Some(r) => r + 1 case None => 8;
  print x, "\n";
}
method AssignArr(a: array<int>, i: int) requires a.Length == 4 && 0 <= i < 3 modifies a ensures a[i] == 2 {
  var j := i;
  a[j] := var j := 1; j + 1;
  a[j + 1] := match Some(0) case Some(j) => j + 7 case None => j;
  print a[0], a[1], a[2], a[3], j, "\n";
}
method Ite(b: bool) {
  var x := 1;
  x := if b then var x := 2; x + 1 else if x == 1 then var x := "abcd"; |x| else x;
  print x, "\n";
}
function Fn(x: int, o: Opt): int {
  var y := x + 1;
  match o
  case Some(x) => (var y := x * 2; var x := y + 1; x) + y
  case None => var x := y; var y := x; x + y
}
function Curry(x: int): int -> int { (y: int) => var x := x + y; (y => x + y)(x) }
function Acc(n: nat, x: int): int { if n == 0 then x else var x := x + 1; var n := n - 1; Acc(n, x) }
function Sum(n: nat): int { if n == 0 then 0 else var m := n; var n := n - 1; m + Sum(n) }
method Escapes() {
  var a_kb := 1; var a'b := 2; var a_b := 3; var ab := 4; var a__b := 5;
  assert a_kb == 1 && a'b == 2 && a_b == 3;
  print a_kb, a'b, a_b, ab, a__b, " ";
  { var a'b := 6; var a_b := "k"; print a_kb, a'b, a_b, " "; }
  print a_kb, a'b, a_b, "\n";
  var hash := 1; var None := 2; var u8 := 3; var self := 4; var Self := 5; var final := 6; var dyn := 7; var async := 8;
  { var hash := "1"; var u8 := "3"; var self := "4"; var Self := "5"; var final := "6"; var dyn := "7"; var async := "8"; print hash, u8, self, Self, final, dyn, async, " "; }
  print hash, None, u8, self, Self, final, dyn, async, "\n";
}
class Cl {
  var f: int
  const k: int
  constructor(f: int) ensures this.f == f {
    var k := f + 1;
    { var k := "in"; print k; }
    this.k := k;
    { var f := 100; print f; }
    this.f := f;
    new;
    { var f := "post"; print f; }
    print f, k, "\n";
  }
  method M(f: int) returns (k: int) ensures k == f + this.f {
    { var f := f * 2; print f, " "; { var this_f := this.f; var f := "x"; print this_f, f, " "; } }
    k := f + this.f;
    { var k := 3; print k, "\n"; }
  }
  function G(k: int): (f: int) reads this { var f := k + 1; f + this.f }
  function H(k: int): (r: int) ensures r == k + 1 { k + 1 } by method { { var r := "h"; print r; } r := k; { var k := 1; r := r + k; } }
}
method Seqs() {
  var i := 9;
  var s := seq(3, i => i * i);
  var t := set i, j | 0 <= i < 3 && 0 <= j < 2 && (var i := i + j; i % 2 == 0) :: (i, j);
  var d, e := {0, 1, 2}, {0, 1, 4};
  var m := map i | i in d :: i + 1;
  var f := forall i | i in d :: exists j | j in e :: j == i * i;
  var g := (i: int) => (i: int) => i + 1;
  assert i == 9;
  print s, |t|, m[1], f, g(1)(2), i, "\n";
  var (a, b) := (i, s);
  { var (b, a) := (i + 1, "t"); print a, b, " "; }
  print a, b, "\n";
}
method Swap() {
  var a, b := 1, 2;
  { var a, b := b, a; print a, b, " "; a, b := b, a; print a, b, " "; }
  a, b := b, a;
  print a, b, "\n";
}
method TwoOut(x: int) returns (a: int, b: string) { a, b := x + 1, "b"; { var a, b := "a", 0; print a, b; } }
method Callee() { var a := 1; { var a, b := TwoOut(3); print a, b, " "; } var _, b := TwoOut(4); { var b: string; a, b := TwoOut(8); print a, b, " "; } print a, b, "\n"; }
method Loops() {
  var x := 0; var i := 3;
  while i > 0 invariant 0 <= i { var i' := i; { var i := "s"; if i' == 2 { x := x + 100; { var x := 1; } } } i := i' - 1; { var x := x + 1; if x == 101 { break; } if i == 5 { continue; } } }
  label A: for i := 0 to 3 { for i := 5 to 7 { var x := i; if i == 6 { continue A; } print i, x, " "; } }
  print x, i, "\n";
}
method Main() {
  AssignLet(); var r := AssignMatch(Some(3)); print r, "\n"; r := AssignMatch(None); print r, "\n";
  var a := new int[4](_ => 0); AssignArr(a, 1); Ite(true); Ite(false);
  print Fn(3, Some(4)), " ", Fn(3, None), " ", Curry(3)(4), " ", Acc(3, 5), " ", Sum(4), "\n";
  Escapes(); var c := new Cl(4); r := c.M(6); print r, c.G(2), c.H(6), "\n"; Seqs(); Swap(); Callee(); Loops();
}
