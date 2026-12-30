// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// Controls for https://github.com/erniecohen/dafny/issues/1123: what follows a labelled "match" statement is
// verified for each "break" out of it.

method WrongAfterBreak(o: int) returns (r: int) {
  label L: match o {
    case 1 => r := 1; if r == 1 { break L; } r := 9;
    case _ => r := 2;
  }
  assert r == 2; // error: r may be 1
}

method Reached(b: bool) {
  label L: match b {
    case true => break L;
    case false =>
  }
  assert false; // error
}

method SkipsRest(b: bool) returns (r: int) {
  r := 0;
  label L: match b {
    case true => break L;
    case false => r := 1;
  }
  assert r == 1; // error
}

// The label is found in the bodies of other statements, in functions, in types, and in the copy of a precondition for
// another type. All of this verifies.

class Cell { var f: int }
method Bodies(c: Cell, s: seq<int>) modifies c {
  label L: match |s| { case 0 => c.f := 1; case _ => }
  assert |s| == 0 ==> c.f == 1;
  label N: match |s| {
    case 0 =>
      forall i | 0 <= i < |s| ensures s[i] == s[i] { label P: match i { case 0 => assert true; case _ => } }
    case _ =>
      calc { 1; { label Q: match 3 { case 3 => assert 1 == 1; case _ => } } 1; }
      break N;
  }
  assert true by { label R: match |s| { case 0 => case _ => break R; } }
}
ghost function F(s: seq<int>): int { assert true by { label R: match |s| { case 0 => break R; case _ => } } 0 }
type T = x: int | (assert true by { label R: match x { case 0 => break R; case _ => } } true) witness *
function G<X(==)>(x: X): int requires (assert true by { label R: match x == x { case true => break R; case _ => } } true) { 0 }
method U() { var y := G(3); var z := G("a"); }
method NoCases(x: T, s: seq<int>) {
  label L: match 0 { case 0 => label L2: match |s| { case _ => if |s| == 0 { break L; } } return; case _ => assert false; }
  assert |s| == 0;
}
method Bare(d: seq<int>) returns (r: int) {
  label L: match |d| case 0 => r := 1; if * { break L; } case _ => r := 2;
}
