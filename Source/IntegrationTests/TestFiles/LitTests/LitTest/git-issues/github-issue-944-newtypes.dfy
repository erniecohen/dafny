// RUN: %run --target cs --enforce-determinism --type-system-refresh --general-newtypes --general-traits=datatype "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %run --target rs --enforce-determinism --type-system-refresh --general-newtypes --general-traits=datatype "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Newtypes based on char and on subset types of other newtypes

module P1 {
  newtype Ch = c: char | 'a' <= c <= 'z' witness 'a'
  method RunAll() { var c: Ch := 'c'; print c, " ", c == 'c', " ", c < 'd', "\n"; }
}

module P2 {
  newtype Ch = c: char | 'a' <= c <= 'z' witness 'a'
  newtype Ch2 = c: Ch | c < 'd' witness 'b'
  type SCh = c: char | c < 'x'
  newtype Ch3 = c: SCh | c != 'q' witness 'r'
  newtype Any = char
  method RunAll() {
    var c: Ch := 'c'; var d: Ch2 := 'a'; var e: Ch3 := 'e'; var f: Any := 'f';
    print c, d, e, f, c < 'd', d >= 'c', e == 'e', f as char, d as Ch, d as char, "\n";
    print f as int, " ", f - 'a', "\n";
    var s: seq<Ch> := ['a', 'b']; print s[0], |s|, "\n";
  }
}

module P3 {
  newtype Byte = x: int | 0 <= x < 256
  type Medium = x: Byte | x < 100
  newtype Small = x: Medium | x < 10
  method RunAll() { var s: Small := 3; print s, "\n"; }
}

module P4 {
  newtype Byte = x: int | 0 <= x < 256
  type Medium = x: Byte | x < 100
  type Med2 = x: Medium | x < 50
  newtype Small = x: Medium | x < 10
  newtype Tiny = x: Small | 1 <= x < 5 witness 2
  newtype S2 = x: Med2 | x < 10
  type I100 = x: int | 0 <= x < 100
  newtype FromInt = x: I100 | x < 60
  type Neg = x: int | x < 0 witness -4
  newtype FromNeg = x: Neg | x < -1 witness -7
  newtype FromNat = x: nat | true
  type ShortSeq = s: seq<int> | |s| < 5
  newtype SS = s: ShortSeq | |s| < 3
  newtype R = r: real | r > 0.0 witness 1.5
  type RR = r: R | r < 3.0 witness 2.0
  newtype RRR = r: RR | r < 2.5 witness 1.0
  const a: Small const b: Tiny const c: FromNeg const d: RRR const e: S2 const o: Opt<Tiny> const w: W
  datatype Opt<T> = N(t: T) | O datatype W = W(s: Small, r: RRR, t: Tiny)
  method RunAll() {
    var s: Small := 3; print s, s + 1, s as int, s as Byte, s as Medium, " ", s * 2 < 7, "\n";
    var t: Tiny := s as Tiny; print t, t as Small, t as int, t - 1, "\n";
    var u: S2 := 4; print u, u as Med2, u as Byte, "\n";
    var f: FromInt := 5; print f, f + 7, f as int, f as I100, f / 2, "\n";
    var n: FromNeg := -9; print n, n as Neg, "\n"; var m: FromNat := 7; print m + 3, m as nat, "\n";
    var q: SS := [1, 2]; print q, |q|, q[1], "\n"; var r: RRR := 1.5; print r, r + 0.5, r as real, "\n";
    print a, b, c, d, e, o, w, "\n";
  }
}

method Main() {
  P1.RunAll();
  P2.RunAll();
  P3.RunAll();
  P4.RunAll();
}
