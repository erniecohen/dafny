// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Reals and bitvectors in type-variable positions: boxed in sequences, sets, maps and datatypes, and passed
// through generic functions. Each crosses the carrier of Boogie's type encoding.

datatype Pair<A, B> = Pair(fst: A, snd: B)

function Id<T>(x: T): T { x }

function Twice<T>(x: T): Pair<T, T> { Pair(x, x) }

method BoxedReals(r: real, s: seq<real>)
  requires r == -1.5 && s == [r, 2.25]
{
  assert s[0] + s[1] == 0.75;
  assert r in s && 2.25 in s;
  assert Id(r) == r && Id(r) * 2.0 == -3.0;
  var p := Twice(r);
  assert p.fst == p.snd == -1.5;
  var m := map[r := s[1]];
  assert m[-1.5] == 2.25;
  var t: set<real> := {r, 0.5};
  assert 0.5 in t && -1.5 in t;
}

method BoxedWords(x: bv8, y: bv16, s: seq<bv8>)
  requires x == 255 && y == 256 && s == [x, 1]
{
  assert s[0] + s[1] == 0;
  assert Id(x) == x && Id(x) + 1 == 0;
  assert Id(y) as int == 256 && Id(y) >> 8 == 1;
  var p := Pair(x, y);
  assert p.fst as int + p.snd as int == 511;
  var m := map[1 := y];
  assert m[1] == y && m[1] as int == 256;
  var t: set<bv8> := {x, 1};
  assert 1 in t && 255 in t;
}

method Conversions(x: bv16, s: seq<bv16>)
  requires x == 2000 && s == [x]
{
  assert s[0] as int as real == 2000.0;
  assert (s[0] as int as real) as int == 2000;
  assert (Id(x) as int as real).Floor == 2000;
}

method WrongReal(r: real, s: seq<real>)
  requires r == -1.5 && s == [r]
{
  assert Id(s[0]) == 1.5;
}

method WrongWord(x: bv8, s: seq<bv8>)
  requires x == 255 && s == [x]
{
  assert Twice(s[0]).snd == 254;
}

method Vacuity(r: real, x: bv8, s: seq<real>, w: seq<bv8>)
  requires r == -1.5 && x == 255 && s == [r] && w == [x]
{
  assert Id(s[0]) == r && Id(w[0]) == x && Twice(r).fst == s[0];
  assert false;
}
