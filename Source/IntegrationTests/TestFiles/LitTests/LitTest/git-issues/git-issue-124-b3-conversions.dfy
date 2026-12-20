// RUN: %exits-with 4 %verify --type-system-refresh=false --general-newtypes=false --cores 2 --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=false --general-newtypes=false --cores 2 --standard-libraries:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Dafny's typed conversions between bitvectors and int, real, char and ORDINAL, directly and from a generic
// position. They use the unsigned conversion wrapper with its range and equality axiom, the indexed int2bv
// builtin and the prelude's conversion functions.

function Id<T>(x: T): T { x }

method Words(w: bv8, v: bv16, r: real, c: char, o: ORDINAL)
  requires w == 65 && v == 2000 && r == 200.0 && c == 'A' && o == 5
{
  assert v as real == 2000.0 && (v as real) as int == 2000;
  assert Id(v) as real == 2000.0 && (Id(w) as real).Floor == 65;
  assert r as bv8 == 200 && Id(r) as bv8 == 200;
  assert w as char == 'A' && c as bv8 == w && Id(c) as bv16 == 65;
  assert (5 as bv8) as ORDINAL == o && o as bv8 == 5;
  assert 0 <= Id(v) as int < 65536;
}

method UnsignedRange(v: bv16)
{
  assert v as int < 65535;
}

method RealDoesNotFit(r: real)
  requires r == 300.0
{
  var w := Id(r) as bv8;
}

method FractionalReal(r: real)
  requires r == 2.5
{
  var w := r as bv8;
}

method Vacuity(w: bv8, v: bv16)
  requires w == 65 && v == 2000
{
  assert Id(v) as real == 2000.0 && w as char == 'A';
  assert false;
}
