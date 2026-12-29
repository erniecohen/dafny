// RUN: %testDafnyForEachCompiler "%s" -- --type-system-refresh=true --general-newtypes=true

// Regression (https://github.com/erniecohen/dafny/issues/930): if the constraint of a newtype has a bound that is not a
// compile-time constant, and its other bounds are those of a native type, then a type test for it was always true. Every
// value printed is asserted first.

function Limit(): int { 10 }

newtype Upper = x: int | 0 <= x < 256 && x < Limit()
newtype Lower = x: int | 0 <= x < 256 && Limit() <= x witness 10
newtype Exact = x: int | 0 <= x < 256 && x == Limit() witness 10

// controls: a bound that is a constant, and a type that has every value of its native type
newtype Constant = x: int | 0 <= x < 256 && x < 10
newtype Full = x: int | 0 <= x < 256

method Main() {
  var n: int := 200;
  var m: int := 5;
  var ten: int := 10;
  assert !(n is Upper) && m is Upper;
  print n is Upper, " ", m is Upper, "\n";
  assert n is Lower && !(m is Lower);
  print n is Lower, " ", m is Lower, "\n";
  assert !(n is Exact) && ten is Exact;
  print n is Exact, " ", ten is Exact, "\n";
  assert !(n is Constant) && m is Constant;
  print n is Constant, " ", m is Constant, "\n";
  assert n is Full && !(-m is Full);
  print n is Full, " ", -m is Full, "\n";
}
