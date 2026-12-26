// RUN: %verify --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %run --no-verify --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --target cs --output "%t.cs/out" "%s" >> "%t"
// RUN: %run --no-verify --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --target py --output "%t.py/out" "%s" >> "%t"
// RUN: %run --no-verify --enforce-determinism --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --target rs --output "%t.rs/out" "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

newtype U8 = x: int | 0 <= x < 256

predicate IsTwo(i: U8) { i == 2 }

method Main() {
  var counts := multiset{1, 1, 2};

  var a := new U8[3](_ => 0);
  forall i: U8 | i == counts[1] {
    a[i] := i + 7;
  }
  assert a[2] == 9;
  print a[2], "\n";

  // Build a multiplicity above the native range without a multiset update.
  var big := multiset{1};
  big := big + big; // 2
  big := big + big; // 4
  big := big + big; // 8
  big := big + big; // 16
  big := big + big; // 32
  big := big + big; // 64
  big := big + big; // 128
  big := big + big; // 256
  big := big + counts;
  assert big[1] == 258;

  // The multiplicity can exceed U8 and still be a valid operand.
  var seven: U8 := 7;
  var quotient: U8 := big[1] / 4;
  assert quotient == 64 && seven < big[1];
  print quotient, " ", seven < big[1], "\n";

  var empty := set i: U8 {:trigger IsTwo(i)} | i == big[1] && IsTwo(i) :: i;
  assert empty == {};
  print |empty|, "\n";

  var found := exists i: U8 | i == big[1] :: IsTwo(i);
  assert !found;
  print found, "\n";

  var one: U8 := 1;
  var small: multiset<U8> := multiset([counts[2], one]);
  assert small[counts[2]] == 2 && small[big[1]] == 0;
  print small[counts[2]], " ", small[big[1]], "\n";

  var suffix: seq<U8> := [1];
  var concat: seq<U8> := [counts[1]] + suffix;
  assert concat == [2, 1];
  print concat, "\n";
}
