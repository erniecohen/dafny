// RUN: %verify --type-system-refresh:false --general-newtypes:false --general-traits=datatype --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %run --no-verify --type-system-refresh:false --general-newtypes:false --general-traits=datatype --standard-libraries:false --target cs --output "%t.cs/out" "%s" >> "%t"
// RUN: %run --no-verify --type-system-refresh:false --general-newtypes:false --general-traits=datatype --standard-libraries:false --target py --output "%t.py/out" "%s" >> "%t"
// RUN: %run --no-verify --enforce-determinism --type-system-refresh:false --general-newtypes:false --general-traits=datatype --standard-libraries:false --target rs --output "%t.rs/out" "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

newtype U8 = x: int | 0 <= x < 256

method Main() {
  var counts := multiset{1, 1, 2};
  var q: seq<seq<U8>> := [[counts[1] as U8, |counts| as U8]];
  var f: int -> U8 := x => counts[1] as U8;
  var built: seq<U8> := seq(3, i => f(i));
  var m: map<U8, U8> := map[counts[1] as U8 := |counts| as U8];
  assert q[0][0] == 2 && q[0][1] == 3 && built[2] == 2 && m[2] == 3;
  print q[0][0], " ", q[0][1], " ", built[2], " ", m[2], "\n";
}
