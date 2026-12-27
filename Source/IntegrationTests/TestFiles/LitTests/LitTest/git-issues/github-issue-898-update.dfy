// RUN: %verify --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %run --no-verify --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --target cs --output "%t.cs/out" "%s" >> "%t"
// RUN: %run --no-verify --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --target py --output "%t.py/out" "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

newtype U8 = x: int | 0 <= x < 256

method Main() {
  var counts := multiset{7, 7, 7};
  var x: U8 :| x == counts[7];
  assert x + 7 == 10;
  print x + 7, "\n";

  var original: multiset<U8> := multiset{3, 3, 3, 3, 5};
  var updated: multiset<U8> := original[counts[7] := counts[7]];
  assert updated[3] == 3 && updated[5] == 1 && |updated| == 4;
  print updated[3], " ", updated[5], " ", |updated|, "\n";

  var inferred := original[counts[7] := counts[7]];
  var converted: multiset<U8> := inferred;
  assert converted == updated;
  print converted[3], "\n";

  // The overwritten value is not an element of the resulting map.
  var big := counts[7 := 258];
  var three: U8 := 3;
  var overwrite: map<U8, U8> := map[three := big[7], three := counts[7]];
  assert overwrite[3] == 3;
  print overwrite[3], "\n";
}
