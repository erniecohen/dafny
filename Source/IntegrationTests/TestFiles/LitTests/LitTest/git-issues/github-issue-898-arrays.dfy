// RUN: %verify --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %run --no-verify --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --target cs --output "%t.cs/out" "%s" >> "%t"
// RUN: %run --no-verify --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --target py --output "%t.py/out" "%s" >> "%t"
// RUN: %run --no-verify --enforce-determinism --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --target rs --output "%t.rs/out" "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

newtype I64 = x: int | -0x8000_0000_0000_0000 <= x < 0x8000_0000_0000_0000

method Main() {
  var m := multiset{1, 1, 2};
  var a := new I64[3](i => m[i]);
  var b := new I64[] [m[1], m[2]];
  var c := new I64[2, 2]((i, j) => m[i + j]);
  var d := new I64[1, 2, 2]((i, j, k) => m[i + j + k]);
  var initializer: int -> I64 := i => m[i];
  var e := new I64[3](initializer);
  var f := new seq<I64>[2] [[m[1]], [|m|]];
  var g := new seq<I64>[2, 2]((i, j) => [m[i + j]]);
  var h := new I64[2, 0]((i, j) => m[i + j]);
  var first: seq<I64> := [0, 2, 1];
  var second: seq<I64> := [2, 1];
  assert a[..] == first && b[..] == second && e[..] == a[..];
  assert c[0, 0] == 0 && c[0, 1] == 2 && c[1, 0] == 2 && c[1, 1] == 1;
  assert d[0, 1, 0] == 2 && d[0, 1, 1] == 1;
  assert f[0] == [2] && f[1] == [3] && g[1, 1] == [1] && h.Length1 == 0;
  print a[..], " ", b[..], " ", e[..], "\n";
  print c[0, 0], " ", c[0, 1], " ", c[1, 0], " ", c[1, 1], " ", d[0, 1, 0], " ", d[0, 1, 1], "\n";
  print f[0], " ", f[1], " ", g[1, 1], " ", h.Length1, "\n";
}
