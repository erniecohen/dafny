// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/945): in Java, the conversion of the size of a multiset to a native
// type went through "int". The Rust compiler does not support the update of a multiset.

newtype u32 = x: int | 0 <= x < 0x1_0000_0000
newtype u64 = x: int | 0 <= x < 0x1_0000_0000_0000_0000

method Main() {
  var a: multiset<int> := multiset{}[1 := 3_000_000_000];
  Size(a, 3_000_000_000);
  Size(multiset{}[1 := 5], 5);
  Size(multiset{}, 0);
  var b: multiset<int> := multiset{}[1 := 0x8000_0000_0000_0000];
  assert |b| == b[1];
  assert |b| as u64 == 0x8000_0000_0000_0000;
  print |b|, " ", |b| as u64, "\n";
}

method Size(m: multiset<int>, n: int)
  requires 0 <= n < 0x1_0000_0000
  requires m == multiset{}[1 := n]
{
  assert |m| == m[1];
  assert |m| as u32 == n as u32 && |m| as u64 == n as u64;
  print |m|, " ", |m| as u32, " ", |m| as u64, "\n";
}
