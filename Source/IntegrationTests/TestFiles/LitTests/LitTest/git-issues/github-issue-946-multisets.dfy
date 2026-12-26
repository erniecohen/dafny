// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/946): Go compared multisets by their number of elements modulo 2^64.
// The Rust compiler does not support the update of a multiset.

newtype i64 = x: int | -0x8000_0000_0000_0000 <= x < 0x8000_0000_0000_0000
newtype u8 = x: int | 0 <= x < 0x100

method Main() {
  var empty: multiset<int> := multiset{};
  var many: multiset<int> := empty[1 := 0x1_0000_0000_0000_0000];
  assert many[1] == 0x1_0000_0000_0000_0000;
  assert many != empty && empty < many && !(many <= empty);
  print many == empty, " ", empty == many, " ", empty < many, " ", many <= empty, " ", |many|, "\n";
  var one := multiset{1};
  var more: multiset<int> := empty[1 := 0x1_0000_0000_0000_0001];
  assert one[1] == 1 && more[1] == 0x1_0000_0000_0000_0001;
  assert one != more && one < more;
  print one == more, " ", one < more, " ", one < one, "\n";

  // A multiplicity of a native type did not compile in Go
  var n: u8, k: i64 := 200, 3;
  var updated := multiset{1, 2}[1 := n][2 := k];
  assert updated[1] == 200 && updated[2] == 3;
  print updated[1], " ", updated[2], "\n";
}
