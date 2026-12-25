// The option does not change the check for a multiset whose type is not a newtype

newtype u8 = x: int | 0 <= x < 256

method Assign(m: multiset<int>) {
  var u: u8 := m[3]; // error
}
