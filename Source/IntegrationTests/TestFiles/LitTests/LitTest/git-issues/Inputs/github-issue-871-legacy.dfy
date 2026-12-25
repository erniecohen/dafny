// With the option, the multiplicity is not checked, which proves false

newtype u8 = x: int | 0 <= x < 256
newtype Bag = m: multiset<int> | true

lemma InRange(u: u8)
  ensures u as int < 256
{
}

lemma Bad()
  ensures false
{
  var m: Bag := (multiset{})[3 := 300];
  assert m[3] == 300;
  var u: u8 := m[3];
  InRange(u);
}
