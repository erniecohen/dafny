newtype u8 = x: int | 0 <= x < 256
newtype Natural = x: int | 0 <= x

function Count(m: multiset<int>): u8
  requires m[3] < 256
{
  m[3]
}

function Sum(m: multiset<int>, v: u8): u8
  requires m[3] < 100 && v < 100
{
  m[3] + v
}

function Unbounded(m: multiset<int>): Natural {
  m[3]
}

method Main() {
  var m := multiset{3, 3, 4};
  print Count(m), " ", Sum(m, 5), " ", Unbounded(m), "\n";
  var u: u8 := m[4];
  var i: int := m[5];
  print u, " ", i, "\n";
}
