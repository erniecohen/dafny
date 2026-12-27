// Accepted only with --legacy-unchecked-multiset-index

function F(x: int): (r: nat)
  ensures false
{
  multiset{1}[F(x)]
}

lemma Bad()
  ensures false
{
  var _ := F(0);
}

method P(m: multiset<int>, z: int) {
  print m[1 / z], "\n";
}
