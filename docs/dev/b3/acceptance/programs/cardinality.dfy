// Cardinality of sets, multisets and sequences.
method CardTrue(s: set<int>) {
  assert |{1, 2, 3}| == 3;
  assert |multiset{1, 1, 2}| == 3;
  assert |[1, 2] + [3]| == 3;
  assert |s + {}| == |s|;
}

method SetCardFalse() {
  assert |{1, 2, 2}| == 3;
}

method SeqCardFalse(q: seq<int>) {
  assert |q + [0]| == |q|;
}
