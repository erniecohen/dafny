lemma Probe(xs: seq<int>) {
 assert ((set i: int | 0 <= i < |xs| && xs[i] < 0 :: i) == {}) == (forall i: int | 0 <= i < |xs| :: xs[i] >= 0);
}
