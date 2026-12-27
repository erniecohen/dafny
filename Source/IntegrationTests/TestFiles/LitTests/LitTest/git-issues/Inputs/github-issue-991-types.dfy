// The derived newtype gives other type arguments to the trait than its base newtype does.  The inherited members do not
// have the types of the members they would implement.
trait Tr<X> {
  ghost function F(x: X): X
  lemma L(x: X) ensures F(x) == x
}
newtype Q extends Tr<bool> = x: int | 0 <= x < 100 {
  ghost function F(x: bool): bool { x }
  lemma L(x: bool) {}
}
newtype QQ extends Tr<int> = Q // error (twice)
newtype G<Y> extends Tr<Y> = x: int | 0 <= x < 100 {
  ghost function F(x: Y): Y { x }
  lemma L(x: Y) {}
}
newtype GG<Z> extends Tr<Z> = G<set<Z>> // error (twice)
