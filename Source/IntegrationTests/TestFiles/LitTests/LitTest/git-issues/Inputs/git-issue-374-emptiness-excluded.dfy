class Cell {}
lemma ReferenceBinder(c: Cell) {
 assert (set d: Cell | d == c :: d) != {};
}
lemma InfiniteInputFiniteImage() {
 assert (set i: int | i >= 0 :: true) != {};
}
