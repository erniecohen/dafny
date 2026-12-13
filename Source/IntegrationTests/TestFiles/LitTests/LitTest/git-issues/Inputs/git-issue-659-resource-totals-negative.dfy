lemma Invalid(x: int) {
  assert x > 0;
}
lemma {:isolate_assertions} Vacuity(x: int) {
  assert x + 0 == x;
  assert false;
}
