// Quantifiers and comprehensions nested inside one another.
method NestedTrue() {
  assert forall i :: 0 <= i < 3 ==> forall k :: 0 <= k < i ==> k < 2;
  var s := set i | 0 <= i < 3 :: i * 2;
  assert forall x :: x in s ==> 0 <= x < 6;
}

method NestedFalse() {
  assert forall i :: 0 <= i < 3 ==> forall k :: 0 <= k <= i ==> k < 2;
}

method ComprehensionFalse() {
  var s := set i | 0 <= i < 3 :: i * 2;
  assert 3 in s;
}
