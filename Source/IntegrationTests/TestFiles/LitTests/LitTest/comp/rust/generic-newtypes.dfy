// NONUNIFORM: Test of the Rust backend's support for generic newtypes
// RUN: %baredafny run -t:rs --enforce-determinism --type-system-refresh --general-newtypes=true "%s"
// RUN: %baredafny run -t:rs --unicode-char=false --enforce-determinism --type-system-refresh --general-newtypes=true "%s"

newtype Short<T> = s: seq<T> | |s| <= 5
type CharShort = Short<char>
newtype {:rust_erased true} ShortAll<T(==)> = s: seq<T> | |s| <= 5
  witness if forall x <- [] :: ShortAll<T>.Ok(x) then [] else []
{
  static predicate Ok(x: T) { true }
}
newtype ShortWitness<T> = s: seq<T> | |s| <= 5 witness []
const shortWitness: ShortWitness<int>

// s and a are initialized with the witnesses of their types, s at the method's type parameter. ShortAll's witness
// passes a T to a member of ShortAll, which takes it by reference in Rust even when T is bool, as for a.
method GenericWitnesses<U>(u: U) returns (s: ShortWitness<U>, a: ShortAll<bool>) {
  s, a := [u], [true];
}

method Main() {
  var s: Short<char> := "ab";
  expect s == ['a', 'b'];
  var ab: CharShort := "ab";
  expect ab == ['a', 'b'];
  var w, a := GenericWitnesses(1);
  expect w == [1] && a == [true] && shortWitness == [];
}
