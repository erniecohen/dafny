// NONUNIFORM: Test of the Rust backend's support for generic newtypes
// RUN: %baredafny run -t:rs --enforce-determinism --type-system-refresh --general-newtypes=true "%s"
// RUN: %baredafny run -t:rs --unicode-char=false --enforce-determinism --type-system-refresh --general-newtypes=true "%s"

newtype Short<T> = s: seq<T> | |s| <= 5
type CharShort = Short<char>

method Main() {
  var s: Short<char> := "ab";
  expect s == ['a', 'b'];
  var ab: CharShort := "ab";
  expect ab == ['a', 'b'];
}
