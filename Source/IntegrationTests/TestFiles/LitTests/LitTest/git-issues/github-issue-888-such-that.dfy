// RUN: %exits-with 3 %run "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The compiler rejects a such-that whose witness it cannot check to have the type of the variable.

datatype Option<+T> = None | Some(value: T)

method Let(t: set<Option<int>>) returns (r: Option<nat>)
  requires Some(5) in t && forall s: Option<nat> | s in t && s.Some? :: s == Some(5)
{
  r := var s: Option<nat> :| s in t && s.Some?; s; // error
}

method Assign(t: set<Option<int>>) returns (r: Option<nat>)
  requires Some(5) in t
{
  var s: Option<nat> :| s in t && s.Some?; // error
  r := s;
}

method Main() {
  var r := Let({Some(5), Some(-1)});
  print r, "\n";
  r := Assign({Some(5), Some(-1)});
  print r, "\n";
}
