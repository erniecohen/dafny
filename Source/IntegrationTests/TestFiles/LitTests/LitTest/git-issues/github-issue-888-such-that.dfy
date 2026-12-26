// RUN: %exits-with 3 %run "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The compiler rejects a such-that whose witness it cannot check to have the type of the variable.

method Let(t: set<seq<int>>) returns (r: seq<nat>)
  requires [5] in t && forall s: seq<nat> | s in t && |s| == 1 :: s == [5]
{
  r := var s: seq<nat> :| s in t && |s| == 1; s; // error
}

method Assign(t: set<seq<int>>) returns (r: seq<nat>)
  requires [5] in t
{
  var s: seq<nat> :| s in t && |s| == 1; // error
  r := s;
}

method Main() {
  var r := Let({[5], [-1]});
  print r, "\n";
  r := Assign({[5], [-1]});
  print r, "\n";
}
