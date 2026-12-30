// RUN: %exits-with 4 %verify --allow-warnings "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/1082: a call assumed the types of its results before it
// checked the callee's precondition, and about the heap at the start of the caller.  So a call that
// returned a value of an empty type proved its own precondition, and a method that created an object
// could prove that one was allocated before.

type Empty = x: int | false witness *
type Small = x: int | x < 10

// An empty result type

lemma Impossible() returns (e: Empty)
  requires false
{ }

lemma Contradiction()
  ensures false
{
  var e := Impossible(); // error: precondition
}

method Compiled(x: int) returns (e: Empty, ok: bool)
  requires x == 7
  decreases *
{
  print x, " == 7 was proved\n";
  while true
    decreases *
  { }
}

method CallCompiled()
  decreases *
{
  var e, ok := Compiled(3); // error: precondition
}

method GhostResult(x: int) returns (ghost e: Empty)
  requires x == 7
  decreases *
{
  while true
    decreases *
  { }
}

method CallGhostResult()
  decreases *
{
  ghost var e := GhostResult(3); // error: precondition
}

// The heap at the start of the caller

class C {
  constructor () { }
}

iterator Iter() { }

method NewObject()
  ensures exists c: C :: old(allocated(c)) // error
{
  var c := new C();
}

method NewIterator()
  ensures exists i: Iter :: old(allocated(i)) // error
{
  var i := new Iter();
}

// What a call may still assume about its results, after the call

method GetSmall() returns (s: Small, c: C)

method AfterCall()
  ensures exists c: C :: allocated(c)
{
  var s, c := GetSmall();
  assert s < 10;
  assert allocated(c);
}

method AfterImpossibleCall()
  ensures false
  decreases *
{
  var e, ok := Compiled(7);
}
