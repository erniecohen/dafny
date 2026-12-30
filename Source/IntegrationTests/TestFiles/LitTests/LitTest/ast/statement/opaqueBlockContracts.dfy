// RUN: %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --opaque-block-contracts "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

class Wrapper {
  var x: int
  ghost var g: int
}

// With --opaque-block-contracts, the block may have changed w.x, although its body did not.

method EmptyBody(w: Wrapper)
  modifies w
{
  w.x := 2;
  opaque
    modifies w
  {
  }
  assert w.x == 2; // error with the option
}

method NestedGhostBody(w: Wrapper)
  modifies w
{
  w.x := 2;
  opaque
    modifies w
  {
    w.g := 3;
    opaque modifies w { }
  }
  assert w.x == 2; // error with the option
}

datatype AB = A | B

method InMatch(w: Wrapper, ab: AB)
  modifies w
{
  w.x := 2;
  match ab {
    case A =>
      opaque
        modifies w
      {
      }
    case B =>
  }
  assert w.x == 2; // error with the option
}

method InLoop(w: Wrapper, n: nat)
  modifies w
{
  w.x := 2;
  for i := 0 to n {
    opaque
      modifies w
    {
    }
  }
  assert w.x == 2; // error with the option
}

// Accepted with and without the option

method Ensured(w: Wrapper)
  modifies w
{
  w.x := 2;
  opaque
    modifies w
    ensures w.x == 2
  {
  }
  assert w.x == 2;
}

method OtherField(w: Wrapper)
  modifies w
{
  w.x := 2;
  opaque
    modifies w`g
  {
    w.g := 3;
  }
  assert w.x == 2;
}

method InGhostIf(w: Wrapper, ghost b: bool)
  modifies w
{
  w.x := 2;
  if b {
    opaque
      modifies w
    {
    }
    assert w.x == 2; // ghost code changes no compiled field
  }
}
