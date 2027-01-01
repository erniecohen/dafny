// Labels of assertions and other statements do denote states, and the label of a precondition can still be revealed

class Cell {
  var data: int
}

method Revealed(c: Cell)
  requires R: c.data == 5
  modifies c
{
  assert old(c.data) == 5 by {
    reveal R;
  }
}

method Hidden(c: Cell)
  requires R: c.data == 5
{
  assert c.data == 5; // error: R is not revealed
}

method Statement(c: Cell)
  requires R: c.data == 5
  modifies c
{
  c.data := 6;
  assert A: true;
  c.data := 7;
  label L:
  c.data := 8;
  assert old@A(c.data) == 6;
  assert old@L(c.data) == 7;
  assert unchanged@L(c); // error
}

// An argument that does not depend on the heap needs no state, so this is only a warning
method Useless(b: bool, s: seq<int>, ghost c: Cell)
  requires R: |s| > 3
{
  assert old@R(b) == b; // warning
  assert old@R(s[0]) == s[0] by { // warning
    reveal R;
  }
  assert old@R(c) == c; // warning
  assert old@R(b); // warning; error
}
