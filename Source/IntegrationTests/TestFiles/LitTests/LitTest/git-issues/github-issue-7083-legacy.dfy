// RUN: %testDafnyForEachResolver "%s" -- --legacy-heap-assumptions

// The old rules accept these programs, each of which is wrong

trait J extends object {
  function F(): int
    requires false
}

class C extends J {
  var data: int

  constructor ()
    ensures data == 0
  {
    data := 0;
  }

  function F(): int
    reads this
  {
    data
  }
}

method Override()
  ensures false
{
  var c := new C();
  ghost var a := c.F();
  c.data := 1;
  ghost var b := c.F();
}
