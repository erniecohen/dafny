// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

type Big = x: int | 5 < x witness *

method Local() {
  ghost var x: int;
  if !assigned(x) {
    opaque ensures x == 5 {
      x := 5;
    }
    assert false; // error
  }
}

class C {
  ghost var f: Big

  constructor Field() {
    if !assigned(f) {
      opaque ensures assigned(f) {
        f := 6;
      }
      assert false; // error
    }
  }

  constructor StaysAssigned() {
    f := 6;
    for i := 0 to 10 {
      opaque {
        f := 7;
      }
    }
    opaque {
      f := 8;
    }
  }
}
