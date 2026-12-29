// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %build "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %resolve --show-hints "%s" > "%t.hints"
// RUN: %OutputCheck --file-to-check "%t.hints" "%s"

// https://github.com/erniecohen/dafny/issues/1053: "build" verifies the iterators of an abstract import too. For this
// copy, it could not prove that a loop that keeps yielding terminates.

module A {
  iterator While() yields (x: nat) {
    while true {
      yield 0;
    }
  }

  iterator Explicit() yields (x: nat) {
    var i := 0;
    // CHECK: .*Info: decreases _yieldCount, 0
    while true
      decreases 0
    {
      yield i;
      i := i + 1;
    }
  }

  iterator Alternatives(n: nat) yields (x: nat) {
    while {
      case true => yield n;
      case n == 0 => yield 1;
    }
  }

  iterator MayNotYield(b: bool) yields (x: nat) {
    while { // error: termination
      case b => yield 0;
      case !b =>
    }
  }

  iterator Vacuity() yields (x: nat) {
    while true {
      yield 0;
      assert false; // error
    }
  }
}

abstract module C {
  import X : A
}
