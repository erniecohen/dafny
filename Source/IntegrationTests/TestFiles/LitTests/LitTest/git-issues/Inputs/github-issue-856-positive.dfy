// Refinements next to the ones that crashed, which are accepted

abstract module Parent {
  datatype Res = Ok(v: int) | Err {
    predicate IsFailure() { Err? }
    function PropagateFailure(): Res requires IsFailure() { this }
    function Extract(): int requires !IsFailure() { v }
  }
  function F(): Res { Ok(1) }

  method AssignOrReturn() returns (r: Res)
    ensures r == Ok(1)
  {
    var x :- F();
    r := Ok(x);
  }

  method Nondeterministic() returns (r: int)
    ensures r >= 0
  {
    var x: int :| x >= 0;
    r := x;
  }

  class C {
    var f: int
    constructor Make()
      ensures f == 0
    {
      f := 0;
    }
  }
}

module Child refines Parent {
  method AssignOrReturn() returns (r: Res) {
    ...;
    var y := 2; // a different name
    ...;
  }

  method Nondeterministic() returns (r: int) {
    var x := 2; // replaces the parent's choice
    ...;
  }

  class C ... {
    constructor Make() {
      ...;
    }
  }
}
