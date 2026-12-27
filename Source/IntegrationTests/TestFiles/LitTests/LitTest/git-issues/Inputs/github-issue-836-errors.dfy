abstract module A {
  method M(b: bool, n: nat) returns (r: int) {
    r := 0;
    label L: while r < n { r := r + 1; }
    if b { r := 1; }
  }
}

module Duplicate refines A {
  method M ... {
    ...;
    label Q: while ... invariant 0 <= r { ...; }
    label Q: if ... { ...; }  // error: Q is already the label of the loop
  }
}

module DuplicateInherited refines A {
  method M ... {
    ...;
    label L: while ... invariant 0 <= r { ...; }
    label L: if ... { ...; }  // error: the merged loop has the label L once, and the "if" repeats it
  }
}

module NoMatch refines A {
  method M ... {
    ...;
    if ... { ...; }
    label Q: while ... invariant 0 <= r { ...; }  // error: there is no loop after the "if"
  }
}

module Break refines A {
  method M ... {
    ...;
    label Q: while ... invariant 0 <= r {
      ...;
      if r == 1 { break Q; }  // error: a refining body cannot leave the inherited loop
    }
  }
}
