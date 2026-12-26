// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 2 %verify "%S/Inputs/github-issue-836-errors.dfy" >> "%t"
// RUN: %exits-with 2 %verify --type-system-refresh=false --general-newtypes=false "%S/Inputs/github-issue-836-errors.dfy" >> "%t"
// RUN: %resolve --allow-warnings --print:- "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/836): a label before a "while ..." or "if ..." template
// in a refining body crashed the parser.  The merged statement now has the label, as well as an inherited one.

module Cells {
  class Cell { var f: int }
}

abstract module A {
  import opened Cells

  method Loop(c: Cell, n: nat)
    modifies c
  {
    c.f := 0;
    label Inherited:
    while c.f < n
    {
      c.f := c.f + 1;
    }
  }

  method If(c: Cell, b: bool)
    modifies c
  {
    c.f := 1;
    if b {
      c.f := 2;
    } else {
      c.f := 3;
    }
  }
}

module B refines A {
  method Loop ... {
    ...;
    label P: label Q: while ...
      invariant 0 <= c.f <= n
    {
      ...;
    }
    assert old@P(c.f) == 0 && old@Q(c.f) == 0 && old@Inherited(c.f) == 0;
    assert c.f == n;
  }

  method If ... {
    ...;
    label Q: if ... {
      ...;
    }
    assert old@Q(c.f) == 1 && c.f != 1;
    assert old@Q(c.f) == c.f;  // error: Q is the state before the inherited "if"
  }
}
