// RUN: %verify --allow-deprecation "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Regression (https://github.com/erniecohen/dafny/issues/1110): after "...;", a labelled "if ..." was matched with
// the first inherited "if" statement, whatever its labels. The parser crash of that issue is in dafny0/ParseErrors.dfy.

abstract module A {
  class C { var f: int }

  method M(c: C) modifies c {
    c.f := 0;
    if c.f == 0 { c.f := 1; }
    label L: if c.f == 1 { c.f := 2; }
    while c.f < 3 { c.f := c.f + 1; }
  }
}

module B refines A {
  method M(c: C) {
    ...;
    label L: label M: if ... { } // refines the second "if", which has the label L
    while ... { }
    assert old@L(c.f) == old@M(c.f) == 1;
  }
}
