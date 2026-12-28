// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" >> "%t"
// RUN: %exits-with 4 %verify --relax-definite-assignment "%s" >> "%t"
// RUN: %exits-with 4 %verify --legacy-definite-assignment-after-new "%s" >> "%t"
// RUN: %verify "%S/Inputs/git-issue-809-positive.dfy" >> "%t"
// RUN: %verify --legacy-definite-assignment-after-new "%S/Inputs/git-issue-809-positive.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/809): the verifier dropped the
// definite-assignment trackers of all variables at "new;", not only those of the fields, so after it a
// constructor could read a local declared before it without assigning it, which proved false.  Each Bad
// constructor must be rejected.  The hidden --legacy-definite-assignment-after-new restores the old,
// unsound rule, under which only the controls fail.  A local that is assigned before or after "new;"
// may still be read (Inputs/git-issue-809-positive.dfy).

type Empty = x: int | false witness *
type GGG = x: int | x == 5 || x == 7 witness *

lemma L(e: Empty)
  ensures false
{ }

class C {
  const f: GGG

  // The reproducer
  constructor Bad(g: GGG)
    ensures false
  {
    var x: Empty;
    f := g;
    new;
    L(x);  // error: x was never assigned
  }

  constructor BadRead(g: GGG) {
    var x: GGG;
    f := g;
    new;
    var y := x;  // error: x was never assigned
  }

  constructor BadOnePath(g: GGG, b: bool) {
    var x: GGG;
    f := g;
    if b { x := g; }
    new;
    var y := x;  // error: x may not have been assigned
  }

  // The controls: a field is still checked at "new;", and false does not follow from the check
  constructor ControlField(g: GGG) {
    var x: GGG := g;
    new;  // error: f was not assigned
  }

  constructor ControlFalse(g: GGG)
    ensures false  // error
  {
    var x: GGG := g;
    f := x;
    new;
    var y := x;
  }
}
