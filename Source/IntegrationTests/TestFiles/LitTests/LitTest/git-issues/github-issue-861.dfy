// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %verify --legacy-lambda-reads-substitution "%S/Inputs/github-issue-861-legacy.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/861): a variable that occurred only in the reads clause of a
// lambda was not substituted. The verifier then assumed facts about the wrong variable, which proved false.

class Object {
  var data: int
}

ghost function K(n: nat, o: Object): set<Object> {
  if n == 0 then {} else {o}
}

lemma L(n: nat, o: Object)
  ensures ((x: int) reads K(n, o) => 0).reads(0) == K(n, o)
{
}

lemma ForallStatement(o: Object)
  ensures false // error
{
  forall m: nat {
    L(m, o);
  }
  assert K(0, o) == {};
  assert K(1, o) == {o};
}

// The facts are now about the right variable
lemma ForallStatementUse(o: Object)
{
  forall m: nat {
    L(m, o);
  }
  assert ((x: int) reads K(1, o) => 0).reads(0) == K(1, o);
  assert forall m: nat :: ((x: int) reads K(m, o) => 0).reads(0) == K(m, o);
}

// The parameter was undeclared where the default value is used
datatype D = D(n: nat, ghost o: Object, ghost h: int ~> int := (x: int) reads K(n, o) => 0)

method DefaultValue(o: Object) {
  var d := D(0, o);
  assert d.h.requires(0);
  assert d.h.reads(0) == {} by {
    assert K(0, o) == {};
  }
  var e := D(1, o);
  assert e.h.reads(0) == {}; // error
}

ghost function Read(n: nat, o: Object, h: int ~> int := (x: int) reads K(n, o) => 0): set<object?>
  requires h.requires(0)
  reads h.reads(0)
{
  h.reads(0)
}

method DefaultArgument(o: Object) {
  assert Read(1, o) == {o};
  assert Read(0, o) == {o}; // error
}

// Here the receiver occurs only in the reads clause
class Container {
  ghost const reader: int ~> int := (x: int) reads this => 0

  ghost predicate ReadsThis()
    reads this
  {
    ((x: int) reads this => 0).reads(0) == {this}
  }
}

lemma Receiver(a: Container, b: Container)
  requires a != b
{
  assert a.ReadsThis() && b.ReadsThis();
  assert false; // error
}
