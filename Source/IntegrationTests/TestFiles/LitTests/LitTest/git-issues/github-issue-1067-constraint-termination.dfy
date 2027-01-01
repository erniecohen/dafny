// RUN: %exits-with 2 %verify --type-system-refresh --general-newtypes --general-traits=datatype "%s" > "%t"
// RUN: %exits-with 2 %verify --additional-axioms=true --type-system-refresh --general-newtypes --general-traits=datatype "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// Control for github-issue-1067-constraint.dfy: a type whose constraint depends on the type itself, through a call that
// is dispatched to another module. "x is a T<D>" would mean "D.F(x)", which means that x is not a T<D>. So the facts
// about variables of T<D> would be contradictory, with --additional-axioms also in NoHint, which does not mention
// B.Constraint. The program must be rejected, and it is: D.F implements a member of another module but is not a leaf.
//
// With {:termination false} on A.Tr, Dafny does not check that (it warns), and False verifies, also without
// --additional-axioms. That is the unchecked assumption of https://github.com/erniecohen/dafny/issues/211;
// --modular-termination rejects the program also then.

module A {
  trait Tr { ghost predicate F(x: int) }
}

module B {
  import A
  ghost predicate Constraint<D extends A.Tr>(x: int, d: D) { (d as A.Tr).F(x) }
  type T<!D(!new) extends A.Tr> = x: int | forall d: D :: Constraint(x, d) witness *
}

module C {
  import A
  import B

  datatype D extends A.Tr = D {
    ghost predicate F(x: int) { !exists y: B.T<D> :: y == x } // error: not a leaf
  }

  lemma Hint(x: int, d: D)
    requires d.F(x)
    ensures B.Constraint<D>(x, d)
  {
    assert (d as A.Tr).F(x);
  }

  lemma NoHint(t: B.T<D>)
    ensures false
  {
    var d: D := D;
    assert d.F(t);
  }

  lemma False()
    ensures false
  {
    var x := 0;
    var d: D := D;
    if y: B.T<D> :| y == x {
      assert B.Constraint<D>(y, d);
      assert (d as A.Tr).F(y);
      assert d.F(y);
    } else {
      assert d.F(x);
      forall e: D ensures B.Constraint<D>(x, e) {
        assert e == d;
        Hint(x, e);
      }
      var z: B.T<D> := x;
      assert z == x;
    }
  }
}
