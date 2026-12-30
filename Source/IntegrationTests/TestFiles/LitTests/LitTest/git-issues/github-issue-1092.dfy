// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --allow-warnings

// The "ensures" clauses of an iterator could say that the iterator is still Valid() after MoveNext has returned "false".
// The caller could then call MoveNext again and assume the clauses once more, which proves "false".

class C {
  var x: int
  ghost var it: object?
  constructor() ensures x == 0 { x := 0; }
}

iterator Inc(c: C)
  modifies c
  ensures c.x == old(c.x) + 1
  ensures Valid() // error: MoveNext returned "false"
{
  c.x := c.x + 1;
}

// With the clause above, this was provable. Compiled code of the second call does nothing, so c.x is 1.
method FalseProof() {
  var c := new C();
  var it := new Inc(c);
  var more := it.MoveNext();
  if !more {
    more := it.MoveNext();
    if !more {
      assert c.x == 2;
    }
  }
}

// Other ways to say it

iterator Unchanged() ensures unchanged(this) { } // error

iterator UnchangedInSet(s: set<object>) requires s == {} ensures unchanged(s + {this}) { } // error

iterator Conditional(b: bool) ensures b ==> Valid() { if b { } } // error

iterator AfterYield() yields (y: int) ensures unchanged(this) { yield 1; if y == 1 { yield 2; } } // error

iterator AfterLoop(n: nat) ensures Valid() { for i := 0 to n { if i == 3 { break; } } } // error

iterator FromOld() ensures old(Valid()) ==> Valid() { } // error

iterator Lambda() ensures (() reads this, this._reads, this._new => Valid())() { } // error

iterator FunctionValue() ensures var f := Valid; f.requires() ==> f() { } // error

iterator Alias(c: C) modifies c ensures c.it == this && (c.it is Alias) && (c.it as Alias).Valid() { c.it := this; } // error

iterator Quantifier() // error
  ensures forall i: Quantifier :: old(allocated(i)) && old(i.Valid()) ==> i.Valid()
{
}

ghost predicate IsValid(it: ByPredicate) reads it, it._reads, it._new { it.Valid() }
iterator ByPredicate() ensures IsValid(this) { } // error

ghost opaque predicate IsValidOpaque(it: ByOpaque) reads it, it._reads, it._new { it.Valid() }
iterator ByOpaque() ensures IsValidOpaque(this) { reveal IsValidOpaque(); } // error

ghost predicate IsValidRec(it: ByRecursion, n: nat) reads it, it._reads, it._new {
  if n == 0 then it.Valid() else IsValidRec(it, n - 1)
}
iterator ByRecursion() ensures IsValidRec(this, 3) { } // error

datatype Holder = Holder(it: ByMember) {
  ghost predicate IsValid() reads it, it._reads, it._new { it.Valid() }
}
iterator ByMember() ensures Holder(this).IsValid() { } // error

twostate predicate Same(o: object) reads o { unchanged(o) }
iterator ByTwoState() ensures Same(this) { } // error

ghost function {:axiom} ValidOf(it: ByValue): (f: () ~> bool) ensures f == it.Valid
iterator ByValue() ensures ValidOf(this)() { } // error

ghost function {:axiom} AlwaysValidOf(it: BySequence): (f: int ~> bool)
  ensures f == ((i: int) reads it, it._reads, it._new => it.Valid())
iterator BySequence() ensures seq(1, AlwaysValidOf(this)) == [true] { } // error

// The new value of the hidden field is not "false" either

iterator NotValid() ensures !Valid() { } // error

// Controls: the end of the body is not vacuous

iterator Vacuous() yields (y: int) ensures false { yield 1; } // error

iterator WrongParameter(n: nat) ensures n == 4 { } // error
