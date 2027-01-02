// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"
// RUN: %verify --type-system-refresh --general-traits=datatype --general-newtypes --allow-warnings --legacy-resolver-checks "%s" > "%t"
// RUN: %diff "%s.legacy.expect" "%t"

// If an extreme lemma can call itself through the trait whose lemma it overrides, the specification of its prefix lemma
// must conform to that of the prefix lemma in the trait, because the call relies on the latter.

least predicate Even(n: int) {
  n == 0 || Even(n - 2)
}

greatest predicate Any(n: int) { Any(n + 1) }

trait T extends object {
  least predicate P(n: int)

  // This precondition is equivalent to Even(n), but in the prefix lemma it is weaker than Even#[_k](n)
  least lemma Requires(n: int)
    requires n == 0 || Even(n - 2)
    ensures n % 2 == 1

  // This postcondition is equivalent to Any(n), but in the prefix lemma it is stronger than Any#[_k](n)
  greatest lemma Ensures(n: int)
    ensures Any(n + 1)

  least lemma Decreases(n: nat)
    requires Even(n)
    ensures n % 2 == 1

  least lemma Recursive(n: int)
    requires Even(n)
    ensures n % 2 == 0

  least lemma OverriddenPredicate(n: int)
    requires P(n)
    ensures n % 2 == 0

  least lemma NoRecursion(n: int)
    requires P(n)
    ensures n % 2 == 0

  least lemma EquivalentWithoutRecursion(n: int)
    requires n == 0 || Even(n - 2)
    ensures n % 2 == 0
}

class C extends T {
  least predicate P(n: int) {
    n == 0 || P(n - 2)
  }

  least lemma Requires(n: int) // error: precondition of the prefix lemma
    requires Even(n) || false // (the disjunction avoids a second error for the same condition)
    ensures n % 2 == 1
  {
    var t: T := this;
    t.Requires(n);
  }

  greatest lemma Ensures(n: int) // error: postcondition of the prefix lemma
    ensures Any(n)
  {
    var t: T := this;
    t.Ensures(n);
  }

  least lemma Decreases(n: nat) // error: decreases clause of the prefix lemma
    requires Even(n)
    ensures n % 2 == 1
    decreases n + 1
  {
    var t: T := this;
    t.Decreases#[_k](n);
  }

  least lemma Recursive(n: int)
    requires Even(n)
    ensures n % 2 == 0
  {
    var t: T := this;
    if n != 0 {
      t.Recursive(n - 2);
    }
  }

  least lemma OverriddenPredicate(n: int)
    requires P(n) // fine, since the lemma in the trait here stands for C.P, too
    ensures n % 2 == 0
  {
    if false {
      var t: T := this;
      t.OverriddenPredicate(n);
    } else if n != 0 {
      OverriddenPredicate(n - 2);
    }
  }

  least lemma NoRecursion(n: int)
    requires P(n)
    ensures n % 2 == 0
    decreases 0 // fine, since there is no recursion through the trait
  {
    if n != 0 {
      NoRecursion(n - 2);
    }
  }

  least lemma EquivalentWithoutRecursion(n: int)
    requires Even(n)
    ensures n % 2 == 0
  {
    if n != 0 {
      EquivalentWithoutRecursion(n - 2);
    }
  }
}

// A lemma of another declaration is part of the recursion

trait Indirect extends object {
  least lemma L(n: int)
    requires n == 0 || Even(n - 2)
    ensures false
    decreases n, 1
}

least lemma Helper(i: Indirect, n: int)
  requires Even(n)
  ensures false
  decreases n, 0
{
  i.L(n);
}

class D extends Indirect {
  least lemma L(n: int) // error: precondition of the prefix lemma
    requires Even(n) || false // (the disjunction avoids a second error for the same condition)
    ensures false
    decreases n, 1
  {
    Helper#[_k](this, n);
  }
}

method Main() {
  var d := new D;
  d.L(0);
  assert false; // the error above is what makes this provable
}
