// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"
// RUN: %exits-with 4 %verify --type-system-refresh --general-traits=datatype --general-newtypes --allow-warnings --legacy-resolver-checks "%s" > "%t"
// RUN: %diff "%s.legacy.expect" "%t"

// The conclusion of a calc statement composes the operators of the steps that are checked: not the main operator if
// no step uses it, and not an operator after the last line.

method MainOperatorNotUsedByAnyStep(a: int) {
  calc < {
    a;
    == a;
  }
  assert a < a; // error: the only step is a == a
}

method OperatorBeforeFinalHint(a: int) {
  calc {
    a;
    == a;
    < { assert true; }
  }
  assert a < a; // error: the < before the final hint belongs to no checked step
}

method InForallStatement() {
  forall x: int {
    calc < {
      x;
      == x;
    }
  }
  assert 0 < 0; // error
}

method InExpression(a: int) {
  assert (calc < { a; == a; } false); // error
}

method Implication(p: bool, q: bool)
  requires p
{
  calc ==> {
    q;
    <==> q && p;
  }
  assert (q ==> q && p) && (q && p ==> q);
  calc ==> {
    false;
    <==> false;
  }
  assert false; // error
}

method Conclusions(a: int, b: int, c: int)
  requires a < b <= c
{
  calc < {
    a;
    b;
    <= c;
  }
  assert a < c;
  calc <= {
    a;
    < b;
    c;
    == c;
  }
  assert a < c;
  calc {
    a;
    < b;
    <= { assert b <= c; }
    c;
  }
  assert a < c;
  assert a == c; // error
}

lemma Transitive(s: set<int>, t: set<int>, u: set<int>)
  requires s <= t
  requires t < u
  ensures s < u
{
  calc <= {
    s;
    t;
    < u;
  }
}

method Reachable(a: int) {
  calc < {
    a;
    == a + 0;
    a + 1;
  }
  assert false; // error
}
