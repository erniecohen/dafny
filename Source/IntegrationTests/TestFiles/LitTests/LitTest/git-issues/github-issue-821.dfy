// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %run "%s" >> "%t"
// RUN: %exits-with 4 %verify --consistent-obligation-checks "%s" >> "%t"
// RUN: %verify --allow-deprecation "%S/Inputs/github-issue-821-positive.dfy" >> "%t"
// RUN: %exits-with 4 %verify --legacy-unverified-refining-iterators "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/821): dafny verify did not verify an iterator
// that refines an inherited one, whatever its body, and the inherited ensures and yield ensures clauses
// were treated as proved even when the inherited iterator has no body, so Bad proved false.  A refining
// iterator is now verified like a refining method: its own code and its own clauses always, and the
// inherited postconditions when the body is new.  When the inherited iterator has a body, that body was
// verified with it, and the inherited postconditions are not checked again
// (Inputs/github-issue-821-positive.dfy).  The hidden --legacy-unverified-refining-iterators restores
// the old, unsound rule, under which only the control fails.

// The reproducer: the body does not establish the inherited ensures clause.
module Reproducer {
  abstract module A {
    iterator Gen()
      yield ensures false
      ensures false
  }
  module B refines A {
    iterator Gen... { } // error: the inherited ensures clause does not hold
    method Bad() ensures false {
      var it := new Gen();
      var more := it.MoveNext();
    }
  }
}

// The inherited yield ensures clause is checked at each new yield.
module YieldEnsures {
  abstract module A {
    iterator Gen() yields (x: int)
      yield ensures x == 1
  }
  module B refines A {
    iterator Gen... {
      yield 1;
      yield 0; // error: the inherited yield ensures clause does not hold
    }
  }
}

// The code and the clauses of the refining iterator are checked, whether or not the base has a body.
module OwnCode {
  abstract module A {
    iterator NoBody() yields (x: int)
    iterator WithBody() yields (x: int) { yield 1; }
    iterator YieldClause() yields (x: int) { yield 1; } // error: x == 2, which B adds
    iterator FinalClause() yields (x: int) { yield 1; } // error: |xs| == 2, which B adds
  }
  module B refines A {
    iterator NoBody... { assert false; } // error
    iterator WithBody... { ...; assert false; } // error
    iterator YieldClause...
      yield ensures x == 2
    iterator FinalClause...
      ensures |xs| == 2
  }
}

// The postconditions stay unchecked through a refinement that adds no body.
module Chain {
  abstract module A {
    iterator Gen() ensures false
  }
  abstract module B refines A {
    iterator Gen...
  }
  module C refines B {
    iterator Gen... { } // error: the inherited ensures clause does not hold
  }
}

// The control: the same body with the clause written on the iterator itself.
module Control {
  iterator Gen() ensures false { } // error
}
