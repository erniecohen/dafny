// RUN: %exits-with 2 %verify --type-system-refresh --member-invariants "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/976 : a proof that the invariant of a type D uses must not learn the
// invariant from a value of D, wherever the proof is written.  Each module verified, although its Bad proves false.
// github-issue-976-controls.dfy has programs that are accepted.

module DecreasesClause {
  datatype D = D(f: int) {
    invariant P()
    ghost witness D(0)
  }
  ghost predicate P() ensures false decreases (L(); 0) { false }
  lemma L() ensures false { var d: D :| true; assert d == d; }                  // error
  method Bad() ensures false { L(); }
}

module DefaultValue {
  datatype D = D(f: int) {
    invariant P(3)
    ghost witness D(0)
  }
  ghost predicate P(x: int := (L(); 0)) ensures false { false }
  lemma L() ensures false { var d: D :| true; assert d == d; }                  // error
  method Bad() ensures false { L(); }
}

module ReadsClause {
  datatype D = D(f: int) {
    invariant P()
    ghost witness D(0)
  }
  ghost function G(): int reads (L(); {}) ensures false { 0 }
  ghost predicate P() ensures false { assert G() == 0; false }
  lemma L() ensures false { var d: D :| true; assert d == d; }                  // error
  method Bad() ensures false { L(); }
}

module WitnessOfSubsetType {
  datatype D = D(f: int) {
    invariant P()
    ghost witness D(0)
  }
  type S = x: int | false ghost witness (L(); 0)
  ghost predicate P() ensures false { M(); false }
  lemma M() ensures false { var s: S :| true; assert s == s; }
  lemma L() ensures false { var d: D :| true; assert d == d; }                  // error
  method Bad() ensures false { L(); }
}

module WitnessOfNewtype {
  datatype D = D(f: int) {
    invariant P()
    ghost witness D(0)
  }
  newtype S = x: int | false ghost witness (L(); 0)
  ghost predicate P() ensures false { M(); false }
  lemma M() ensures false { var s: S :| true; assert s == s; }
  lemma L() ensures false { var d: D :| true; assert d == d; }                  // error
  method Bad() ensures false { L(); }
}

module WitnessOfOtherDatatype {
  datatype D = D(f: int) {
    invariant P()
    ghost witness D(0)
  }
  datatype E = E(x: int) {
    invariant false
    ghost witness (L(); E(0))
  }
  ghost predicate P() ensures false { M(); false }
  lemma M() ensures false { var e: E :| true; assert e == e; }
  lemma L() ensures false { var d: D :| true; assert d == d; }                  // error
  method Bad() ensures false { L(); }
}

module TypeArgumentOfLemma {
  datatype D = D(f: int) {
    invariant P()
    ghost witness D(0)
  }
  type S = x: int | false ghost witness (L(); 0)
  lemma Choose<T(00)>() ensures exists t: T :: t == t { var t: T :| true; assert t == t; }
  ghost predicate P() ensures false { Choose<S>(); false }
  lemma L() ensures false { var d: D :| true; assert d == d; }                  // error
  method Bad() ensures false { L(); }
}

module TypeArgumentOfClass {
  datatype D = D(f: int) {
    invariant P()
    ghost witness D(0)
  }
  type S = x: int | false ghost witness (L(); 0)
  class K<T(00)> { static ghost const c: T }
  ghost predicate P() ensures false { var s := K<S>.c; assert s == s; false }
  lemma L() ensures false { var d: D :| true; assert d == d; }                  // error
  method Bad() ensures false { L(); }
}

module TypeArgumentOfFunction {
  datatype D = D(f: int) {
    invariant P()
    ghost witness D(0)
  }
  type S = x: int | false ghost witness (L(); 0)
  ghost function Pick<T(00)>(): T { var t: T :| true; t }
  ghost predicate P() ensures false { var s := Pick<S>(); assert s == s; false }
  lemma L() ensures false { var d: D :| true; assert d == d; }                  // error
  method Bad() ensures false { L(); }
}

module TypeOfConstant {
  datatype D = D(f: int) {
    invariant P()
    ghost witness D(0)
  }
  type S = x: int | false ghost witness (L(); 0)
  ghost const c: S
  ghost predicate P() ensures false { assert c == c; false }
  lemma L() ensures false { var d: D :| true; assert d == d; }                  // error
  method Bad() ensures false { L(); }
}

module HeaderOfNewtype {
  newtype N = x: int | Q(x) {
    invariant true
  }
  ghost predicate Q(x: int) ensures false { M(); false }
  lemma M() ensures false { var n: N :| true; assert n == n; }                  // error
  method Bad() ensures false { M(); }
}

module HeaderOfOtherNewtype {
  datatype D = D(f: int) {
    invariant P()
    ghost witness D(0)
  }
  newtype N = x: int | Q(x) {
    invariant true
    ghost witness 0
  }
  ghost predicate Q(x: int) ensures false { L(); false }
  ghost predicate P() ensures false { M(); false }
  lemma M() ensures false { var n: N :| true; assert n == n; }                  // error
  lemma L() ensures false { var d: D :| true; assert d == d; }                  // error
  method Bad() ensures false { L(); }
}
