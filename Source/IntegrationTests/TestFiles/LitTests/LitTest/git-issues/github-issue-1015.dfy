// RUN: %exits-with 2 %verify "%s" > "%t"
// RUN: %exits-with 2 %verify --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %exits-with 2 %verify --type-system-refresh --general-traits=datatype --general-newtypes "%s" >> "%t"
// RUN: %verify --allow-warnings --legacy-type-argument-dependencies "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/1015): the constraint and the witness of a type may not
// depend on the type itself.  The dependencies did not include the types that a declaration mentions only as type
// arguments, so each module here proved false, as it still does with the hidden option.

module Generic {
  function Id<X>(x: X): X { x }
  ghost predicate Any<X(!new)>() { exists x: X :: Id(x) == x }
  lemma NonEmpty<X(00)>()
    ensures exists x: X :: Id(x) == x
  { var x: X :| true; assert Id(x) == x; }
  class Class<X(00)> {
    static lemma NonEmpty()
      ensures exists x: X :: Id(x) == x
    { var x: X :| true; assert Id(x) == x; }
  }
  datatype Data<X(00)> = Data {
    lemma NonEmpty()
      ensures exists x: X :: Id(x) == x
    { var x: X :| true; assert Id(x) == x; }
  }
  ghost predicate AnyOf<X(!new)>(t: Token<X>) { Any<X>() }
  datatype Token<X(!new)> = Token
  class Constant<X(!new)> {
    static ghost const any: bool := exists x: X :: Id(x) == x
  }
}

module WitnessLemma {
  import opened Generic
  type S = x: int | x > 5 && x < 5 ghost witness W()  // error
  ghost function W(): int
    ensures W() > 5 && W() < 5
  { NonEmpty<S>(); 0 }
  lemma False() ensures false { var s: S :| true; }
}

module WitnessNewtype {
  import opened Generic
  newtype S = x: int | x > 5 && x < 5 ghost witness W()  // error
  ghost function W(): int
    ensures W() > 5 && W() < 5
  { NonEmpty<S>(); 0 }
  lemma False() ensures false { var s: S :| true; }
}

module WitnessStaticMember {
  import opened Generic
  type S = x: int | x > 5 && x < 5 ghost witness W()  // error
  ghost function W(): int
    ensures W() > 5 && W() < 5
  { Class<S>.NonEmpty(); 0 }
  lemma False() ensures false { var s: S :| true; }
}

module WitnessInstanceMember {
  import opened Generic
  type S = x: int | x > 5 && x < 5 ghost witness W()  // error
  ghost function W(): int
    ensures W() > 5 && W() < 5
  { Data<S>.Data.NonEmpty(); 0 }
  lemma False() ensures false { var s: S :| true; }
}

module ConstraintFunction {
  import opened Generic
  type S = x: int | P(x) witness *  // error
  ghost predicate P(x: int) { !Any<S>() }
  lemma False() ensures false {
    if Any<S>() { var s: S :| Id(s) == s; assert P(3); } else { assert P(3); var s: S := 3; assert Id(s) == s; }
  }
}

module ConstraintConstant {
  import opened Generic
  type S = x: int | P(x) witness *  // error
  ghost predicate P(x: int) { !Constant<S>.any }
  lemma False() ensures false {
    if Constant<S>.any { var s: S :| Id(s) == s; assert P(3); } else { assert P(3); var s: S := 3; assert Id(s) == s; }
  }
}

module ConstraintComponent {
  import opened Generic
  type S = x: int | P(x) witness *  // error
  ghost predicate P(x: int) { !Any<(S, int)>() }
  lemma False() ensures false {
    if Any<(S, int)>() {
      var p: (S, int) :| Id(p) == p; var s: S := p.0; assert P(3);
    } else {
      assert P(3); var s: S := 3; assert Id((s, 1)) == (s, 1);
    }
  }
}

module ConstraintInferred {
  import opened Generic
  type S = x: int | P(x) witness *  // error
  ghost predicate P(x: int) { !AnyOf(Token<S>.Token) }
  lemma False() ensures false {
    if Any<S>() { var s: S :| Id(s) == s; assert P(3); } else { assert P(3); var s: S := 3; assert Id(s) == s; }
  }
}
