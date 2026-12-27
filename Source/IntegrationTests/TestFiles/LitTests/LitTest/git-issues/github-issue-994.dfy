// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --legacy-unchecked-refined-auto-req "%s" >> "%t"
// RUN: %exits-with 4 %verify --refinement-extends "%S/Inputs/github-issue-994-replaces.dfy" >> "%t"
// RUN: %exits-with 2 %verify --refinement-extends --legacy-unchecked-refined-auto-req "%S/Inputs/github-issue-994-replaces.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/994): in a refining module, {:autoReq} added a precondition to
// a function of the refined module, and the inherited code that calls the function was not checked against it.  Now such
// a function keeps its precondition, and the body that the refining module gives it is checked against that.  With the
// legacy option, only new code is checked against the added precondition: the call in Chain3 is an error instead.

abstract module A {
  function Div(x: int): int requires x != 0 { 10 / x }
  function {:autoReq} f(x: int): int
  method M() returns (r: int) { r := f(0); }
}
module B refines A {
  function {:autoReq} f(x: int): int { Div(x) } // error
}

// A chain of refinements, where the attribute comes with the body, and the refined module calls f in a function
// whose own precondition is inferred.
abstract module Chain0 {
  function Div(x: int): int requires x != 0 { 10 / x }
  function f(x: int): int
  function {:autoReq} g(x: int): int { f(x) }
  method M() returns (r: int) { r := g(0); }
}
abstract module Chain1 refines Chain0 {
  method N() returns (r: int) { r := f(0); }
}
module Chain2 refines Chain1 {
  function {:autoReq} f(x: int): int { Div(x) } // error
}
module Chain3 refines Chain2 {
  method P() returns (r: int) { r := f(0) + g(0); }
}
module {:autoReq} WholeModule refines Chain0 {
  function f(x: int): int { Div(x) } // error
}

// The precondition reaches f through a new function, for which it is still inferred.
module Transitive refines Chain0 {
  function {:autoReq} h(x: int): int { Div(x) }
  function {:autoReq} f(x: int): int { h(x) } // error
}

// The refined module has a precondition, but a weaker one.
abstract module Weaker0 {
  function Div(x: int): int requires x != 0 { 10 / x }
  function {:autoReq} f(x: int, y: int): int requires x != 0
  method M() returns (r: int) { r := f(1, 0); }
}
module Weaker1 refines Weaker0 {
  function {:autoReq} f(x: int, y: int): int { Div(x) + Div(y) } // error: y
}

// The precondition of the refined module is itself inferred, from a predicate that gets its body later.
abstract module Pre0 {
  function Div(x: int): int requires x != 0 { 10 / x }
  predicate {:autoReq} p(x: int)
  function {:autoReq} f(x: int): int requires p(x)
  lemma L() ensures p(0) == p(0) { }
}
module Pre1 refines Pre0 {
  predicate {:autoReq} p(x: int) { Div(x) == 10 } // error
}

// Members of types.
abstract module Types0 {
  function Div(x: int): int requires x != 0 { 10 / x }
  trait T { function f(x: int): int method M() returns (r: int) { r := f(0); } }
  class C { function f(x: int): int method M() returns (r: int) { r := f(0); } }
  datatype D = D { function f(x: int): int method M() returns (r: int) { r := f(0); } }
  type Y { function f(x: int): int }
  method M(y: Y) returns (r: int) { r := y.f(0); }
}
module Types1 refines Types0 {
  trait T ... { function {:autoReq} f(x: int): int { Div(x) } } // error
  class C ... { function {:autoReq} f(x: int): int { Div(x) } } // error
  datatype D ... { function {:autoReq} f(x: int): int { Div(x) } } // error
  datatype Y = Y { function {:autoReq} f(x: int): int { Div(x) } } // error
}

// Other kinds of functions.
abstract module Kinds0 {
  function Div(x: int): int requires x != 0 { 10 / x }
  function {:autoReq} f(x: int): int
  twostate function {:autoReq} t(x: int): int
  twostate predicate {:autoReq} tp(x: int)
  least predicate {:autoReq} lp(x: int)
}
module Kinds1 refines Kinds0 {
  function {:autoReq} f(x: int): int {
    Div(x) // error
  } by method {
    return Div(x); // error
  }
  twostate function {:autoReq} t(x: int): int { Div(x) } // error
  twostate predicate {:autoReq} tp(x: int) { Div(x) == 1 } // error
  least predicate {:autoReq} lp(x: int) { Div(x) == 1 } // error
}

// The caller is an inherited specification or constant, or is in a module that imports the refined one abstractly.
abstract module Specs0 {
  function Div(x: int): int requires x != 0 { 10 / x }
  function {:autoReq} f(x: int): int
  const c: int := f(0)
  method M() requires f(0) == f(0) ensures f(0) == c { }
}
module Specs1 refines Specs0 {
  function {:autoReq} f(x: int): int { Div(x) } // error
}
abstract module Importer0 {
  import X : Specs0
  method M() returns (r: int) { r := X.f(0); }
}
module Importer1 refines Importer0 {
  import X = Specs1
}

// Control: a precondition inferred in the refined module still holds in the refining module, also when the refining
// module makes the function recursive.
abstract module Recursive0 {
  function h(x: int): int requires x > 0 decreases x
  function {:autoReq} f(x: int): int decreases x + 1 { h(x) }
}
module Recursive1 refines Recursive0 {
  function h(x: int): int { if x > 5 then f(x - 2) else 1 }
  method N() returns (r: int) { r := f(0); } // error
}

// Control: nothing here proves false.
module Vacuity refines Weaker0 {
  function {:autoReq} f(x: int, y: int): int { Div(x) }
  lemma False(x: int, y: int) requires x != 0 {
    var _ := f(x, y);
    assert false; // error
  }
}
