// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --allow-warnings --error-limit:0

// A two-state function requires that each parameter that is not `new` is allocated in the previous state. Its value has
// that precondition too, so the value must not have a total arrow type. No postcondition `false` may be proved here.

class C {
  var x: int
  twostate predicate Instance(c: C) { true }
}

twostate predicate P(c: C) { true }
method Bad() ensures false {
  var c := new C;
  ghost var h := P;
  ghost var b := h(c);  // error
}

twostate lemma BadLemma(new c: C) ensures P.requires(c) {  // error: the postcondition is false for a new object
  ghost var h := P;
  assert h(c) || !h(c);  // error
}

method BadTotal() ensures false {
  var c := new C;
  ghost var h: C -> bool := P;  // error
  ghost var b := h(c);
}

method BadDirect() ensures false {
  var c := new C;
  ghost var b := (P)(c);  // error
}

ghost function Apply(h: C -> bool, c: C): bool { h(c) }
method BadArgument() ensures false {
  var c := new C;
  ghost var b := Apply(P, c);  // error
}

method BadInstance(d: C) ensures false {
  var c := new C;
  ghost var h := d.Instance;
  ghost var b := h(c);  // error
}

method BadReceiver() ensures false {
  var c := new C;
  ghost var h := c.Instance;  // error
}

// Only one of the parameters is `new`.
twostate predicate Mixed(new a: C, b: C) { true }
method BadMixed(d: C) ensures false {
  var c := new C;
  ghost var h := Mixed;
  ghost var b := h(c, d);
  b := h(d, c);  // error
}

// Other types that can hold references.
twostate predicate OnSet(s: set<C>) { true }
twostate predicate OnNullable(c: C?) { true }
datatype D = D(c: C)
twostate predicate OnDatatype(d: D) { true }
twostate predicate OnGeneric<T>(t: T) { true }
twostate predicate OnGeneralArrow(f: int ~> int) { true }
method BadTypes() {
  var c := new C;
  ghost var set_ := OnSet;
  ghost var nullable := OnNullable;
  ghost var datatype_ := OnDatatype;
  ghost var generic := OnGeneric<C>;
  ghost var b;
  if * { b := set_({c}); }  // error
  if * { b := nullable(c); }  // error
  if * { b := datatype_(D(c)); }  // error
  if * { b := generic(c); }  // error
}

method BadArrow() {
  ghost var h: (int ~> int) -> bool := OnGeneralArrow;  // error
}

// A `reads` clause already gave the value a general arrow type.
twostate predicate Reads(c: C) reads c { old(c.x) == c.x }
method BadReads() ensures false {
  var c := new C;
  ghost var h := Reads;
  ghost var b := h(c);  // error
}

module Vacuity {
  class C { }
  twostate predicate P(c: C) { true }
  method Old(c: C) ensures false {  // error
    var d := new C; ghost var h := P;
    ghost var b := h(c);
  }
}
