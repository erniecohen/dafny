// Replacements that keep what the clients know about the invariants.  See github-issue-979-invariants.dfy.

// The clients of an abstract type know nothing of its values, so its definition may have invariants.  A type of the
// replacement alone may have them, too, and a type of the replaced module may have a different compiled witness.
replaceable module A {
  type T(!new)
  function Get(t: T): int ensures Get(t) > 0
  method Make() returns (t: T)
  datatype D = D(f: int) { invariant f > 0 witness D(1) function Twice(): int { 2 * f } }
}
module B replaces A {
  datatype Own = Own(x: int) { invariant x > 0 witness Own(1) }
  datatype T = T(x: int) { invariant x > 0 witness T(1) }
  function Get(t: T): int { t.x }
  method Make() returns (t: T) { t := T(5); }
  datatype D ... { witness D(2) lemma Positive() ensures Twice() > 0 { } }
}
module C { import A
  method M() {
    var t := A.Make();
    var d := A.D(3);
    print 10 / A.Get(t), " ", d.Twice(), "\n";
  }
}
method Main() { C.M(); }
