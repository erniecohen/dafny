// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"
// RUN: %exits-with 4 %verify --type-system-refresh --general-traits=datatype --general-newtypes --allow-warnings --legacy-resolver-checks "%s" > "%t"
// RUN: %diff "%s.legacy.expect" "%t"

// The values of a default argument have the types of the call's type arguments, including their constraints.

type Pos = x: int | x > 0 witness 1
type Full<!T(!new)> = s: iset<T> | forall y: T :: y in s witness *

ghost predicate IsPos(y: int) { y > 0 }

ghost predicate Missing<T(!new)>(s: Full<T>, b: bool := exists y: T :: y !in s) { b }

lemma MissingLemma<T(!new)>(s: Full<T>, b: bool := exists y: T :: y !in s) returns (r: bool)
  ensures r == b
{
  r := b;
}

datatype Record<!T(!new)> = Record(ghost s: Full<T>, ghost b: bool := exists y: T :: y !in s)

class Cell<!T(!new)> {
  ghost const s: Full<T>
  ghost constructor (s: Full<T>) { this.s := s; }
  ghost predicate MissingHere(b: bool := exists y: T :: y !in s) { b }
}

lemma Positives() returns (si: iset<int>, s: Full<Pos>)
  ensures s == si && 0 !in si
{
  si := iset y: int | IsPos(y);
  s := si;
}

method FunctionCall() {
  ghost var si, s := Positives();
  ghost var r := Missing(s);
  assert !r;
  assert false; // error
}

method LemmaCall() {
  ghost var si, s := Positives();
  ghost var r := MissingLemma(s);
  assert !r;
  assert false; // error
}

method DatatypeConstructor() {
  ghost var si, s := Positives();
  ghost var r := Record(s).b;
  assert !r;
  assert false; // error
}

method Receiver() {
  ghost var si, s := Positives();
  ghost var c := new Cell<Pos>(s);
  ghost var r := c.MissingHere();
  assert !r;
  assert false; // error
}

// With "int" as the type argument, the default argument is about all integers.
method Unconstrained() {
  ghost var s: Full<int> := iset y: int | true;
  ghost var r := Missing(s);
  assert !r;
}
