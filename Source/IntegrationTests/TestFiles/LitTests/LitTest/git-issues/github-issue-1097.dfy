// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// Valid() of an iterator reads the iterator, but as a function value it had the type () -> bool where the iterator had
// not been resolved yet, so that nothing was checked here with the legacy resolver.

method Main() {
  var i := new F();
  Use(i, i.Valid); // error: the value reads the iterator
  assert false;
}

lemma Use(i: F, f: () -> bool)
  requires f == i.Valid
  ensures false
{
  assert i in f.reads();
}

method Early(i: F) {
  ghost var f := i.Valid;
  assert i in f.reads();
  assert !f.requires(); // error
}

lemma General(i: F, f: () ~> bool)
  requires f == i.Valid
  ensures f.requires()
{
}

iterator F() { }
