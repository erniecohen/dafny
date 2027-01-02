// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

// {:autocontracts} requires a field Repr to be a finite set; these led to a crash

class {:autocontracts} InfiniteSet {
  ghost var Repr: iset<object?> // error: not a finite set
  ghost predicate Valid() { true }
  constructor () { }
}

class {:autocontracts} Sequence {
  ghost var Repr: seq<object?> // error: not a set
  ghost predicate Valid() { true }
  constructor () { }
}

type Small = s: set<object?> | |s| <= 10

class {:autocontracts} SubsetType { // fine
  ghost var Repr: Small
  ghost predicate Valid() { true }
  constructor () { }
}
