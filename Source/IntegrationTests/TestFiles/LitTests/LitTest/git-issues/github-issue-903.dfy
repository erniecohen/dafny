// RUN: %exits-with 4 %verify --allow-deprecation "%s" > "%t"
// RUN: %exits-with 4 %verify --allow-deprecation --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" >> "%t"
// RUN: %run --no-verify --allow-deprecation --target cs "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/903: a module could not refine a module that has a loop in an iterator.

module A {
  class C {
    var d: int
    constructor () {}
  }

  iterator Count(n: nat) yields (x: nat)
    yield ensures x < n
  {
    var i := 0;
    while i < n
      invariant i <= n
    {
      x := i;
      yield;
      i := i + 1;
    }
  }

  iterator Kinds(n: nat) yields (x: nat) {
    for i := 0 to n
      invariant |xs| == i
    {
      yield i;
    }
    var j := n;
    while
      invariant 0 <= j <= n && |xs| == n + n - j
      decreases j
    {
      case j > 0 =>
        yield j;
        j := j - 1;
    }
  }

  // A loop may go on forever if it yields. So the yield count comes first in what it decreases.
  iterator Forever() yields (x: nat) {
    var i := 0;
    while true
      decreases 0
    {
      yield i;
      i := i + 1;
      assert true;
    }
  }

  iterator Shrink() yields (x: int) {
    var c := new C();
    var i := 0;
    while i < 2
      invariant c in _new
      decreases 2 - i
    {
      yield 0;
      assert true;
      assert c in _new;
      i := i + 1;
    }
  }

  iterator ShrinkThenWrite() yields (x: int) {
    var c := new C();
    var i := 0;
    while i < 2
      decreases 2 - i
    {
      yield 0;
      assert true;
      c.d := 0;
      i := i + 1;
    }
  }
}

module Same refines A { }

module B refines A {
  iterator Count ... {
    ...;
    while ...
      invariant i == |xs|
    {
      ...;
    }
    assert |xs| >= n;
  }

  iterator Kinds ... {
    ...;
    assert |xs| == n + n;
  }

  iterator Forever ... {
    ...;
    while ...
      invariant i == |xs|
    {
      ...;
      assert ...;
    }
  }

  iterator Shrink ... {
    ...;
    while ... {
      ...;
      assert ...;
      _new := {};
      ...; // error: c in _new
      assert false;
    }
  }

  iterator ShrinkThenWrite ... {
    ...;
    while ... {
      ...;
      assert ...;
      _new := {};
      ...; // error: c.d
    }
  }
}

method Main()
  decreases *
{
  var iter := new Same.Count(3);
  var more := iter.MoveNext();
  while more
    invariant more ==> iter.Valid() && fresh(iter._new) && fresh(iter)
    decreases *
  {
    print iter.x, " ";
    more := iter.MoveNext();
  }
  print "done\n";
}
