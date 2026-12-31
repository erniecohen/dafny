// Proves false under --legacy-unchecked-function-stores (https://github.com/erniecohen/dafny/issues/1000).
// The export set hides that T is a function type.

module M {
  export provides T, Wrap, Unwrap
  type T = object -> int
  function Wrap(f: object -> int): (t: T) ensures Unwrap(t) == f { f }
  function Unwrap(t: T): object -> int { t }
}
module N {
  import opened M
  class C {
    const t: T
    constructor (t: T) ensures this.t == t { this.t := t; }
  }
  function K(o: object): int { if o is C then Unwrap((o as C).t)(o) + 1 else 0 }
  method Main() ensures false {
    var c := new C(Wrap(K));
    assert Unwrap(c.t) == K;
    assert K(c) == Unwrap(c.t)(c) + 1;
    print "start\n";
    print K(c), "\n";
  }
}
