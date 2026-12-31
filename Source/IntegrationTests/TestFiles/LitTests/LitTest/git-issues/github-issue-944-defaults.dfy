// RUN: %run --target cs --enforce-determinism --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %run --target rs --enforce-determinism --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The default value of a datatype

module P1 {
  datatype Box<T(0)> = Box(x: T, y: int) | Empty
  datatype Opt = None | Some(v: int)
  method RunAll() { var b := Box(Some(3), 0); print b, "\n"; }
}

module P2 {
  type Odd = x: int | x % 2 == 1 witness 7
  datatype Q = Q(t: Odd, u: int)
  const a: Q
  method RunAll() { assert a.t % 2 == 1; print a.t, "\n"; }
}

module P3 {
  type Odd = x: int | x % 2 == 1 witness 3
  newtype Small = x: int | 5 <= x < 100 witness 6
  newtype Zero = x: int | -5 <= x < 100
  datatype Opt<T> = None | Some(v: T)
  datatype Box<T> = Box(t: T, b: bool)
  datatype Two = A(o: Odd, s: Small) | B
  datatype Late = Rec(l: Late) | Base(b: Box<Odd>, z: Zero)
  datatype W = W(t: Odd, u: Odd)
  datatype Pair<A, B> = Pair(a: A, b: B)
  datatype Colls = Colls(s: seq<int>, m: map<int, bool>, t: set<int>, ms: multiset<int>, c: char, r: real, b: bv8)
  datatype Tup = Tup(p: (Odd, bool), 0: int)
  datatype Gh = Gh(ghost g: int, x: Odd, y: int)
  datatype Lst<T> = Cons(hd: T, tl: Lst<T>) | Nil
  class C { var x: int constructor() { x := 0; } }
  datatype Ref = Ref(c: C?, n: int)
  datatype En = E1 | E2
  class Z<T(0)> { static const d: T static const o: Opt<T> static const n: nat static const bo: Box<Odd> static const bt: Box<T> constructor() {} }
  const a: Two const b: Late const c: W const d: Pair<Odd, Small> const e: Colls const f: Tup const g: Gh const h: Lst<Odd>
  const i: Ref const j: En const k: Box<Box<Odd>> const l: Pair<bool, Box<Small>> const m: Box<Two> const n: (Two, Box<Odd>)
  method RunAll() {
    assert a.A? ==> a.o % 2 == 1;
    print Z<Two>.d, Z<Two>.o, Z<Two>.n, Z<Two>.bo, Z<Two>.bt, "\n";
    print Z<Box<bool>>.d, Z<Box<bool>>.o, Z<Box<bool>>.bt, "\n";
    print a, b, c, d, "\n"; print e, "\n"; print f, g, h, i, j, "\n"; print k, l, m, n, "\n";
  }
}

module P4 {
  datatype F = F(f: int -> int) | G
  datatype H = H(f: int --> int, n: int)
  datatype UseCo = UseCo(c: int -> int) | N(x: int)
  datatype P<!T> = P(f: T -> int, x: int)
  datatype Q<!T> = Q(x: int, ghost t: T, y: int)
  trait Tr {}
  datatype WithRef = WithRef(t: Tr?, a: array?<int>)
  const q: Q<int> const w: WithRef const n: int
  method RunAll() { print q, w, n, G, N(3), P((x: int) => x, 4).x, "\n"; }
}

method Main() {
  P1.RunAll();
  P2.RunAll();
  P3.RunAll();
  P4.RunAll();
}
