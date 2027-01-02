// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// Each kind of expression in the specification of an extreme lemma is copied for its prefix lemma.

codatatype Stream<T> = Cons(head: T, tail: Stream<T>)
datatype Option<T> = None | Some(value: T)

greatest predicate Pos(s: Stream<int>) { s.head > 0 && Pos(s.tail) }

greatest predicate All<T(!new)>(p: T -> bool, s: Stream<T>) { p(s.head) && All(p, s.tail) }

ghost function Up(n: nat): Stream<int> { Cons(n + 1, Up(n + 1)) }

ghost function Repeat<T>(t: T): Stream<T> { Cons(t, Repeat(t)) }

ghost function Even<T>(s: Stream<T>): Stream<T> { Cons(s.head, Even(s.tail.tail)) }

greatest lemma UpPos(n: nat)
  ensures (Pos(Up(n)))
{
}

greatest lemma Generic<T(!new)>(p: T -> bool, t: T)
  requires p(t)
  ensures All(p, Repeat(t))
  ensures All<T>(s := Repeat<T>(t), p := p)
{
}

greatest lemma Equality<T>(t: T)
  ensures Even(Repeat(t)) == Repeat(t)
{
}

greatest lemma Bindings(n: nat, o: Option<nat>)
  ensures var m := n; Pos(Up(m))
  ensures match o case None => Pos(Up(n)) case Some(v) => Pos(Up(v))
{
  UpPos(n);
  if o.Some? {
    UpPos(o.value);
  }
}

greatest lemma Conditional(n: nat)
  ensures if n == 0 then Pos(Up(0)) else Pos(Up(n))
{
  UpPos(n);
}

greatest lemma Forms(n: nat, o: Option<nat>, w: bv8)
  ensures var (a, b) := (n, 1); a + b == n + 1 && Pos(Up(a))
  ensures (assert n >= 0 by { if * { assert true; } else { var z := 3; assert z == 3; } } Pos(Up(n)))
  ensures (calc { n; == n + 0; } Pos(Up(n)))
  ensures (forall i: nat ensures Up(i).head >= 0 { } Pos(Up(n)))
  ensures w.RotateLeft(1).RotateRight(1) == w.RotateLeft(1).RotateRight(1)
  ensures |map i | 0 <= i < 3 :: i * i| == |map i | 0 <= i < 3 :: i * i|
  ensures |set i {:trigger Up(i)} | 0 <= i < 3| <= |set i {:trigger Up(i)} | 0 <= i < 3|
  ensures seq(3, i => i)[1] == 1
  ensures !(n < 0) && (false ==> Pos(Up(n)))
  ensures var x: int :| x > n; x > n
  ensures (x => x > n)(n + 1)
  ensures [n, 2][0] == n && {n} == {n} && multiset([n])[n] == 1 && map[n := 1][n] == 1
  ensures o.Some? ==> o.(value := 3).value == 3
{
  UpPos(n);
}

least predicate Reach(x: int, y: int) { x == y || Reach(x + 1, y) }

least lemma ReachUp<T>(x: int, y: int, t: T)
  requires Reach(x, y) && (var o: Option<T> := Some(t); o.Some?)
  requires L: (Reach(x, y))
  ensures x <= y
{
  reveal L;
}

trait Tr<!X(!new)> extends object {
  ghost const P: X -> bool
  ghost var s: Stream<X>

  greatest predicate Here() reads this { All(P, s) }

  greatest lemma FromRepeat(x: X)
    requires P(x) && s == Repeat(x)
    ensures this.Here() && All(P, s)
    ensures unchanged(this) && old(s) == s
  {
    Generic(P, x);
  }
}

predicate Always<Y>(y: Y) { true }

class Cl extends Tr<int> {
  static greatest lemma Static<Y(!new)>(y: Y)
    ensures All(Always, Repeat(y))
  {
    Generic(Always, y);
  }
}

greatest lemma Wrong(n: nat)
  ensures Pos(Cons(0, Up(n))) // error
{
}

method Uses(n: nat) {
  UpPos(n);
  assert Pos(Up(n));
  Generic((x: int) => x > 3, 4);
  assert All((x: int) => x > 3, Repeat(4));
  Cl.Static(true);
  Equality(5);
  assert false; // error
}
