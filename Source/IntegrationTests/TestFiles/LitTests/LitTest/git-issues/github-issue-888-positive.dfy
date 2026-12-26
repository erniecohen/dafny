// RUN: %run --type-system-refresh=false --general-traits=legacy --general-newtypes=false --allow-warnings "%s" > "%t"
// RUN: %run --allow-warnings "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// These comprehensions need no run-time check of a type argument or of a ghost constraint.

ghost predicate G(x: int) { x != 1 }
type S = x: int | G(x) witness 0
newtype N = x: int | G(x) witness 0
datatype Option<+T> = None | Some(value: T)
type SmallNats = s: set<nat> | |s| < 2
type Digit = x: int | 0 <= x < 10

trait Tr<T> extends object { const t: T }
class Cl<T> extends Tr<T> { constructor (t: T) { this.t := t; } }
class Other<T> extends Tr<T> { constructor (t: T) { this.t := t; } }

// The elements of the collection already have the type of the bound variable, whose constraint is ghost
method ModuleLevel(s: set<S>, n: set<N>, q: seq<S>, m: map<N, S>, b: multiset<S>) returns (r: set<S>, k: set<N>, c: bool)
  ensures r == s
  ensures k == n
{
  r := set x | x in s;
  k := set x | x in n;
  c := (forall x: S | x in q :: x < 100) && (exists x: N :: x in m) && (exists x: S :: x in b);
  var i := map x: N | x in m :: m[x];
  c := c && i == m;
  if s != {} {
    var x: S :| x in s;
    c := c && x in r;
  }
  if x: S :| x in s && s == {x} {
    var y := var y: S :| y in s; y;
    c := c && y == x;
  }
}

class Member {
  method M(s: set<S>, n: set<N>) returns (r: set<S>, k: set<N>)
    ensures r == s
    ensures k == n
  {
    r := set x | x in s;
    k := set x | x in n;
  }
}

iterator Iter(n: set<N>) yields (k: set<N>)
  yield ensures k == n
{
  k := set x | x in n;
  yield;
}

// The type arguments agree, or those of the collection are more specific
method Arguments(s: set<nat>, t: set<set<nat>>, o: Option<nat>, q: seq<Option<S>>) returns (r: bool)
  ensures r
{
  var a := exists x: set<nat> :: x == s;
  assert a by { assert s == s; }
  var b := exists x: set<int> :: x == s;
  assert b by { var x: set<int> := s; assert x == s; }
  var c := forall x: set<nat> | x <= s :: x <= s;
  var d := forall x: set<int> | x in t :: x in t;
  var e := exists x: Option<int> :: x == o;
  assert e by { var x: Option<int> := o; assert x == o; }
  var f := forall x: Option<S> | x in q :: x in q;
  r := a && b && c && d && e && f;
}

// The constraint of the subset type itself is tested at run time
method OwnConstraint(s: set<nat>, t: set<set<nat>>, i: set<int>) returns (r: set<int>, a: bool, b: set<Digit>)
  ensures b == set x | x in i && 0 <= x < 10
{
  r := set x: SmallNats | x in t :: |x|;
  a := exists x: SmallNats :: x == s;
  b := set x: Digit | x in i;
}

// The class is tested at run time, and its type arguments follow from those of the trait
method Classes(c: set<Tr<int>>) returns (r: set<int>) {
  r := set x: Cl<int> | x in c :: x.t;
}

method Main() {
  var r, k, c := ModuleLevel({4}, {5}, [6, 7], map[8 := 9], multiset{0});
  print r, " ", k, " ", c, "\n";
  var member := new Member;
  var r', k' := member.M({4}, {5});
  print r', " ", k', "\n";
  var iter := new Iter({5});
  var more := iter.MoveNext();
  if more {
    print iter.k, "\n";
  }
  var a := Arguments({1, 2}, {{1}, {}}, Some(3), [None, Some(4)]);
  print a, "\n";
  var x, y, z := OwnConstraint({1, 2}, {{}, {1, 2}}, {-1, 5, 10});
  print x, " ", y, " ", z, "\n";
  var c0 := new Cl<int>(20);
  var c1 := new Other<int>(21);
  var u := Classes({c0, c1});
  print u, "\n";
}
