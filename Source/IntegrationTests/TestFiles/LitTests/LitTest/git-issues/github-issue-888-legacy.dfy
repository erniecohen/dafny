// RUN: %run --type-system-refresh=false --general-traits=legacy --general-newtypes=false --allow-warnings --legacy-unchecked-type-arguments "%s" > "%t"
// RUN: %run --allow-warnings --legacy-unchecked-type-arguments --type-system-refresh "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// The legacy option restores the unsound rule: each assertion is proved, and the printed value contradicts it.

datatype Option<+T> = None | Some(value: T)

method Exact(q: seq<int>) returns (r: bool)
  requires q == [-1]
  ensures !r
{
  r := exists x: seq<nat> :: x == q;
  assert !r by {
    if r {
      var x: seq<nat> :| x == q;
      assert x[0] == -1;
    }
  }
}

method Subsets(s: set<int>) returns (r: bool)
  requires s == {-1}
  ensures r
{
  r := forall x: set<nat> | x <= s :: x == {};
  assert r by {
    forall x: set<nat> | x <= s ensures x == {} {
      if y: nat :| y in x {
        assert y in s;
      }
    }
  }
}

method Collections(t: set<Option<int>>) returns (r: bool)
  requires t == {Some(-1)}
  ensures !r
{
  r := exists x: Option<nat> :: x in t;
  assert !r by {
    if r {
      var x: Option<nat> :| x in t;
      assert x.value == -1;
    }
  }
}

method SuchThat(t: set<seq<int>>) returns (r: seq<nat>)
  requires t == {[5], [-1]}
  ensures r == [5]
{
  assert [5] in t;
  var s: seq<nat> :| s in t && |s| == 1 && s != [6];
  assert s[0] >= 0;
  r := s;
}

method Main() {
  var r := Exact([-1]);
  print r, "\n"; // proved to be false
  r := Subsets({-1});
  print r, "\n"; // proved to be true
  r := Collections({Some(-1)});
  print r, "\n"; // proved to be false
  var s := SuchThat({[5], [-1]});
  print s == [5] || s == [-1], "\n"; // proved to be [5], but the program picks either
}
