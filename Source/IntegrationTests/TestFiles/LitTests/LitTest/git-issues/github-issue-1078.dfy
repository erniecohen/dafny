// RUN: %testDafnyForEachCompiler "%s"

// The bound of a variable, or a condition on it, can be defined only where a condition before it holds that mentions a later
// variable. Compiled code evaluated it for the first variable without that condition, and crashed.

type Odd = x: int | 0 <= x < 50 && x % 2 == 1 witness 1

method Main() {
  // There is an odd number below 3, but not below 1, and then the bound 100 / (k - 1) is not defined.
  Comprehensions(3);
  Comprehensions(1);
  Quantifiers(3);
  Quantifiers(1);
  Statements(3);
  Statements(1);
  SuchThat();
  Collections([{1, 2}], [multiset{1, 1}], [[3, 3, 4]], [map[5 := 6]], [7]);
  Collections([], [], [], [], []);
  OneVariable([{1, 2}], map[0 := {3}], [4], 0);
  OneVariable([{1, 2}], map[0 := {3}], [4], 1);
  EarlyConditions([2]);
  EarlyConditions([]);
  Nested([[2]], 0);
  Nested([[]], 0);
  Nested([], 0);
}

method Comprehensions(k: int) {
  var s := set i: nat, j: Odd | j < k && i < 100 / (k - 1) :: (i, j);
  var m := map i: nat, j: Odd | j < k && i < 100 / (k - 1) :: (i, j) := i + j;
  // both ends can fail
  var b := set i: int, j: Odd | j < k && -10 / (k - 1) <= i < 10 / (k - 1) :: (i, j);
  // the condition for the bound of i enumerates j, whose bound has a condition itself
  var n := set i: nat, j: nat, o: Odd | o < k && j < 4 / (k - 1) && i < 4 / (k - 1) :: (i, j, o);
  print |s|, " ", |m|, " ", |b|, " ", |n|, "\n";
}

method Quantifiers(k: int) {
  var e := exists i: nat, j: Odd {:nowarn} :: j < k && i < 100 / (k - 1) && i + j == 50;
  var a := forall i: nat, j: Odd {:nowarn} :: j < k && i < 100 / (k - 1) ==> i + j < 50;
  print e, " ", a, "\n";
}

method Statements(k: int)
  requires k == 1 || k == 3
{
  var a := new int[50, 50]((_, _) => 0);
  forall i: nat, j: Odd | j < k && i < 100 / (k - 1) {
    a[i, j] := 1;
  }
  print a[0, 0], " ", a[49, 1], " ", a[49, 3], "\n";
  if i: nat, j: Odd {:nowarn} :| j < k && i < 100 / (k - 1) && i + j == 50 {
    print i, " ", j, "\n";
  } else {
    print "none\n";
  }
}

predicate SumIsTen(i: int, j: int, o: int) {
  i + j == 10 && o == 1
}

predicate Below(o: int, i: int) {
  o < i
}

// The search tries i == 0 first. There is no odd number below that, and the bound of j is not defined.
method SuchThat() {
  var one: Odd := 1;
  assert SumIsTen(2, 8, one);
  var i: int, j: int, o: Odd :| 0 <= i < 3 && Below(o, i) && 0 <= j < 100 / i && SumIsTen(i, j, o);
  print i, " ", j, " ", o, "\n";
  var t := var i: int, j: int, o: Odd :| 0 <= i < 3 && Below(o, i) && 0 <= j < 100 / i && SumIsTen(i, j, o); (i, j, o);
  print t, "\n";
}

method Collections(s: seq<set<int>>, u: seq<multiset<int>>, q: seq<seq<int>>, m: seq<map<int, int>>, e: seq<int>) {
  print |set x, o: Odd | o <= |s| && x in s[0] :: (x, o)|, " ";
  print |set x, o: Odd | o <= |s| && x <= s[0] :: (x, o)|, " ";
  print |set x, o: Odd | o <= |u| && x in u[0] :: (x, o)|, " ";
  print |set x, o: Odd | o <= |q| && x in q[0] :: (x, o)|, " ";
  print |set x, o: Odd | o <= |m| && x in m[0] :: (x, o)|, " ";
  print |set x, o: Odd | o <= |e| && x == e[0] :: (x, o)|, "\n";
}

// Quantifiers check the whole range only for given values, so also a condition without variables has to come first.
method OneVariable(s: seq<set<int>>, m: map<int, set<int>>, q: seq<int>, k: nat) {
  print exists x :: k < |s| && x in s[k] && x % 2 == 0, " ";
  print forall x :: k in m && x in m[k] ==> x == 4, " ";
  print exists x :: k < |q| && x == q[k] && x % 2 == 0, " ";
  print exists x {:nowarn} :: k < |q| && 0 <= x < q[k] && x == 3, "\n";
}

function Squares(q: seq<int>): seq<int>
  requires |q| < 100
{
  [0, 1, 4]
}

method EarlyConditions(q: seq<int>)
  requires |q| < 100
{
  // The last condition mentions only i, but it is defined only if there is a value for o.
  print |set i: int, o: Odd | 0 <= i < 3 && o <= |q| && q[0] % (i + 1) == 0 :: (i, o)|, " ";
  print |map i: int, o: Odd | 0 <= i < 3 && o <= |q| && q[0] % (i + 1) == 0 :: (i, o) := i|, " ";
  // The values of j are not known until j is enumerated, so the condition on i has to wait.
  print |set i: int, j: int | 0 <= i < 3 && j * j < |q| && 10 / |q| != i && j in Squares(q) :: (i, j)|, "\n";
}

// The condition for the bound of x starts with a part that does not mention y, and the values of y are defined only there.
method Nested(q: seq<seq<int>>, k: nat) {
  print exists x: int, y: int {:nowarn} :: k < |q| && y in q[k] && 0 <= x < 10 / |q[k]| && x == y, "\n";
}
