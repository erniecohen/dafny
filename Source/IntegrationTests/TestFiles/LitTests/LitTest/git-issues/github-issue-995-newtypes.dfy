// RUN: %exits-with 4 %verify --type-system-refresh --general-traits=full --general-newtypes "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --type-system-refresh --general-traits=full --general-newtypes --legacy-newtype-trait-boxes "%s" > "%t.legacy"
// RUN: %diff "%s.legacy.expect" "%t.legacy"

// The counterpart of github-issue-995.dfy for newtypes. The box of a newtype value records the newtype, so 0 as D and
// 0 as E are different trait values. With --legacy-newtype-trait-boxes it does not, so they are equal.

trait T {}
newtype D extends T = int
newtype E extends T = int
newtype F extends T = int

const c: T := 5 as D
function Default(t: T := 5 as D): T { t }

method MakeD() returns (d: D) ensures d == 0 { d := 0; }
method MakeE() returns (e: E) ensures e == 0 { e := 0; }

lemma Constants() {
  assert c == 5 as D && c != 5 as E && Default() == 5 as D;
}
lemma WrongConstant() {
  assert c == 5 as E; // error
}
lemma WrongDefault() {
  assert Default() == 5 as E; // error
}

lemma SuchThat(d: D) {
  var t: T :| t == 0 as D;
  assert t is D && t != 0 as E;
  var x: D :| x as T == d as T;
  assert x == d;
}
lemma WrongSuchThat() {
  var t: T :| t == 0 as D && t is E; // error
}
lemma OtherNewtype(e: E) {
  var d: D :| d as T == e as T; // error
}

lemma Membership(d: D, e: E, f: F, t: T) {
  assert d in {t, d} && d in multiset{t, d};
  assert d !in {e, f} && d !in multiset{e, f};
  assert d as T in iset x: D | x == d;
  assert e as T !in iset x: D | true;
}
// These were provable, since the newtype values were compared as integers
lemma WrongSet(d: D, e: E, f: F)
  requires d == 0 && e == 0 && f == 0
{
  assert d in {e, f}; // error
}
lemma WrongMultiset(d: D, e: E, f: F)
  requires d == 0 && e == 0 && f == 0
{
  assert d in multiset{e, f}; // error
}
lemma WrongComprehension(e: E) {
  assert e as T in iset x: D | true; // error
}

lemma Collections(m: map<T, T>, s: multiset<T>) {
  assert m[0 as D := 1 as D][0 as D] == 1 as D;
  assert s[0 as D := 3][0 as D] == 3;
}
lemma WrongMap(m: map<T, T>) {
  var v := m[0 as D := 1 as D][0 as E]; // error
}
lemma WrongMultiplicity(s: multiset<T>) {
  assert s[0 as D := 3][0 as E] == 3; // error
}

method OutParameters(a: array<T>)
  requires a.Length > 1
  modifies a
{
  var t: T := MakeD();
  assert t == 0 as D;
  a[0], a[1] := t, t;
  a[0] := MakeD();
  a[1] := MakeE();
  assert a[0] == 0 as D && a[0] is D && a[0] != a[1];
}
// This was provable, since the values were stored without their newtypes
method WrongOutParameters(a: array<T>)
  requires a.Length > 1
  modifies a
{
  a[0] := MakeD();
  a[1] := MakeE();
  assert a[0] == a[1]; // error
}

// Issue 1007: this verified and then divided by zero, since a[0] == a[1] was provable
method MakeBoth() returns (d: D, e: E) ensures d == 0 && e == 0 { d, e := 0, 0; }
method DivisionByZero() {
  var z := 0;
  var a := new T[2](_ => 0 as D as T);
  a[0], a[1] := MakeBoth();
  if a[0] is D && !(a[1] is D) {
    print 1 / z; // error
  }
}
