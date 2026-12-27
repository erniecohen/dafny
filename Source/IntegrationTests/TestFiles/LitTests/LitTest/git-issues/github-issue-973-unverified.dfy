// NONUNIFORM: The verifier does not support the program, so it is run with --no-verify
// RUN: %run --no-verify --target cs --type-system-refresh --general-traits=full --general-newtypes "%s" > "%t"
// RUN: %run --no-verify --target java --type-system-refresh --general-traits=full --general-newtypes "%s" >> "%t"
// RUN: %run --no-verify --target js --type-system-refresh --general-traits=full --general-newtypes "%s" >> "%t"
// RUN: %run --no-verify --target go --type-system-refresh --general-traits=full --general-newtypes "%s" >> "%t"
// RUN: %run --no-verify --target py --type-system-refresh --general-traits=full --general-newtypes "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// More conversions between a newtype and a trait that it extends. The verifier does not support these yet: it reports an internal error,
// because it generates ill-typed Boogie code for them. So, this test only compiles and runs them; see github-issue-973.dfy for the others.
// https://github.com/erniecohen/dafny/issues/973

trait Tr {
  function f(): int
}
newtype A extends Tr = x: int | 0 <= x < 100 {
  function f(): int { 1000 + this as int }
}
newtype Big extends Tr = int {
  function f(): int { this as int }
}
method Branches(b: bool, a: A, g: Big, t: Tr) {
  var x: Tr := if b then a else t;
  var y: Tr := if b then g else a;
  var z: Tr := match b { case true => a case false => g };
  var w: Tr := var q := a; q;
  print x.f(), " ", y.f(), " ", z.f(), " ", w.f(), "\n";
  var m: map<int, Tr> := map[1 := a, 2 := g, 3 := t];
  print m[1].f(), " ", m[2].f(), " ", m[3].f(), "\n";
  var m2 := m[1 := g][2 := a];
  var s: seq<Tr> := [a, g, t][0 := g];
  print m2[1].f(), " ", m2[2].f(), " ", s[0].f(), " ", s[1].f(), "\n";
  var c: seq<Tr> := seq(3, i => a);
  var dom := {0, 1, 2};
  var d: map<int, Tr> := map i | i in dom :: a;
  print c[2].f(), " ", d[1].f(), "\n";
}
method OutA(a: A) returns (t: A, s: seq<A>) { t := a; s := [a]; }
method Two<T extends Tr>(x: T) returns (r: T, s: seq<T>, k: int) { r, s, k := x, [x, x], 3; }

method UpDown<T extends Tr>(s: seq<Tr>, w: T) returns (r: seq<T>)
  requires s is seq<T>
{
  r := s as seq<T>;
}

const k: A := 5
const c: Tr := k
const s: seq<Tr> := [k]

class C {
  const d: Tr := k
  const e: seq<Tr>
  constructor() { e := [k]; }
}

datatype D = D(t: Tr) {
  const g: Tr := k
}

method Main() {
  var a: A := 5; var g: Big := 6;
  Branches(true, a, g, g);
  Branches(false, a, g, a);
  var t: Tr, ts: seq<Tr> := OutA(a);
  print t.f(), " ", ts[0].f(), "\n";
  var x: Tr, xs: seq<Tr>, n := Two<A>(a);
  print x.f(), " ", xs[1].f(), " ", n, "\n";
  x, xs, n := Two<Tr>(g);
  print x.f(), " ", xs[1].f(), " ", n, "\n";
  print c.f(), " ", s[0].f(), "\n";
  var up := UpDown<Tr>([a, g], a);
  print up[0].f(), " ", up[1].f(), "\n";
  var o := new C();
  print o.d.f(), " ", o.e[0].f(), " ", D(k).g.f(), " ", D(k).t.f(), "\n";
}
