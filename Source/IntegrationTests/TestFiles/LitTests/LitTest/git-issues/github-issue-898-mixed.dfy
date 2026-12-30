// RUN: %verify --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %run --no-verify --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --target cs --output "%t.cs/out" "%s" >> "%t"
// RUN: %run --no-verify --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --target py --output "%t.py/out" "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

newtype u8 = x: int | 0 <= x < 256
newtype i64 = x: int | -0x8000_0000_0000_0000 <= x < 0x8000_0000_0000_0000
datatype Opt<T> = None | Some(v: T)
datatype Tree<T> = Leaf | Node(l: Tree<T>, v: T, r: Tree<T>)
function Id<T>(x: T): T { x }
method Show(s: seq<i64>, o: Opt<i64>) { print s, " ", o, "\n"; }
method Main() {
  var m := multiset{1, 1, 2};
  var s: seq<i64> := [m[1], m[2], m[7]];
  Show([m[1]] + s, Some(m[1]));
  var o: Opt<i64> := if |s| > 2 then Some(m[1]) else None;
  var t: Tree<i64> := Node(Leaf, m[1], Node(Leaf, m[2], Leaf));
  print o, " ", t, " ", t == Node(Leaf, 2, Node(Leaf, 1, Leaf)), "\n";
  var ss: set<seq<u8>> := {[m[1]], [m[2]]};
  print [2 as u8] in ss, " ", |ss|, "\n";
  var mm: map<i64, seq<i64>> := map[m[1] := [m[2]]];
  print mm, " ", 2 in mm, "\n";
  var f: int -> i64 := x => m[x];
  var q: seq<i64> := seq(3, i => m[i]); print f(1), " ", q == [0 as i64, 2, 1], "\n";
  var ms: multiset<i64> := multiset{m[1], m[1], m[2]};
  print ms[2], " ", ms[1], " ", ms == multiset{2 as i64, 2, 1}, "\n";
  var a := new i64[3](i => m[i]);
  print a[..], "\n";
  var p: (i64, seq<i64>) := (m[1], [m[1], m[2]]);
  print p, " ", Id<seq<i64>>([m[1]]), "\n";
  var x: i64 :| x == m[1];
  assert x == 2;
  print x, "\n";
}
