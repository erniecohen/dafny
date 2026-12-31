// RUN: %testDafnyForEachCompiler --compilers cs "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=datatype
// RUN: %translate cs --no-verify --type-system-refresh=true --general-newtypes=true --general-traits=datatype "%s" --output "%t.d/out" > "%t"
// RUN: %OutputCheck --file-to-check "%t.d/out.cs" "%S/Inputs/github-issue-1152.check"

// https://github.com/erniecohen/dafny/issues/1152: in C#, a comprehension over the keys of a map lists them without copying them into a
// set. The expected output, which depends on the order of the keys, is the output from before that change.

datatype P = P(a: int, b: int)
class Cell { const id: int  constructor (id: int) ensures this.id == id { this.id := id; } }
newtype Table = map<P, int>

// In C#, "P(a, b)" and "P(a - 1, b + 33)" have the same hash code
const colliding: map<P, int> := map[P(0, 99) := 0, P(3, 0) := 1, P(1, 66) := 2, P(2, 33) := 3, P(5, 5) := 4]
const reversed: map<P, int> := map[P(5, 5) := 4, P(2, 33) := 3, P(1, 66) := 2, P(3, 0) := 1, P(0, 99) := 0]

method Colliding(m: map<P, int>) {
  print set k | k in m :: k, "\n";
  print set k | k in m.Keys :: k, "\n";
  print set k | k in m && m[k] > 0 :: k.b, "\n";
  print map k | k in m :: k := m[k] + 1, "\n";
  print map k | k in m.Keys && k.a > 0 :: k := k.b, "\n";
  print m.Keys, " ", forall k | k in m :: m[k] < 5, " ", exists k :: k in m.Keys && m[k] == 9, "\n";
  if m != map[] {
    var some :| some in m;
    var more :| more in m.Keys;
    print some, " ", more, "\n";
  }
  var rest := m;
  while rest != map[] decreases |rest| {
    var k :| k in rest;
    print k, " ";
    rest := rest - {k};
  }
  print "\n";
}

function Keys<K(==), V>(m: map<K, V>): set<K> { set k | k in m }
function Same<K(==), V(==)>(m: map<K, V>): map<K, bool> { map k | k in m :: k := m[k] == m[k] }
predicate AllKeys<K, V>(m: map<K, V>, p: K -> bool) { forall k <- m :: p(k) }

method Null() {
  var c := new Cell(1);
  var m: map<Cell?, int> := map[c := 1, null := 2];
  print |set k | k in m|, " ", null in (set k | k in m), " ", (map k | k in m :: k := m[k])[null], "\n";
  print set k | k in m :: if k == null then 0 else k.id, " ", forall k | k in m :: k != null, "\n";
  var some :| some in m;  // "null" comes first
  print some == null, "\n";
  var only: map<Cell?, int> := map[null := 3];
  print Keys(only), " ", exists k | k in only :: k == null, "\n";
}

method Newtype(t: Table) {
  print set k | k in t :: k, " ", map k | k in t.Keys :: k := t[k], "\n";
}

method Main() {
  Colliding(colliding);
  Colliding(reversed);
  Colliding(reversed - {P(2, 33)} + map[P(2, 33) := 1]);
  Colliding(map[]);
  Null();
  print Keys(map[[1, 2] := 1, [] := 2, [2, 1] := 3]), " ", Same(map[{1, 2} := 1, {} := 2, {2, 1} := 3]), "\n";
  print Keys(map["a" := 1, "b" := 2]), " ", Keys(map[multiset{1, 1} := 1]), " ", Keys(map[map[1 := 2] := 1]), "\n";
  print AllKeys(map[3 := 1, 4 := 2], x => x > 3), " ", AllKeys(map['a' := 1], x => x == 'a'), "\n";
  Newtype(map[P(0, 33) := 1, P(1, 0) := 2]);
}
