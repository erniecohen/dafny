// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"
// RUN: %verify --type-system-refresh --general-traits=datatype --general-newtypes --allow-warnings --legacy-resolver-checks "%s" > "%t"
// RUN: %diff "%s.legacy.expect" "%t"

// The checks of the body of an abstemious function don't find every way to destruct a parameter. So a recursive call
// in the argument of an abstemious function may be destructed indefinitely, unless the call is co-recursive.

codatatype Tree = Node(b: bool, left: Tree, right: Tree) {
  const deep: bool := right.left.b
}
ghost predicate Deep(t: Tree) { t.right.left.b }

ghost function Leaves(): Tree { Node(false, Leaves(), Leaves()) }

ghost function {:abstemious} ByCall(t: Tree): Tree { Node(!Deep(t), t, t) }
ghost function {:abstemious} ByMember(t: Tree): Tree { Node(!t.deep, t, t) }
ghost function {:abstemious} ByMapEquality(t: Tree): Tree { Node(map[0 := t] != map[0 := Leaves()], t, t) }
ghost function {:abstemious} Good(t: Tree): Tree { Node(!t.b, t, t) }

ghost function G1(n: nat): Tree decreases n, 0 {
  Node(n == 1, if n > 0 then ByCall(H1(n - 1)) else Leaves(), G1(n + 1)) // error
}
ghost function H1(n: nat): Tree ensures true decreases n, 1 { G1(n) }

ghost function G2(n: nat): Tree decreases n, 0 {
  Node(n == 1, if n > 0 then ByMember(H2(n - 1)) else Leaves(), G2(n + 1)) // error
}
ghost function H2(n: nat): Tree ensures true decreases n, 1 { G2(n) }

ghost function G3(n: nat): Tree decreases n, 0 {
  Node(n == 1, if n > 0 then ByMapEquality(H3(n - 1)) else Leaves(), G3(n + 1)) // error
}
ghost function H3(n: nat): Tree ensures true decreases n, 1 { G3(n) }

lemma False()
  ensures false
{
  var s := G1(0);
  var t := G1(1);
  assert H1(0) == s;
  assert s.right == t;
  assert t.left == ByCall(s);
}

// An abstemious function can still be applied to the result of a recursive function of another cluster, and to that of a
// recursive call if no call of the cluster is co-recursive.

ghost function Alternate(b: bool): Tree { Node(b, Alternate(!b), Good(Leaves())) }

ghost function Terminating(n: nat): Tree {
  if n == 0 then Leaves() else Good(Terminating(n - 1))
}
