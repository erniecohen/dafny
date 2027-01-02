// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"
// RUN: %verify --type-system-refresh --general-traits=datatype --general-newtypes --allow-warnings --legacy-resolver-checks "%s" > "%t"
// RUN: %diff "%s.legacy.expect" "%t"

// An override of an abstemious function need not be abstemious. So a recursive call in the argument of an abstemious
// function may be destructed indefinitely, unless the call is co-recursive.

codatatype Tree = Node(b: bool, left: Tree, right: Tree)

ghost function Leaves(): Tree { Node(false, Leaves(), Leaves()) }

trait T extends object {
  ghost function {:abstemious} F(t: Tree): Tree
}

class C extends T {
  ghost function F(t: Tree): Tree { Node(!t.right.left.b, t, t) }
}

ghost function G(o: T, n: nat): Tree decreases n, 0 {
  Node(n == 1, if n > 0 then o.F(H(o, n - 1)) else Leaves(), G(o, n + 1)) // error
}

ghost function H(o: T, n: nat): Tree
  ensures true
  decreases n, 1
{
  G(o, n)
}

lemma False(c: C)
  ensures false
{
  var s := G(c, 0);
  var t := G(c, 1);
  assert H(c, 0) == s;
  assert s.right == t;
  assert t.left == c.F(s);
}
