include "git-issue-374-heap-decls.dfy"
class Cell { var x: int }
lemma Check(c: Cell) {
 var f: () ~> set<int> := () reads c => {c.x}+{};
 var g: () ~> set<int> := () reads c => {c.x};
 assert H.Arity0.Pointwise(f,g);
}
