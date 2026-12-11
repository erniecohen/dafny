include "git-issue-374-heap-decls.dfy"
class Cell { var x: int }
lemma Check(c: Cell) {
 var f: () ~> seq<int> := () reads c => (if c.x == 0 then [0] else [1])+[];
 var g: () ~> seq<int> := () reads c => if c.x == 0 then [0] else [1];
 assert H.Arity0.Pointwise(f,g);
 var a: () ~> multiset<int> := () reads c => multiset{c.x,c.x+1};
 var b: () ~> multiset<int> := () reads c => multiset{c.x+1,c.x};
 assert H.Arity0.Pointwise(a,b);
}
