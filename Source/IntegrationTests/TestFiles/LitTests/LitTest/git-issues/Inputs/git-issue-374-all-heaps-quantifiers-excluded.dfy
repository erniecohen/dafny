class Cell { var x: int
  var n: nat }
ghost function RefBinder(c: Cell, xs: seq<Cell>): () ~> bool {
  () reads c => forall d: Cell | d in xs :: c.x > 0
}
ghost function GenericBinder<T>(c: Cell, xs: seq<T>): () ~> bool {
  () reads c => exists t: T | t in xs :: c.x > 0
}
function RefinedField(c: Cell, xs: seq<int>): () ~> bool {
  () reads c => forall i | 0 <= i < |xs| :: c.n >= 0
}
// Refined fields remain excluded inside comprehensions.
function Comprehension(c: Cell, xs: seq<int>): () ~> set<int> {
  () reads c => set i | 0 <= i < |xs| :: c.n + xs[i]
}
