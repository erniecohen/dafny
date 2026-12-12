class Cell { var x: int
  var n: nat }
ghost function RefBinder(c: Cell, xs: seq<Cell>): () ~> set<Cell> {
  () reads c => set d: Cell | d in xs && c.x > 0
}
ghost function GenericBinder<T>(c: Cell, xs: seq<T>): () ~> map<T, int> {
  () reads c => map t: T | t in xs :: c.x
}
function RefinedField(c: Cell, xs: seq<int>): () ~> set<int> {
  () reads c => set i | 0 <= i < |xs| :: c.n
}
