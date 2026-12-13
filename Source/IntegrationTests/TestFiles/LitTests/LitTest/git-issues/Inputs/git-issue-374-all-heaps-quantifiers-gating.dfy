class Cell { var x: int }
function F(c: Cell, xs: seq<int>): () ~> int {
  () requires (forall i | 0 <= i < |xs| :: xs[i] > c.x) reads c => c.x
}
