class Cell { var x: int }
function F(c: Cell, xs: seq<int>): () ~> bool {
  () reads c => 0 in (map i | 0 <= i < |xs| :: c.x)
}
