class Cell { var x: int }
function F(c: Cell): () ~> int {
  () requires c.x > 0 reads [c] => c.x
}
