class Cell { var x: int }
function Infinite(S: iset<Cell>, c: Cell): () ~> int {
  () requires c.x > 0 reads S => c.x
}
function Pure(h: bool -> set<Cell>, c: Cell): () ~> int {
  () requires c.x > 0 reads h, c => c.x
}
