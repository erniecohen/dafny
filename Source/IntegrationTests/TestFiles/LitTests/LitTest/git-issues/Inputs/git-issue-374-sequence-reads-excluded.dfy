class Cell { var x: int
  var n: nat
  var objects: seq<Cell> }
function Refined(): seq<Cell> ~> int {
  (cs: seq<Cell>) requires |cs| > 0 reads cs => cs[0].n
}
function ReferenceField(c: Cell): () ~> int {
  () reads c.objects => 0
}
ghost function Infinite(): iset<Cell> ~> int { (cs: iset<Cell>) reads cs => 0 }
