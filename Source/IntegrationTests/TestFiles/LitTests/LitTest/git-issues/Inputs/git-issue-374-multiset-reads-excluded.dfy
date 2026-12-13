class Cell { var x: int
  var n: nat
  var bag: multiset<Cell>
  var objects: seq<Cell> }
function RefinedField(c: Cell): () ~> int { () reads multiset{c} => c.n }
function ReferenceField(c: Cell): () ~> int { () reads c.bag => 0 }
function ConvertedField(c: Cell): () ~> int { () reads multiset(c.objects) => 0 }
ghost function Infinite(): iset<Cell> ~> int { (cs: iset<Cell>) reads cs => 0 }
