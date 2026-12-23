class Cell { var x: int
  var n: nat
  var objects: iset<Cell> }
// A heap-reading function frame: its footprint depends on the callee's heap.
function HeapFrame(g: int ~> set<Cell>): () ~> int { () reads g => 0 }
// An iset frame read from a reference-bearing field.
function FieldFrame(c: Cell): () ~> int { () reads c.objects => 0 }
// An iset frame with an unsupported child.
function Refined(c: Cell): iset<Cell> ~> int { (cs: iset<Cell>) reads cs, c => c.n }
