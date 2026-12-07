class Cell { var n: nat; var next: Cell? }
function Read(c: Cell): int reads c { c.n }
function Native(c: Cell): () ~> int { () requires c.n > 0 reads c => c.n }
function ReferenceCall(c: Cell): () ~> int { () requires Read(c) > 0 reads c => c.n }
function FieldReference(c: Cell): () ~> bool { () requires c.next != null reads c => c.next == c }
function Binder(c: Cell): () ~> bool { () requires (forall i: int :: i == i) reads c => true }
function InfiniteFootprint(): iset<Cell> ~> int { (cs: iset<Cell>) reads cs => 0 }
function SequenceFootprint(): seq<Cell> ~> int { (cs: seq<Cell>) reads cs => 0 }
