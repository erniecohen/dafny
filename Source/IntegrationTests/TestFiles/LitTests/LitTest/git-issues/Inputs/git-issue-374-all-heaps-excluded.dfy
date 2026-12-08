class Cell { var n: nat; var next: Cell? }
function Read(c: Cell): int reads c { c.n }
function Native(c: Cell): () ~> int { () requires c.n > 0 reads c => c.n }
function ReferenceCall(c: Cell): () ~> int { () requires Read(c) > 0 reads c => c.n }
function FieldReference(c: Cell): () ~> bool { () requires c.next != null reads c => c.next == c }
function Binder(c: Cell, cs: seq<Cell>): () ~> bool {
  () requires (forall d: Cell | d in cs :: d == c) reads c => true
}
function InfiniteFootprint(): iset<Cell> ~> int { (cs: iset<Cell>) reads cs => 0 }
// Refined fields remain excluded even when the frame is a finite sequence.
function SequenceFootprint(): seq<Cell> ~> int {
  (cs: seq<Cell>) reads cs => if |cs| == 0 then 0 else cs[0].n
}
