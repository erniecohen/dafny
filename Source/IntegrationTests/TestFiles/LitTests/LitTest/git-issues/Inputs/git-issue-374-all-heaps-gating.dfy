class Cell { var x: int }
function Positive(n: int): bool { n > 0 }
function Source(c: Cell): () ~> int { () requires Positive(c.x) reads c => c.x }
