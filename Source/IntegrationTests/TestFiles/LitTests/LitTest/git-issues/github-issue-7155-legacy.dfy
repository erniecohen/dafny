// RUN: %testDafnyForEachResolver "%s" -- --legacy-heap-assumptions

// The old rules accept this program, which is wrong

class Cell {
  constructor () { }
}

function Id(c: Cell): Cell
  reads {}
{
  c
}

method Static()
  ensures false
{
  var c := new Cell();
  var r := Id(c);
  assert old(allocated(c));
}
