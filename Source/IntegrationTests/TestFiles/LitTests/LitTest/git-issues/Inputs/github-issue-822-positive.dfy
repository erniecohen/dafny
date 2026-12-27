// Statements added by a skeleton leave the inherited statements in place.
abstract module A {
  method One() returns (r: int)
    ensures r == 1
  {
    var x: int;
    x := 1;
    r := x;
  }
  method Labeled() returns (r: int)
    ensures r == 1
  {
    var x :| x == 0;
    label L:
    x := x + 1;
    r := x;
  }
}

module B refines A {
  method One() returns (r: int) {
    var x := 0;
    if case true => { }
    for i := 0 to 1 { }
    label M: assert x == 0;
  }
  // a label on its own matches the same inherited label, and only that
  method Labeled... {
    var x := 0;
    label K: assert x == 0;
    label L: assert x == 0;
  }
}

method Main() {
  var one := B.One();
  var labeled := B.Labeled();
  print one, " ", labeled, "\n";
}
