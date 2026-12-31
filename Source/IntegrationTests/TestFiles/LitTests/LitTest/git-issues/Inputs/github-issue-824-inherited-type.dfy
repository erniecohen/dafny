// A declaration without a type gets the inherited type, and its value must have that type.
abstract module A {
  method NonNeg() returns (r: int)
    ensures r >= 0
  {
    var x: nat :| true;
    r := x;
  }
}
module B refines A {
  method NonNeg... {
    var x := -1; // error: not a nat
  }
}
