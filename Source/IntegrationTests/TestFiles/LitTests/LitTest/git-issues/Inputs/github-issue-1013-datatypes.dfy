// A datatype has the fault of issue 1013 only through a newtype that is based on it: the trait value made from a D is not
// an N, although the value of the datatype is in N.  Each N must fail and each P must verify.
module Based {
  trait Tr {
    predicate IsN() { this is N }
    function F(): int requires this is N { 1 }
  }
  datatype D extends Tr = D(x: int)
  newtype N extends Tr = d: D | d.x < 9 witness D(0)
  method N1() { var d := D(3); var x := d.F(); }
  lemma N2() { var d := D(3); assert d.IsN(); }
  method P1() { var n := D(3) as N; assert n.IsN(); var x := n.F(); }
}

// Between datatypes, the type test distinguishes the values themselves.
module Plain {
  trait Tr {
    predicate IsD() { this is D }
    function F(): int requires this is D { 1 }
  }
  datatype D extends Tr = D(x: int)
  datatype E extends Tr = E(x: int)
  method N1() { var e := E(3); var x := e.F(); }
  lemma N2() { var e := E(3); assert e.IsD(); }
  method P1() { var d := D(3); assert d.IsD(); var x := d.F(); }
}
