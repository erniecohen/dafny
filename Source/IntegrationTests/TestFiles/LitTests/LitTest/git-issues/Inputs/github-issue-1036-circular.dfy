// A type that has a value only if its type argument has one was taken to give the datatype D a value, although D is that
// type argument. Such a D has no values, since each value contains a smaller one. Each lemma Bad proved false.

module Types {
  ghost function Get<X(00)>(): seq<X> { [var x: X :| true; x] }
  type One<X(00)> = s: seq<X> | |s| == 1 ghost witness Get<X>()
}

module Direct {
  import opened Types
  datatype D = A(s: One<D>)  // error: D may be empty
  lemma Empty(d: D) ensures false { Empty(d.s[0]); }
  lemma Bad() ensures false { var d: D :| true; Empty(d); }
}

module ThroughDatatype {
  import opened Types
  datatype E<X(00)> = E(s: One<X>)
  datatype D = A(e: E<D>)  // error: D may be empty
  lemma Empty(d: D) ensures false { Empty(d.e.s[0]); }
  lemma Bad() ensures false { var d: D :| true; Empty(d); }
}

// W keeps the promise of T, so D depends on the choice of a value for the opaque type.
module ThroughOpaque {
  module M {
    export Opaque provides T
    export reveals T
    type T(00)<X(00)> = X
  }
  module I {
    import M`Opaque
    datatype W<X(00)> = W(x: M.T<X>)
    datatype D = A(w: W<D>)  // error: D may be empty
  }
}

module Mutual {
  import opened Types
  datatype C = C(d: D)
  datatype D = A(s: One<C>)  // error: C may be empty
  lemma Empty(d: D) ensures false { Empty(d.s[0].d); }
  lemma Bad() ensures false { var d: D :| true; Empty(d); }
}
