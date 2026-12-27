// RUN: %run --target js "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The type arguments of a constant (https://github.com/erniecohen/dafny/issues/967) are the same type inside and outside of
// a replaceable module, also if its abstract types are replaced by other types. This runs only on JavaScript, because most of
// the other compilers do not find the target type of such an abstract type.

module Library {
  class Lib<T(0)> {
    static const k: array<T>
  }
}

replaceable module Replaceable {
  import opened Library
  type A(0)
  type B(0)
  method Get() returns (a: array<A>, b: array<seq<B>>)
    ensures a == Lib<A>.k && b == Lib<seq<B>>.k
}

module Replacement replaces Replaceable {
  datatype A = A1(x: int) | A2
  type B = map<int, bool>
  method Get() returns (a: array<A>, b: array<seq<B>>) {
    a, b := Lib<A>.k, Lib<seq<B>>.k;
  }
}

module Client {
  import opened Library
  import Replaceable
  method Test() {
    var a, b := Replaceable.Get();
    print "datatype: ", a == Lib<Replaceable.A>.k, "\n";
    print "synonym: ", b == Lib<seq<Replaceable.B>>.k, "\n";
  }
}

method Main() {
  Client.Test();
}
