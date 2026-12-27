// RUN: %exits-with 2 %resolve "%s" > "%t"
// RUN: %exits-with 0 %verify --legacy-unchecked-function-stores "%S/Inputs/github-issue-1000-constant.dfy" >> "%t"
// RUN: %exits-with 2 %resolve "%S/Inputs/github-issue-1000-constant.dfy" >> "%t"
// RUN: %exits-with 0 %verify --legacy-unchecked-function-stores "%S/Inputs/github-issue-1000-memory.dfy" >> "%t"
// RUN: %exits-with 2 %resolve "%S/Inputs/github-issue-1000-memory.dfy" >> "%t"
// RUN: %exits-with 0 %verify --legacy-unchecked-function-stores "%S/Inputs/github-issue-1000-replaceable.dfy" >> "%t"
// RUN: %exits-with 2 %resolve "%S/Inputs/github-issue-1000-replaceable.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/1000): the checks that keep a function out of a
// place where it can reach itself saw only what the module sees.  If an export set hides that a type
// holds functions, or a replaceable module leaves the type abstract, a stored function could apply itself.

module Hidden {
  export provides Reader, Subset, Seq, Growing, Pack, ObjectFunction, Plain, PlainPack, PlainFunction, MkPack
  type Reader = () ~> bool
  type Subset = f: () ~> bool | true witness *
  newtype Seq = s: seq<() ~> bool> | true witness *
  datatype Growing<!X> = End | More(x: X, next: Growing<(X, () ~> bool)>)
  datatype Pack = Pack(s: seq<() ~> bool>)
  type ObjectFunction = object -> int
  type Plain = seq<int>
  datatype PlainPack = PlainPack(p: Plain)
  type PlainFunction = PlainPack -> Plain
  method MkPack() returns (p: Pack, q: PlainPack) { p := Pack([]); q := PlainPack([]); }
}

module Rejected {
  import opened Hidden
  class Memory {
    var r: Reader
    constructor (r: Reader) { this.r := r; }
  }
  method Element(a: array<Reader>, r: Reader) requires a.Length == 1 modifies a { a[0] := r; }
  method Matrix(a: array2<Pack>, p: Pack) requires a.Length0 == 1 == a.Length1 modifies a { a[0, 0] := p; }
  method Multiple(a: array<Pack>, p: Pack) requires a.Length == 1 modifies a { forall i | 0 <= i < 1 { a[i] := p; } }
  method ThroughSubset(a: array<Subset>, s: Subset) requires a.Length == 1 modifies a { a[0] := s; }
  method ThroughNewtype(a: array<Seq>, s: Seq) requires a.Length == 1 modifies a { a[0] := s; }
  method LargerInstantiation(a: array<Growing<int>>, g: Growing<int>) requires a.Length == 1 modifies a { a[0] := g; }
  method CallResult(a: array<Pack>) requires a.Length == 1 modifies a { var q; a[0], q := MkPack(); }
  class Constant {
    const f: ObjectFunction
    constructor (f: ObjectFunction) { this.f := f; }
  }
}

module Accepted {
  import opened Hidden
  class C {
    const p: Plain
    var m: PlainPack
    const f: PlainFunction
    var g: ObjectFunction // a function in a mutable field cannot be reached without reading the heap
    constructor (p: Plain, m: PlainPack, f: PlainFunction, g: ObjectFunction) { this.p, this.m, this.f, this.g := p, m, f, g; }
  }
  method CallResult(a: array<PlainPack>) requires a.Length == 1 modifies a { var p; p, a[0] := MkPack(); }
  method Local(r: Reader, p: Pack) { var s := [(r, p)]; var m := map[0 := s]; }
}

// An abstract import: the modules that refine the importing module make the type a function type
abstract module Interface { type T }
abstract module Importer {
  import X : Interface
  class Ref {
    var t: X.T
    constructor (t: X.T) { this.t := t; }
  }
}
module Implementation refines Interface {
  export provides T
  type T = () ~> bool
}
module PlainImplementation refines Interface {
  export provides T
  type T = int -> bool
}
module RejectedRefinement refines Importer { import X = Implementation }
module AcceptedRefinement refines Importer { import X = PlainImplementation }
