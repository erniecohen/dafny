// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --type-system-refresh:false --general-traits:legacy --general-newtypes:false "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --type-system-refresh:false --general-traits:legacy --general-newtypes:false --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --type-system-refresh:false --general-traits:legacy --general-newtypes:false --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%S/git-issue-922.dfy" > "%t"
// RUN: %diff "%S/git-issue-922.dfy.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --type-system-refresh:false --general-traits:legacy --general-newtypes:false --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" --legacy-b3-axiom-selection --legacy-unguarded-nullary-can-call "%s" > "%t"
// RUN: %diff "%s.legacy.expect" "%t"

module FOO {
  type L = x: seq<int> | 1 <= |x| witness [1]
  datatype D = D(xl: L)
  const KK := D([])
  method M() {
    assert false;
  }
}

module Positive {
  type L = x: seq<int> | 1 <= |x| witness [1]
  datatype D = D(xl: L)
  const Good := D([1])
  method ReadGood() {
    assert Good.xl == [1];
  }
}

module FunctionResult {
  type L = x: seq<int> | 1 <= |x| witness [1]
  function BadResult(): L { [] }
  method M() {
    var l: L := [];
  }
}

module Bodyless {
  type L = x: seq<int> | 1 <= |x| witness [1]
  const NoDefinition: L
  method Read() {
    assert |NoDefinition| >= 1;
  }
  method Independent() {
    var l: L := [];
  }
}

module Producer {
  type L = x: seq<int> | 1 <= |x| witness [1]
  datatype D = D(xl: L)
  const Bad := D([])
}
module Consumer {
  import P = Producer
  method Independent() {
    var d := P.D([]);
  }
}

module Newtype {
  newtype Positive = x: int | 1 <= x witness 1
  const Bad: Positive := 0
  method Independent() {
    var n: Positive := 0;
  }
}

// The type and definition of KK made its ill-typed value available, so the method proved false.
module ProvesFalse {
  type L = x: seq<int> | 1 <= |x| witness [1]
  datatype D = D(xl: L)
  const KK := D([])
  method M() ensures false {
    var k := D([]);
  }
}
