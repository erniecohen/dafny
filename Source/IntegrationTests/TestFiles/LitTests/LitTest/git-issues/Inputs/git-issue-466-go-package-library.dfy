// A three-member group, with no module order that orders all the constants.
module {:goGroupPackage "Foreign"} A {
  import B
  function {:extern "Foreign.Tools", "Identity"} Identity(x: int): (r: int) ensures r == x
  function {:extern "Foreign.Tools", "Echo"} Echo(t: Tree<int>): (r: Tree<int>) ensures r == t
  datatype Tree<X> = Leaf(value: X) | Node(child: B.Branch<X>)
  datatype Path = Next(edge: B.Edge) | Stop
  datatype Positive = Positive(n: int) {
    invariant n > 0
    witness Positive(Identity(2))
  }
  trait Counter {
    function Eval(n: nat): nat
  }
  class {:extern "Actual"} Native {
    constructor() {}
    function Local(): int { B.Count(3) }
    function {:extern} Value(): int
  }
  const End: int := 7
  const Start: int := B.Middle + Identity(1)
  function Count(n: nat): nat { if n == 0 then 0 else Identity(1) + B.Count(n - 1) }
  // In Go, a parameter must not hide a foreign function or variable of the package
  function Hiding(Plain: int, Tools: int): int { B.Plain(Plain) + Identity(Tools) }
}
module {:extern "Foreign"} {:goGroupPackage "Foreign"} {:dummyImportMember "Owned", true} B {
  import C
  import A
  datatype Branch<X> = Branch(tree: A.Tree<X>)
  datatype Edge = Edge(path: A.Path)
  datatype Box = Box(p: A.Positive)
  class Implementation extends A.Counter {
    constructor () { }
    function Eval(n: nat): nat { C.Count(n) + A.Identity(0) }
  }
  method {:extern} Ping(x: int) returns (r: int) ensures r == x
  method GeneratedPing(x: int) returns (r: int) ensures r == x { r := Ping(x); }
  function {:extern} Plain(x: int): (r: int) ensures r == x
  function {:extern} Same<T(0)>(x: T): (r: T) ensures r == x
  class {:extern "Owned"} OwnedNative {
    constructor() {}
    function Local(): int { var same := Same<int>; var plain := Plain; plain(Same(same(C.Count(5)))) }
    function {:extern} Value(): int
  }
  const Middle: int := C.Last + 1
  function Count(n: nat): nat { if n == 0 then 0 else 1 + C.Count(n - 1) }
}
module C {
  import A
  function Callback(): int { A.Count(4) }
  function Zero(): int { 0 }
  const Last: int := A.Identity(A.End + 1)
  function Count(n: nat): nat { if n == 0 then 0 else 1 + A.Count(n - 1) }
}

// Refinement retains the original siblings; it does not tie the group again.
module Refined refines A { }

// Abstract groups contribute no executable declarations.
abstract module AbstractA {
  import AbstractB
  datatype T = Leaf | Node(u: AbstractB.U)
}
abstract module AbstractB {
  import AbstractA
  datatype U = U(t: AbstractA.T)
}
