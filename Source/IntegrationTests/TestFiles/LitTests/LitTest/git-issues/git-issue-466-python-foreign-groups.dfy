// RUN: %verify --cores 2 --type-system-refresh --member-invariants --recursive-modules "%s" > "%t-verify"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-python-foreign-groups.py" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%t.dir" > "%t"
// RUN: %diff "%s.expect" "%t"

module {:compile false} OmittedA {
  import OmittedB
  function Count(n: nat): (r: nat)
    ensures r == n
    decreases n
  { if n == 0 then 0 else 1 + OmittedB.Count(n - 1) }
}
module {:compile false} OmittedB {
  import OmittedA
  function Count(n: nat): (r: nat)
    ensures r == n
    decreases n
  { if n == 0 then 0 else 1 + OmittedA.Count(n - 1) }
}
module Lower {
  trait Root extends object { }
}
module {:extern "Foreign"} Parent {
  import Peer
  function Value(): int { Peer.Base() + 2 }
}
module {:extern "Foreign.Other"} Other {
  import Peer
  function Value(): int { Peer.Base() + 3 }
}
module {:extern "Foreign.Nested"} Native {
  import Peer
  import Lower
  class Box extends Lower.Root {
    var value: int
    constructor (seed: int) ensures value == seed { value := seed; }
    function Read(): int reads this { value }
  }
  function Snapshot(): int { Peer.Base() }
  function Same(x: Box, y: Box): bool { x == y }
  function Count(n: nat): (r: nat)
    ensures r == n
    decreases n
  { if n == 0 then 0 else 1 + Peer.Count(n - 1) }
}
module Peer {
  import Native
  import Parent
  import Other
  function Base(): int { 41 }
  function OtherFirst(): int { Other.Value() }
  const Total: int := Parent.Value() + Other.Value() + Native.Snapshot()
  datatype Tree<T(0)> = Leaf(value: T) | Link(next: Native.Box)
  datatype Wrapper<T> = Wrap(value: T)
  function Count(n: nat): (r: nat)
    ensures r == n
    decreases n
  { if n == 0 then 0 else 1 + Native.Count(n - 1) }
}
module RefinedPeer refines Peer {
  function Extra(): nat { Count(3) + 1 }
}
// CLIENT
method Main() {
  var other := Peer.OtherFirst();
  assert other == 44 && Peer.Total == 128;
  var box := new Native.Box(17);
  assert box.Read() == 17 && Native.Same(box, box);
  var objectView: object := box;
  var root: Lower.Root := box;
  var defaults := new Peer.Tree<int>[1](_ => Peer.Leaf(0));
  var wrapped := Peer.Wrap(Peer.Leaf(19));
  assert wrapped.value.value == 19;
  assert Peer.Count(6) == 6 && OmittedA.Count(5) == 5;
  print other, " ", Peer.Total, " ", box.Read(), " ", root == box, " ", objectView is Lower.Root, "\n";
  print defaults[0].Leaf?, " ", wrapped.value.value, " ", RefinedPeer.Extra(), " ", Peer.Count(6), " ", OmittedA.Count(5), "\n";
}
