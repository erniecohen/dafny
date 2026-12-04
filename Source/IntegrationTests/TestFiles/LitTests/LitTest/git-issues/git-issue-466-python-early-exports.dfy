// RUN: %verify --cores 2 --type-system-refresh --member-invariants --recursive-modules "%s" > "%t-verify"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-python-early-exports.py" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%t.dir" > "%t"
// RUN: %diff "%s.expect" "%t"

module {:extern "Foreign"} Native {
  import Peer
  trait Marker extends object { }
  function Snapshot(): int { Peer.Seed() }
  function Audit(): bool { true }
}
module Peer {
  import Native
  function Seed(): int { 41 }
  class Ready extends Native.Marker {
    constructor () { }
    function Value(): int { Seed() + 1 }
  }
  datatype Tree = Leaf(n: int) | Branch(next: Tree)
  const Answer: int := Native.Snapshot() + 1
}
module RefinedPeer refines Peer {
  function Extra(): int { Seed() + 2 }
}
// CLIENT
method Main() {
  var ready := new Peer.Ready();
  var refined := new RefinedPeer.Ready();
  var view: Native.Marker := ready;
  var tree := Peer.Branch(Peer.Leaf(7));
  assert ready.Value() == 42 && refined.Value() == 42;
  assert Peer.Answer == 42 && RefinedPeer.Extra() == 43;
  assert view == ready && tree.next.n == 7;
  print ready.Value(), " ", refined.Value(), " ", Peer.Answer, " ", RefinedPeer.Extra(), " ", tree.next.n, " ", view == ready, " ", Native.Audit(), "\n";
}
