// RUN: %verify --cores 2 --type-system-refresh --member-invariants --recursive-modules "%s" > "%t-verify"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-python-unfinished-callbacks.py" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%t.dir" > "%t"
// RUN: %diff "%s.expect" "%t"

module {:extern "Foreign"} Native {
  import APeer
  import ZPeer
  trait Marker extends object {}
  function Snapshot(): int { ZPeer.Seed() }
  function Audit(): bool { true }
}
module APeer {
  import Native
  import ZPeer
  class ABlocked extends Native.Marker {
    constructor () {}
    function Value(): int { Native.Snapshot() }
  }
}
module ZPeer {
  import APeer
  function Seed(): int { 42 }
  class ZReady {
    constructor () {}
    function Value(): int { Seed() }
  }
}
method Main() {
  var x := new APeer.ABlocked();
  var y := new ZPeer.ZReady();
  assert x.Value() == 42 && y.Value() == 42;
  print x.Value(), " ", y.Value(), " ", Native.Audit(), "\n";
}
