// RUN: %run --target cs --enforce-determinism --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %run --target rs --enforce-determinism --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Names that are Rust keywords but cannot be raw identifiers

module P1 {
  // rows 1: keywords which cannot be raw identifiers
  module MS { const super := 1 }
  module MC { function crate(): int { 2 } }
  datatype D = crate(self: int, super: int) | Self(crate: int)
  class C {
    var super: int
    const Self: int
    constructor(crate: int) { super := crate; Self := crate + 1; }
    method self() returns (crate: int) { crate := super; }
    static function crate(super: int): int { super + 1 }
  }
  method RunAll() {
    var d := crate(1, 2);
    print d, d.super, d.self, Self(4), "\n";
    var crate := new C(5);
    var super := crate.self();
    crate.super := 7;
    print super, crate.super, crate.Self, C.crate(8), "\n";
    print MS.super, MC.crate(), "\n";
  }
}

module P2 {
  module M {
    module super { const x := 1 }
    module crate { function f(): int { 2 } class self { constructor() {} } }
    module Self { import C = crate method Go() { print C.f(), "\n"; } }
  }
  module N { import super = M.super import crate = M.crate method P() { print super.x, crate.f(), "\n"; } }
  method RunAll() { print M.super.x, M.crate.f(), "\n"; M.Self.Go(); var x := new M.crate.self(); N.P(); }
}

method Main() {
  P1.RunAll();
  P2.RunAll();
}
