// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --allow-warnings --error-limit:0

// {:autoReq} adds `requires` clauses after types have been inferred. The value of such a function must not have a
// total arrow type. No postcondition `false` may be proved here.

function G(x: int): int requires x > 0 { x }
function {:autoReq} F(x: int): int { G(x) }

method Bad() ensures false {
  ghost var h := F;
  ghost var b := h(0);  // error
}

method BadTotal() ensures false {
  ghost var h: int -> int := F;  // error
  ghost var b := h(0);
}

module {:autoReq} ModuleLevel {
  function G(x: int): int requires x > 0 { x }
  function F(x: int): int { G(x) }
  method Bad() ensures false {
    ghost var h := F;
    ghost var b := h(0);  // error
  }
}

class {:autoReq} ClassLevel {
  function F(x: int): int { G(x) }
  function {:autoReq false} H(x: int): int { x }
  method Bad() ensures false {
    ghost var h := F;
    ghost var b := h(0);  // error
  }
  method Good() {
    ghost var h: int -> int := H;
    ghost var b := h(0);
  }
}

method Vacuity() ensures false {  // error
  ghost var h := F;
  ghost var b := h(1);
}
