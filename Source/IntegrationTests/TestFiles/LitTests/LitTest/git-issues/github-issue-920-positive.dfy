// RUN: %testDafnyForEachResolver "%s" -- --allow-warnings

// See github-issue-920.dfy. Accepted uses of the values of {:autoReq} functions.

function G(x: int): int requires x > 0 { x }
function {:autoReq} F(x: int): int { G(x) }
method Partial() {
  ghost var h := F;
  assert h(1) == 1;
  var k: int --> int := F;
  assert k.requires(2) && !k.requires(0);
}

// {:autoReq} adds nothing to these, so their values can be used as total functions.
function {:autoReq} Plus(x: int): int { x + 1 }
predicate {:autoReq} Positive(x: int) { x > 0 }
function Apply(f: int -> int, x: int): int { f(x) }
method Total(s: set<int>) {
  var h: int -> int := Plus;
  assert h(0) == 1;
  assert Apply(Plus, 2) == 3;
  var p: int -> bool := Positive;
  assert p(1);
}
