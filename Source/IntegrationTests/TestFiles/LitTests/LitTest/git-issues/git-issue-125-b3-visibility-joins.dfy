// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.b3.expect" "%t"

function Offset(i: int): int { i + 5 }

// The if ends the body, so its branches keep their scopes and join at the return.
method {:isolate_assertions} RevealedOnEveryBranch(b: bool, i: int)
  ensures Offset(i) == i + 5
  ensures false // Reachable after the join.
{
  hide *;
  if b {
    reveal Offset();
  } else {
    reveal Offset();
  }
}

method {:isolate_assertions} RevealedOnOneBranch(b: bool, i: int)
  ensures Offset(i) == i + 5 // Native Boogie merges by a union; B3 uses only what every path reveals.
{
  hide *;
  if b {
    reveal Offset();
  }
}

method {:isolate_assertions} LoopStartsFromTheEntryState(n: nat, i: int) {
  hide *;
  reveal Offset();
  var k := 0;
  while k < n
    invariant Offset(i) == i + 5
  {
    assert Offset(k) == k + 5;
    hide Offset;
    k := k + 1;
  }
  assert Offset(n) == n + 5;
  assert false; // Reachable after the loop.
}

method {:isolate_assertions} RevealInTheBodyStaysThere(n: nat, i: int) {
  hide *;
  var k := 0;
  while k < n {
    reveal Offset();
    assert Offset(k) == k + 5;
    k := k + 1;
  }
  assert Offset(i) == i + 5; // The body's reveal does not reach the exit.
}

method {:isolate_assertions} BreakJoinsTheExit(n: nat, i: int) {
  hide *;
  reveal Offset();
  var k := 0;
  while k < n {
    if k == 3 {
      hide Offset;
      break;
    }
    k := k + 1;
  }
  assert Offset(i) == i + 5;
  assert false; // Reachable after the join of the exit and the break.
}
