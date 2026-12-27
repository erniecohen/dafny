// Used by github-issue-875.dfy: the only use of modular termination is in the body of an iterator, which crashed the
// translation

function F(x: int): int { x }

iterator Certify() {
  var c := bounded<nat, int -> int>.certify(0, (x: int) => F(x));
  assert c.bound == 0;
  assert false; // error
}
