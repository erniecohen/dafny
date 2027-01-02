// RUN: %testDafnyForEachCompiler "%s"

// A statement may follow a for-loop that the target compiler, too, knows to be infinite

method Up(b: bool) decreases * {
  for i := 0 to * {
    if b { print i, "\n"; }
  }
  print "unreachable\n";
}

method Down(b: bool) decreases * {
  for i := 0 downto * {
    if b { print i, "\n"; }
  }
  print "unreachable\n";
}

class C {
  const n: int
  constructor (n: int) ensures this.n == n { this.n := n; }
}

// The variables are assigned only where the loop ends
method AssignedInLoop<T>(t: T) returns (c: C, u: T) decreases * {
  var d: C;
  var v: T;
  for i := 0 to * {
    if i == 3 {
      d := new C(i);
      v := t;
      break;
    }
  }
  c, u := d, v;
}

method Main(args: seq<string>) decreases * {
  if |args| > 10 {
    Up(true);
    Down(true);
  }
  for i := 0 to * invariant i <= 2 {
    if i == 2 { break; }
    print i, "\n";
  }
  for i := 2 downto * invariant i >= 0 {
    if i == 0 { break; }
    print i, "\n";
  }
  var c, u := AssignedInLoop(7);
  print c.n, " ", u, "\n";
}
