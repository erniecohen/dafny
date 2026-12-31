// RUN: %testDafnyForEachCompiler --compilers cs,java,js,go,py "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=full

trait T {
  function N(): int
  function Small(): int { 1 }
}

newtype N extends T = x: int | 0 <= x {
  function N(): int { this as int + 10 }
}

newtype Small extends T = x: int | 0 <= x < 100 {
  function N(): int { this as int + 20 }
}

// The file of the class of the predefined type "nat" is nat.java
newtype Nat = x: int | 0 <= x {
  function Double(): int { 2 * this as int }
}

method Id<X>(x: X) returns (y: X) {
  y := x;
}

method Main() {
  var n: N := 1;
  var s: Small := 2;
  var t: T := n as T;
  var u: T := s as T;
  print n.N(), " ", s.N(), " ", t.N(), " ", u.N(), " ", s.Small(), " ", u.Small(), "\n";
  var big: Nat := 5;
  var same := Id<Nat>(big);
  var small: nat := 3;
  print same, " ", big.Double(), " ", small, "\n";
}
