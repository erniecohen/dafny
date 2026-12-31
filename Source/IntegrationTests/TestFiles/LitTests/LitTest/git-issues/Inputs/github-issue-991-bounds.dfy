// The bounds of --modular-termination, which an implementation takes from the trait, are compared for the two receivers.
module Equal {
  trait Tr {
    method M(ghost n: nat) decreases {:global} n, 0
    method This() decreases {:global} this, 0
    method Callback(f: () -> int) returns (r: int) decreases {:global} 9 decreases {:callback f} 2
  }
  newtype Q extends Tr = x: int | 0 <= x < 100 {
    method M(ghost n: nat) {}
    method This() {}
    method Callback(f: () -> int) returns (r: int) { r := f(); }
  }
  newtype QQ extends Tr = Q
}
module Global {
  trait Tr {
    method M() decreases {:global} (if this is Q then 5 else 3), 0
  }
  newtype Q extends Tr = x: int | 0 <= x < 100 {
    method M() {}
  }
  newtype QQ extends Tr = Q // error: the bound of Q.M is above that of Tr.M
}
module Callback {
  trait Tr {
    method M(f: () -> int) returns (r: int) decreases {:global} 9 decreases {:callback f} (if this is Q then 2 else 4)
  }
  newtype Q extends Tr = x: int | 0 <= x < 100 {
    method M(f: () -> int) returns (r: int) { r := f(); }
  }
  newtype QQ extends Tr = Q // error: a caller of Tr.M may pass a callback with a greater bound
}
