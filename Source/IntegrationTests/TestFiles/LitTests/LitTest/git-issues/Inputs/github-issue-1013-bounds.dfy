// The bounds of --modular-termination, at a call of a member that a newtype inherits from a trait.  "this" as a component
// of a bound is compared with the value of the newtype, and a type test in a bound is that of the trait value.
// Each N in module TypeTest must fail, and each P must verify.  The inherited bodies make a dispatched call, of J.
module Equal {
  trait Tr {
    function J(): int decreases {:global} this, 0
    function H(): int decreases {:global} this, 1 { J() }
    method M(f: () -> int) returns (r: int) decreases {:global} this, 5 decreases {:callback f} this, 3 { r := f(); }
  }
  newtype Q extends Tr = x: int | 0 <= x < 100 {
    function J(): int { 1 }
  }
  newtype QQ extends Tr = x: int | 0 <= x < 50 {
    function J(): int { 1 }
  }
  method Call(qq: QQ) returns (r: int) decreases {:global} qq, 2 { r := qq.H(); }
  method Lambda(qq: QQ) returns (r: int) decreases {:global} qq, 9 { r := qq.M(() => qq.H()); }
  method Pass(qq: QQ, f: () -> int) returns (r: int) decreases {:global} qq, 9 decreases {:callback f} qq, 2 { r := qq.M(f); }
}

module TypeTest {
  trait Tr {
    function J(): int decreases {:global} 0
    function H(): int decreases {:global} (if this is Q then 1 else 3) { J() }
    method M(f: () -> int) returns (r: int) decreases {:global} 9 decreases {:callback f} (if this is Q then 5 else 2) { r := f(); }
  }
  newtype Q extends Tr = x: int | 0 <= x < 100 {
    function J(): int { 1 }
  }
  newtype QQ extends Tr = x: int | 0 <= x < 50 {
    function J(): int { 1 }
  }
  method NCall(qq: QQ) returns (r: int) decreases {:global} 2 { r := qq.H(); }
  method PCall(q: Q) returns (r: int) decreases {:global} 2 { r := q.H(); }
  method NLambda(qq: QQ, q: Q) returns (r: int) decreases {:global} 20 { r := qq.M(() => qq.H()); }
  method PLambda(q: Q) returns (r: int) decreases {:global} 20 { r := q.M(() => q.H()); }
  method NPass(qq: QQ, f: () -> int) returns (r: int) decreases {:global} 20 decreases {:callback f} 4 { r := qq.M(f); }
  method PPass(q: Q, f: () -> int) returns (r: int) decreases {:global} 20 decreases {:callback f} 4 { r := q.M(f); }
  method NErased(qq: QQ, b: bounded<nat, () -> int>) returns (r: int) requires b.bound == 4 decreases {:global} 20 { r := qq.M(b.erase); }
  method PErased(q: Q, b: bounded<nat, () -> int>) returns (r: int) requires b.bound == 4 decreases {:global} 20 { r := q.M(b.erase); }
  method NCertified(qq: QQ) decreases {:global} 20 { var b := bounded<nat, () -> int>.certify(2, qq.H); }
  method PCertified(q: Q) decreases {:global} 20 { var b := bounded<nat, () -> int>.certify(2, q.H); }
}
