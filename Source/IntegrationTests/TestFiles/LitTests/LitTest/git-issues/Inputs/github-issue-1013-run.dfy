// The default value of a parameter is also evaluated for the trait value in compiled code, as the body of a member is.
trait Tr {
  function D(b: bool := this is Q): bool { b }
  method M(b: bool := this is Q) returns (r: bool) ensures r == b { r := b; }
  function B(): bool { this is Q } by method { return this is Q; }
  const c: bool := this is Q
}
newtype Q extends Tr = x: int | 0 <= x < 100
newtype QQ extends Tr = q: Q | q < 50

method Main() {
  var qq: QQ := 3;
  var q: Q := 3;
  var a := qq.M();
  var b := q.M();
  assert !a && !qq.D() && !qq.B() && !qq.c;
  assert b && q.D() && q.B() && q.c;
  print a, " ", qq.D(), " ", qq.B(), " ", qq.c, "\n";
  print b, " ", q.D(), " ", q.B(), " ", q.c, "\n";
}
