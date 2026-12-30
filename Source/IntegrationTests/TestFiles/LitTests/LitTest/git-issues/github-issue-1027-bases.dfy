// RUN: %testDafnyForEachCompiler --compilers cs,java,js,go,py "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=full --extended-newtype-bases

// Regression (https://github.com/erniecohen/dafny/issues/1027): with --extended-newtype-bases, the resolver did not find a member that a
// newtype inherits from a parent of its parent trait.

trait Tr<X> {
  function V(): int
  function F(x: X): (X, int) { (x, V()) }
}
trait Up<Y> extends Tr<Y> {
  function U(y: Y): (Y, int) { F(y) }
}
newtype N extends Up<bool> = x: seq<int> | |x| < 100 {
  function V(): int { |this| }
}
newtype M = n: N | |n| < 50

method Main() {
  var n: N, m: M := [1, 2], [3];
  print n.F(true), m.F(false), "\n";
  print n.U(true), m.U(false), "\n";
}
