// RUN: %verify --allow-warnings --type-system-refresh --general-traits=full --general-newtypes "%s" > "%t"
// RUN: %translate cs --no-verify --allow-warnings --type-system-refresh --general-traits=full --general-newtypes --output "%t.cs" "%s" >> "%t"
// RUN: %OutputCheck --file-to-check "%t.cs" "%s"

// The signatures of extern declarations are known to code that Dafny does not generate. They don't change
// with https://github.com/erniecohen/dafny/issues/958.

trait Tr {
  function f(): int
}

newtype A extends Tr = int {
  function f(): int { 2 }
}

method {:extern "Lib", "Unchanged"} {:axiom} Unchanged<T extends Tr>(x: T)

method Changed<T extends Tr>(x: T) {
  Unchanged(x);
}

method Main() {
  var a: A := 5;
  // CHECK: public static void Changed<__T>\(Dafny.TypeDescriptor<__T> _td___T, __T x\)
  // CHECK: Lib.Unchanged<__T>\(x\);
  // CHECK: Changed<BigInteger>\(new Dafny.BoxedNewtypeDescriptor<BigInteger>\(.*, x => new .*A\(x\), .*\), _0_a\);
  // CHECK: Lib.Unchanged<BigInteger>\(_0_a\);
  Changed(a);
  Unchanged(a);
}
