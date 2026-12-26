// RUN: %testDafnyForEachCompiler "%s"

// The `by method` body that a refining module gives to a function is the one that is compiled, also in a module that
// refines the refining module.

abstract module A {
  function F(): int
  ghost function G(x: int): int
}

module B refines A {
  function F(): int { 2 } by method { print "method body of F\n"; return 2; }
  function G(x: int): int { x + 1 } by method { print "method body of G\n"; return 1 + x; }
}

module C refines B {
  function F(): int ensures F() == 2
}

module D {
  function F(): int { 2 } by method { print "inherited method body of F\n"; return 2; }
}

module E refines D {
  function F(): int ensures F() == 2
}

method Main() {
  print B.F(), " ", B.G(4), "\n";
  print C.F(), " ", C.G(5), "\n";
  print E.F(), "\n";
}
