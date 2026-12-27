// RUN: %testDafnyForEachCompiler --compilers cs,java,js,py "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=datatype

// Regression (https://github.com/erniecohen/dafny/issues/992): in Java, a function by method of a class that extends a generic
// trait at a type with a primitive representation did not have the types that the trait declares.
// Go is left out, because the Go code for such a function does not compile.

newtype u16 = x: int | 0 <= x < 0x1_0000

trait G<X> extends object {
  function F(x: X, n: nat): (y: X) ensures y == x decreases n
}

class Words extends G<u16> {
  constructor () {}
  function F(x: u16, n: nat): (y: u16) ensures y == x decreases n { x } by method { return x; }
}

class Characters extends G<char> {
  constructor () {}
  function F(x: char, n: nat): (y: char) ensures y == x decreases n { x } by method { y := x; }
}

class Loops extends G<bv64> {
  constructor () {}
  function F(x: bv64, n: nat): (y: bv64) ensures y == x decreases n { x } by method { return if n == 0 then x else F(x, n - 1); }
}

method Main() {
  var words := new Words();
  var characters := new Characters();
  var loops := new Loops();
  var g: G<u16>, h: G<char>, i: G<bv64> := words, characters, loops;
  print words.F(50000, 1), " ", g.F(50000, 1), " ", words.F(50000, 1) == g.F(50000, 1), "\n";
  print characters.F('a', 1), " ", h.F('b', 1), " ", characters.F('a', 1) == h.F('a', 1), "\n";
  print loops.F(0xFFFF_FFFF_FFFF_FFFF, 3) == i.F(0xFFFF_FFFF_FFFF_FFFF, 3), " ", i.F(7, 2), "\n";
}
