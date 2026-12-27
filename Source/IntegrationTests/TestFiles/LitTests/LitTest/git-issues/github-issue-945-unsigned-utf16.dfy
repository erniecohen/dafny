// RUN: %testDafnyForEachCompiler --compilers cs,java,js,go,py "%s" -- --allow-deprecation --unicode-char:false

// Regression (https://github.com/erniecohen/dafny/issues/945): in Java, values of unsigned native types in collections were printed as
// signed numbers, and characters outside ASCII that were read through a type parameter were compared as references.

newtype u8 = x: int | 0 <= x < 0x100

datatype Option<T> = None | Some(value: T)

function Id<T>(x: T): T { x }

method Print<T>(x: T, s: seq<T>) {
  print x, " ", s, " ", (x, 1), " ", Some(x), "\n";
}

method Main() {
  var a: u8, b: bv64 := 200, 0xFFFF_FFFF_FFFF_FFFF;
  print [a], (a, b), Some(b), "\n";
  Print(a, [a]); Print(b, [b]); Print('c', "ab"); Print(1, [1]);
  var c := '\u1234';
  assert Id(c) == Id(c) && Some(c).value == Some(c).value;
  print Id(c) == Id(c), Id(c) != Id(c), Some(c).value == Some(c).value, "\n";
}
