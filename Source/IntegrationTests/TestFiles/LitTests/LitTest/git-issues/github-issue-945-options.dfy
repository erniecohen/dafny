// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 --compilers cs,java,js,go,py "%s" -- --type-system-refresh --general-newtypes --general-traits=datatype

// Regression (https://github.com/erniecohen/dafny/issues/945): in Java, ">>" on a newtype of bv8 or bv16 extended the sign, and
// a value of a newtype of char never was equal to a literal.
// Rust is left out, because the shift of such a newtype by an integer does not compile there.

newtype Bits8 = x: bv8 | true
newtype Bits16 = x: bv16 | true
newtype Bits32 = x: bv32 | true
newtype Letter = c: char | true

method Shifts() {
  var a: Bits8, b: Bits16, c: Bits32 := 0xFF, 0xFFFF, 0xFFFF_FFFF;
  print a >> 7, " ", b >> 15, " ", c >> 31, "\n";
  print a << 1, " ", b << 1, " ", c << 1, " ", a >> 0, "\n";
}

method Letters() {
  var c: Letter := 'a';
  assert c == 'a' && !(c != 'a') && c != 'b';
  print c == 'a', " ", c != 'a', " ", c == 'b', "\n";
  match c {
    case 'a' => print "found\n";
    case _ => print "not found\n";
  }
  var s: seq<Letter> := ['a', 'b'];
  assert s[0] == 'a' && c in s && s[1] != 'a';
  print s[0] == 'a', " ", c in s, " ", s[1] == 'a', "\n";
}

method Main() {
  Shifts();
  Letters();
}
