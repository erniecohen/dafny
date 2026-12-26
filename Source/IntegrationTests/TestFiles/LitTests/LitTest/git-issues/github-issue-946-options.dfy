// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s" -- --type-system-refresh --general-newtypes --general-traits=datatype

// Regression (https://github.com/erniecohen/dafny/issues/946): faults of code compiled to Go that need the options above.

trait Named { function Name(): int }
trait Rooted extends Named { }
trait Trusted extends Rooted { }
datatype Token extends Trusted = Token(n: int) { function Name(): int { n } }
datatype Guest extends Named = Guest { function Name(): int { 7 } }

// "is" did not find an indirect parent trait of a datatype
method TypeTests() {
  var a: Named := Token(1);
  if a is Rooted && a is Trusted {
    print "token ", a.Name(), "\n";
  } else {
    print "not a token\n";
  }
  // Control: a datatype without the other parent traits
  var g: Named := Guest;
  if g is Rooted || g is Trusted {
    print "not a guest\n";
  } else {
    print "guest ", g.Name(), "\n";
  }
}

newtype u8 = x: int | 0 <= x < 256
// The representation of the values was that of u8, but the operators were those of an integer without bounds
newtype {:nativeType false} Small = x: u8 | x < 200
newtype {:nativeType false} Smaller = x: Small | x < 100
newtype {:nativeType false} SmallBits = x: bv8 | x < 200

method NotNative() {
  var a: Small, b: Small := 100, 20;
  assert a + b == 120 && a - b == 80 && a / b == 5 && a % b == 0 && b < a;
  print a + b, " ", a - b, " ", a / b, " ", a % b, " ", b < a, " ", a as u8, " ", (a as int) * 3, "\n";
  var s: seq<Small> := [a, b];
  assert a in s && s[1] == 20;
  print s, " ", a in s, "\n";
  var i := 150;
  assert i is Small && !(i is Smaller);
  print i is Small, " ", i is Smaller, " ", b as Smaller + 1, "\n";
  var c: SmallBits, d: SmallBits := 100, 20;
  assert c + d == 120 && d < c;
  print c + d, " ", d < c, " ", c as int, "\n";
}

newtype Low = x: bv8 | x < 100 witness 7
newtype High = x: bv8 | 3 <= x witness 5
newtype HighWide = x: bv100 | 3 <= x witness 5

// The initialization of the witness did not compile
method Witnesses() {
  var low := new Low[2];
  var high := new High[1];
  var wide := new HighWide[1];
  print low[0], " ", high[0], " ", wide[0], "\n"; // the elements are the witnesses
}

method Main() {
  TypeTests();
  NotNative();
  Witnesses();
}
