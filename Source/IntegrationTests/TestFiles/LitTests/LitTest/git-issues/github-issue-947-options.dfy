// RUN: %testDafnyForEachCompiler "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=datatype

// Regression (https://github.com/erniecohen/dafny/issues/947): in JavaScript, a test if a datatype value has a trait type was
// false.

trait A { function Id(): int }
trait B extends A { }
trait C extends B { }
trait Other { }
datatype D extends C = D(n: int) { function Id(): int { n } }
datatype E extends A = E { function Id(): int { 7 } }
class K extends Other, C { constructor() { } function Id(): int { 9 } }

method Main() {
  var d: A := D(1);
  if d is B && d is C {
    print d is A, " ", (d as C).Id(), "\n"; // true 1, since the value is of datatype D
  } else {
    print "not a D\n";
  }
  var e: A := E;
  print e is A, " ", e.Id(), "\n"; // true 7
  // Controls: a trait that the datatype does not have, and a class
  print e is B, " ", e is C, "\n"; // false false
  var k := new K();
  var a: A := k;
  assert a is C;
  print a is C, " ", a is B, " ", a.Id(), "\n"; // true true 9
}
