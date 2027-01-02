// RUN: %testDafnyForEachCompiler "%s"

// A let-such-that is compiled to the call of a local function, and more code may follow the call.  The match and the
// comprehension are controls.

datatype E = A(x: int) | B

method Main() {
  var r := (var k :| k in {5}; (y: int) => y + k)(1);
  var s := (var k :| k in {5}; [k, 7])[0] + 1;
  var t := (match A(3) case A(x) => (y: int) => x + y case B => (y: int) => y)(4);
  var ks := {1, 2};
  var u := (map k | k in ks :: (y: int) => y + k)[1](10);
  print r, " ", s, " ", t, " ", u, "\n";
}
