// RUN: %testDafnyForEachCompiler "%s"

// A let-such-that or a match is compiled to the call of a local function, and more code may follow the call

datatype E = A(x: int) | B

method Main() {
  var r := (var k :| k in {5}; (y: int) => y + k)(1);
  var s := (var k :| k in {5}; [k, 7])[0] + 1;
  var t := (match A(3) case A(x) => (y: int) => x + y case B => (y: int) => y)(4);
  print r, " ", s, " ", t, "\n";
}
