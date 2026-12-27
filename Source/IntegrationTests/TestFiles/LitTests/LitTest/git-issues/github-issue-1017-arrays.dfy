// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 --compilers cs,java,js,go,py "%s"

// Regression (https://github.com/erniecohen/dafny/issues/1017): in JavaScript, `m is array2<int>` was false for a non-null value of type
// `array2?<int>`. In Java (issue 1020), the test of an array type did not compile.

method Main() {
  var a: array?<int> := new int[2];
  var m: array2?<int> := new int[1, 1];
  print a is array<int>, " ", m is array2<int>, "\n";
  a, m := null, null;
  print a is array<int>, " ", m is array2<int>, "\n";
}
