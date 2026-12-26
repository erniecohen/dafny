// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/946): the Go compiler crashed on a module that has the name of the
// package of its runtime library.

module dafny {
  const y := 2
  datatype Color = Red | Green
  method Show(c: Color) { print c, "\n"; }
}

module Client {
  import D = dafny
  method Use() {
    assert D.y == 2;
    print D.y, "\n";
    D.Show(D.Green);
  }
}

method Main() {
  Client.Use();
  print dafny.Red == dafny.Green, "\n";
}
