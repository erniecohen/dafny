// RUN: %testDafnyForEachCompiler --compilers cs,java,go "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=datatype

// https://github.com/erniecohen/dafny/issues/1117: Go does not allow to import a package "main", and it left out the files of these other modules.

module main {
  function F(): int { 1 }
  datatype D = D(x: int) | E
  class C { constructor () { } }
}
module a_test { function F(): int { 3 } }
module a_windows { function F(): int { 4 } }
module a_linux { function F(): int { 5 } }
module a_darwin { function F(): int { 6 } }
module a_wasm { function F(): int { 7 } }
module Outer {
  module main { function F(): int { 8 } }
  module test { function F(): int { 9 } }
  module windows { function F(): int { 10 } }
}

method Main() {
  var c := new main.C();
  print main.F(), main.D(1), main.E, " ", a_test.F(), a_windows.F(), a_linux.F(), a_darwin.F(), a_wasm.F(), " ";
  print Outer.main.F(), Outer.test.F(), Outer.windows.F(), "\n";
}
