// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 --compilers cs,java,js,go "%s"

// Regression (https://github.com/erniecohen/dafny/issues/1023): the Go code generator crashed for a use of a module whose replacement
// comes after the use. Python has the option --python-reorder-replacements for this (issue 29).

replaceable module Spec {
  function {:axiom} Pick(): int
  datatype D = D(x: int)
}

module App {
  import Spec
  method Go() {
    print Spec.Pick(), " ", Spec.D(4).x, "\n";
  }
}

module Implementations {
  module Helper {
    function H(): int { 3 }
  }
  module Impl replaces Spec {
    import Helper
    function Pick(): int { Helper.H() }
  }
}

method Main() {
  App.Go();
}
