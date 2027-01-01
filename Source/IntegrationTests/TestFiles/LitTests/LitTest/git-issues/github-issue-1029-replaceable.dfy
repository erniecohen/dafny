// RUN: %testDafnyForEachCompiler --compilers cs,java,js,go,py "%s" -- --type-system-refresh=true --general-traits=datatype

// The traits of a replaceable module are compiled as those of the module that replaces it, so the names must agree.
replaceable module Interface {
  trait Constant {
    const c: int
  }

  trait Func {
    function C(): int
  }

  method Print(a: Constant, b: Func)
}

module Implementation replaces Interface {
  method Print ... {
    print a.c, " ", b.C(), "\n";
  }
}

module Client {
  import Interface

  class Both extends Interface.Constant, Interface.Func {
    constructor () {
      c := 1;
    }
    function C(): int { 2 }
  }

  method Test() {
    var both := new Both();
    print both.c, " ", both.C(), " ";
    Interface.Print(both, both);
  }
}

method Main() {
  Client.Test();
}
