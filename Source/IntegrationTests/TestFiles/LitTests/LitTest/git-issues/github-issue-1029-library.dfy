// NONUNIFORM: The names of members of a library that is translated separately, in Go
// RUN: %baredafny translate go --type-system-refresh=true --no-verify --allow-warnings --include-runtime --output "%t.dir/library" "%S/Inputs/github-issue-1029-library.dfy"
// RUN: %baredafny translate go --type-system-refresh=true --no-verify --allow-warnings --include-runtime --library "%S/Inputs/github-issue-1029-library.dfy" --translation-record "%t.dir/library-go/src/library-go.dtr" --output "%t.dir/client" "%s"
// RUN: env GO111MODULE=auto GOPATH=%t.dir/library-go%{pathsep}%t.dir/client-go go run "%t.dir/client-go/src/client.go" > "%t"
// The names that the library chose are in its translation record
// RUN: %exits-with 3 %baredafny translate go --type-system-refresh=true --use-basename-for-filename --show-snippets false --no-verify --allow-warnings --library "%S/Inputs/github-issue-1029-library.dfy" --output "%t.dir/error" "%s" >> "%t"
// A program cannot rename the members of a library
// RUN: %exits-with 3 %baredafny translate go --type-system-refresh=true --use-basename-for-filename --show-snippets false --no-verify --allow-warnings --library "%S/Inputs/github-issue-1029-library.dfy" --translation-record "%t.dir/library-go/src/library-go.dtr" --output "%t.dir/error" "%S/Inputs/github-issue-1029-clash.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"

module Client {
  import Library

  class Here extends Library.Func, Library.Constant {
    constructor () {
      c := 3;
    }
    function C(): int { 4 }
  }

  trait Runner {
    method Run()
  }

  // The method of the library keeps its name, so the other one is renamed
  class D extends Runner, Library.Method {
    constructor () {}
    method run() { print "run "; }
    method Run() { print "Run\n"; }
  }

  method Print(a: Library.Constant, b: Library.Func) {
    print a.c, " ", b.C(), "\n";
  }

  method Test() {
    var both := new Library.Both();
    print both.c, " ", both.C(), " ";
    Print(both, both);
    var c := new Here();
    print c.c, " ", c.C(), " ";
    Print(c, c);
    var d := new D();
    d.run();
    d.Run();
    var m: Library.Method := d;
    var h: Runner := d;
    m.run();
    h.Run();
  }
}

method Main() {
  Client.Test();
}
