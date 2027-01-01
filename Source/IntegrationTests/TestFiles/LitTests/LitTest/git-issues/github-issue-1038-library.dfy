// NONUNIFORM: The names of members of a library that is translated separately
// RUN: %baredafny translate go --type-system-refresh=true --no-verify --allow-warnings --include-runtime --output "%t.dir/library" "%S/Inputs/github-issue-1038-library.dfy"
// RUN: %baredafny translate go --type-system-refresh=true --no-verify --allow-warnings --include-runtime --library "%S/Inputs/github-issue-1038-library.dfy" --translation-record "%t.dir/library-go/src/library-go.dtr" --output "%t.dir/client" "%s"
// RUN: %baredafny translate py --type-system-refresh=true --no-verify --allow-warnings --include-runtime --output "%t.dir/library" "%S/Inputs/github-issue-1038-library.dfy"
// RUN: %baredafny translate py --type-system-refresh=true --no-verify --allow-warnings --include-runtime --library "%S/Inputs/github-issue-1038-library.dfy" --translation-record "%t.dir/library-py/library-py.dtr" --output "%t.dir/client" "%s"
// RUN: env GO111MODULE=auto GOPATH=%t.dir/library-go%{pathsep}%t.dir/client-go go run "%t.dir/client-go/src/client.go" > "%t"
// RUN: env PYTHONPATH=%t.dir/library-py python3 "%t.dir/client-py/__main__.py" >> "%t"
// The names that the library chose are in its translation record
// RUN: %exits-with 3 %baredafny translate js --type-system-refresh=true --no-verify --allow-warnings --use-basename-for-filename --show-snippets false --library "%S/Inputs/github-issue-1038-library.dfy" --output "%t.dir/error" "%s" >> "%t"
// A program cannot rename the members of a library, and C# does not allow these names
// RUN: %baredafny translate cs --type-system-refresh=true --no-verify --allow-warnings --output "%t.dir/library" "%S/Inputs/github-issue-1038-library.dfy"
// RUN: %exits-with 3 %baredafny translate cs --type-system-refresh=true --no-verify --allow-warnings --use-basename-for-filename --show-snippets false --library "%S/Inputs/github-issue-1038-library.dfy" --translation-record "%t.dir/library-cs.dtr" --output "%t.dir/error" "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

module Client {
  import Library

  // The trait and its member have other names than this class
  class Here extends Library.T {
    constructor () {}
    function K(): int { 2 }
  }

  // The library uses the name of the class for the member
  class F extends Library.Free {
    constructor () {}
    function F(): int { 3 }
  }

  class Heir extends Library.Free {
    constructor () {}
    function F(): int { 4 }
  }

  method Test() {
    var k := new Library.K();
    var h := new Here();
    var ts: seq<Library.T> := [k, h];
    print k.K(), " ", h.K(), " ", ts[0].K(), " ", ts[1].K(), "\n";
    var f := new F();
    var g := new Heir();
    var fs: seq<Library.Free> := [f, g];
    print f.F(), " ", g.Heir(), " ", fs[0].F(), " ", fs[1].F(), " ", fs[1].Heir(), "\n";
  }
}

method Main() {
  Client.Test();
}
