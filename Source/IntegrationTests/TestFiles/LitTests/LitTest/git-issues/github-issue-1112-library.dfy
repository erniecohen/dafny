// NONUNIFORM: The names of modules of a library that is translated separately
// RUN: %baredafny translate go --no-verify --allow-warnings --include-runtime --output "%t.dir/library" "%S/Inputs/github-issue-1112-library.dfy" "%S/Inputs/github-issue-1112-library-other.dfy"
// RUN: %baredafny translate go --no-verify --allow-warnings --include-runtime --library "%S/Inputs/github-issue-1112-library.dfy" --translation-record "%t.dir/library-go/src/library-go.dtr" --output "%t.dir/client" "%s"
// RUN: %baredafny translate java --no-verify --allow-warnings --include-runtime --output "%t.dir/library" "%S/Inputs/github-issue-1112-library.dfy" "%S/Inputs/github-issue-1112-library-other.dfy"
// RUN: %baredafny translate java --no-verify --allow-warnings --library "%S/Inputs/github-issue-1112-library.dfy" --translation-record "%t.dir/library-java/library-java.dtr" --output "%t.dir/client" "%s"
// RUN: env GO111MODULE=auto GOPATH=%t.dir/library-go%{pathsep}%t.dir/client-go go run "%t.dir/client-go/src/client.go" > "%t"
// RUN: javac -d "%t.dir/classes" -sourcepath "%t.dir/library-java%{pathsep}%t.dir/client-java" "%t.dir/client-java/client.java"
// RUN: java -cp "%t.dir/classes" client >> "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/1112: the library chose the names of its modules, and the client uses the same ones, also
// where it adds a module that would get the first name in a program without the library.
// The library also has a module that the client does not see, and that has the first name.

module UTIL { function F(): int { 5 } }
module Client {
  import Util
  import util
  import Library.part
  import Library.Part
  function F(): seq<int> { [Util.F(), util.F(), Part.F(), part.F(), part.D(6).x] }
}

method Main() {
  print Client.F(), UTIL.F(), "\n";
}
