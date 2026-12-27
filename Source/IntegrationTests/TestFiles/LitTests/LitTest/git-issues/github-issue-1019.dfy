// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 --compilers cs,js,go,py "%s"

// Regression (https://github.com/erniecohen/dafny/issues/1019): the C# code did not compile for a type or member with a name that the
// generated code uses for something else. Java has the same fault for a class named `System` (issue 945).

class System {
  var Dafny: int
  constructor() { Dafny := 3; }
  method M(System: int, BigInteger: int) returns (Dafny: seq<int>) {
    Dafny := [System, BigInteger, this.Dafny];
    print Dafny, "\n";
  }
}

datatype Dafny = Dafny(System: int, s: seq<int>) {
  function Sum(): int { System + |s| }
}

newtype BigInteger = x: int | 0 <= x < 100

class Func<T, U> {
  const x: int
  constructor() { x := 4; }
}

method Main() {
  var o := new System();
  var s := o.M(1, 2);
  print |s|, " ", Dafny(3, [4]).Sum(), " ", Dafny(3, [4]), "\n";
  var b: BigInteger := 5;
  var c := new Func<int, bool>();
  var f := (x: int) => x + 1;
  print b, " ", c.x, " ", f(5) / 2, "\n";
}
