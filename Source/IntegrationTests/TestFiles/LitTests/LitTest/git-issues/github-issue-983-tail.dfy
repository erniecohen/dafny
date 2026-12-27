// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/983): a recursive call with other type arguments than those of its
// caller was compiled as a tail call, which kept the type descriptors of the caller. In C# and Java it did not compile.

datatype C<+T(0)> = CC(z: int) | CD {
  const j: (array<int>, T)
  method M(n: nat) returns (r: array<int>)
    ensures n == 0 ==> r == j.0
    ensures n == 1 ==> r == New<(T, T)>().j.0
    decreases n
  {
    if n == 0 {
      r := j.0;
    } else {
      var c: C<(T, T)> := New();
      r := c.M(n - 1);
    }
  }
  function F(n: nat): array<int>
    decreases n
  {
    if n == 0 then j.0 else New<(T, T)>().F(n - 1)
  }
  // this is still a tail call
  function Deep(n: nat, other: C<T>): array<int>
    decreases n
  {
    if n == 0 then j.0 else other.Deep(n - 1, this)
  }
}

function New<T(0)>(): C<T> {
  CC(0)
}

function G<T(0)>(n: nat): array<int> {
  if n == 0 then New<T>().j.0 else G<(T, T)>(n - 1)
}

class S<T(0)> {
  static function G(n: nat): array<int> {
    if n == 0 then New<T>().j.0 else S<(T, T)>.G(n - 1)
  }
}

// The descriptors of a class are in the object.
class Node<T(0)> {
  method Get(n: nat, other: Node<T>) returns (r: array<int>)
    ensures r == New<T>().j.0
    decreases n
  {
    if n == 0 {
      r := New<T>().j.0;
    } else {
      r := other.Get(n - 1, this);
    }
  }
}

method Main() {
  var c := New<int>();
  var d := New<(int, int)>();
  var r := c.M(1);
  assert r == d.j.0;
  print "method: ", r == d.j.0, " ", r == c.j.0, "\n";
  assert c.F(1) == d.F(0) == d.j.0;
  print "datatype: ", c.F(1) == d.j.0, " ", c.F(1) == c.j.0, "\n";
  assert G<int>(1) == G<(int, int)>(0) == d.j.0;
  print "function: ", G<int>(1) == d.j.0, " ", G<int>(1) == c.j.0, "\n";
  assert S<int>.G(1) == S<(int, int)>.G(0) == d.j.0;
  print "class: ", S<int>.G(1) == d.j.0, " ", S<int>.G(1) == c.j.0, "\n";
  print "deep: ", c.Deep(1000000, c) == c.j.0, "\n";
  var node := new Node<int>;
  var a := node.Get(1000000, node);
  assert a == c.j.0;
  print "node: ", a == c.j.0, "\n";
}
