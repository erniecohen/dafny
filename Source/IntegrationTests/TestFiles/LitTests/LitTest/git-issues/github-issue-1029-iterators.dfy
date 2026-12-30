// RUN: %testDafnyForEachCompiler --compilers cs,js,go,py "%s"

// The parameters of an iterator become its fields, whose names must differ in Go. (The Java compiler does not support iterators.)
iterator Iter(x: int, X: int) yields (y: int, Y: int) {
  yield x, X;
}

method Main() {
  var iter := new Iter(1, 2);
  var more := iter.MoveNext();
  if more {
    print iter.x, " ", iter.X, " ", iter.y, " ", iter.Y, "\n";
  }
}
