// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 --compilers cs,java,js,go,py "%s" -- --allow-deprecation --unicode-char:false

// Regression (https://github.com/erniecohen/dafny/issues/1017): JavaScript printed a sequence of strings as one string, if its static
// element type was a type parameter. It also evaluated the printed expression more than once.

method PrintSeq<T>(s: seq<T>) {
  print s, "\n";
}

function Same<T>(s: seq<T>): seq<T> {
  s
} by method {
  print "evaluated ";
  return s;
}

method PrintSame<T>(s: seq<T>) {
  print Same(s), "\n";
}

method Main() {
  PrintSeq(["ab"]);
  PrintSeq(["ab", "c"]);
  PrintSeq(["", "x"]);
  PrintSeq([[1], []]);
  PrintSeq("ab");
  PrintSame([1]);
}
