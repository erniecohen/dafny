// RUN: %testDafnyForEachCompiler "%s"

// Matches in the clauses of newtypes and subset types, in compiled code
// (https://github.com/erniecohen/dafny/issues/1129 and https://github.com/erniecohen/dafny/issues/1130).

datatype Option<T> = None | Some(value: T)

newtype N = x: int | match Some(x) { case None => false case Some(0) => false case Some(y) => 0 < y < 100 }
  witness match Some(7) { case Some(z) => z case None => 1 }

type S = x: int | match x { case 0 => true case _ => 0 < x < 5 }

type W = x: int | x > 0 witness (assert true by { match Some(1) { case Some(z) => case None => } } 4)

method Default<T(0)>() returns (t: T) { t := *; }

method Main() {
  var n := Default<N>();
  var w := Default<W>();
  var candidates := {1, 2, 0, 9};
  var s := set i: S | i in candidates :: i;
  print n, " ", w, " ", |s|, "\n";
}
