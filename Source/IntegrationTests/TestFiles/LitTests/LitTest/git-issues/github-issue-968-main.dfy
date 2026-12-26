// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/968): the main program is a static method that calls "Main" with a
// receiver. It passed the receiver before the type descriptor. In JavaScript and Go, it also had the same name as "Main".

datatype HM<T(0)> = HM(x: T) | HN(z: T, w: bool) | ghost HG(y: int) {
  method Main() {
    var t: T := *;
    print t, "\n";
  }
}
