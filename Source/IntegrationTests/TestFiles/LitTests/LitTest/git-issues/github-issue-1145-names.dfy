// RUN: %translate cs --no-verify --allow-warnings "%s" --output "%t.d/out" > "%t"
// RUN: %translate java --no-verify --allow-warnings "%s" --output "%t.d/out" >> "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %OutputCheck --file-to-check "%t.d/out.cs" "%S/Inputs/github-issue-1145-cs.check"
// RUN: %OutputCheck --file-to-check "%t.d/out-java/_System/Kept.java" "%S/Inputs/github-issue-1145-kept.check"
// RUN: %OutputCheck --file-to-check "%t.d/out-java/_System/Renamed.java" "%S/Inputs/github-issue-1145-renamed.check"

// https://github.com/erniecohen/dafny/issues/1145: a generated method gets another name only if a member in the program has the same
// name and the same parameters. Members in the program always keep their names, since handwritten code can use them.

datatype Kept = Kept(x: int) {
  static function create(x: string, y: bool): int { if y then |x| else 0 }
  static method Default(x: int) returns (y: int) { y := x; }
}
datatype Renamed = Renamed(x: int) {
  static function create(x: int): Renamed { Renamed(x) }
}

method Main() {
  print Kept.create("abc", true), Kept(1), Renamed.create(2), "\n";
}
