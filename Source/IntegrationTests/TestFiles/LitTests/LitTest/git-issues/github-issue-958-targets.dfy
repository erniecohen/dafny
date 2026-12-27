// RUN: %run --target js --type-system-refresh --general-traits=full --general-newtypes "%s" > "%t"
// RUN: %run --target py --type-system-refresh --general-traits=full --general-newtypes "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// The parts of github-issue-958.dfy that are the same for all targets, for two targets that support them

trait Tr {
  function f(): int
}

newtype A extends Tr = int {
  function f(): int { this as int }
}

trait Of<T> {
  function g(): int
}

newtype B<T> extends Of<T> = seq<T> {
  function g(): int { |this| }
}

method Main() {
  var a: A := 5;
  var arr := new Tr[2](_ => a);
  print arr[0].f(), " ", arr[1].f(), "\n";
  var listed := new Tr[] [a, 6 as A];
  print listed[0].f(), " ", listed[1].f(), "\n";
  var b: B<int> := [1, 2, 3];
  print b.g(), "\n";
}
