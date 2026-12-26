// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/933): the Python code for "seq(n, i => E)" used the index
// outside of its scope if E needed statements, as "var" and "match" expressions do. Every value printed is asserted first.

datatype Option = None | Some(value: int)

function Plus(x: int, y: int): int {
  x + y
}

function Find(i: int): Option {
  if i == 1 then None else Some(i)
}

method Main() {
  var s := seq(3, i => var y := i + 1; y * i);
  assert s == [0, 2, 6];
  print s, "\n";

  s := seq(3, i => match Find(i) case None => -1 case Some(v) => v + i);
  assert s == [0, -1, 4];
  print s, "\n";

  // comprehensions, a quantifier, a lambda expression, and another sequence construction
  var sets := seq(3, i => set x | 0 <= x < i && x != 1 :: Plus(x, i));
  assert Plus(0, 1) == 1 && Plus(0, 2) == 2;
  assert sets[0] == {} && 1 in sets[1] && 2 in sets[2] && 3 !in sets[2];
  print |sets[0]|, " ", 1 in sets[1], " ", 2 in sets[2], " ", 3 in sets[2], "\n";
  var maps := seq(3, i => map x | 0 <= x < i :: Plus(x, i));
  assert 1 in maps[2] && maps[2][1] == 3;
  print maps[2][1], "\n";
  var bools := seq(3, i => forall x | 0 <= x < i :: var y := Plus(x, i); y < 3);
  assert Plus(1, 2) == 3;
  assert bools[1] && !bools[2];
  print bools[1], " ", bools[2], "\n";
  var functions := seq(3, i => (x: int) => x * i);
  assert functions[1](5) == 5 && functions[2](5) == 10;
  print functions[1](5), " ", functions[2](5), "\n";
  var k := 10;
  var nested := seq(2, i => var y := i + k; seq(2, j => var z := y + j; z * i));
  assert nested[0] == [0, 0] && nested[1] == [11, 12];
  print nested, "\n";

  // control: no statements are needed
  s := seq(3, i => (i + 1) * i);
  assert s == [0, 2, 6];
  print s, "\n";
}
