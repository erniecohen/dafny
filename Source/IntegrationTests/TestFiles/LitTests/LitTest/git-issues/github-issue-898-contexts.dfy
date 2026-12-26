// RUN: %verify --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %run --no-verify --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --target cs --output "%t.cs/out" "%s" >> "%t"
// RUN: %run --no-verify --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --target py --output "%t.py/out" "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

newtype I64 = x: int | -0x8000_0000_0000_0000 <= x < 0x8000_0000_0000_0000
datatype Choice = Left | Right
datatype Box<T> = Empty | Box(value: T)
datatype Wrapper<T> = Wrapper(contents: T)

const Bag: multiset<int> := multiset{1, 1, 2}
const Static: seq<I64> := [Bag[1]]

class Holder {
  const Initial: seq<I64> := [Bag[1]]
  var Data: seq<I64>

  constructor (xs: seq<I64> := [Bag[1]])
    ensures Data == xs
  {
    Data := xs;
  }
}

function Default(xs: seq<I64> := [Bag[2]]): seq<I64> { xs }

function Choose(c: Choice, m: multiset<int>): seq<I64>
  requires m[1] < 0x8000_0000_0000_0000
{
  match c
  case Left => [m[1]]
  case Right => [3]
}

function Tail(n: nat, xs: seq<I64>, m: multiset<int>): seq<I64>
  requires m[1] < 0x8000_0000_0000_0000
{
  if n == 0 then xs else Tail(n - 1, [m[1]], m)
}

method ContextualOutputs() returns (n: I64, xs: seq<I64>)
  ensures n == 2 && xs == [2]
{
  return Bag[1], [Bag[1]];
}

iterator Give() yields (xs: seq<I64>)
  yield ensures xs == [2]
{
  yield [Bag[1]];
}

method Main() {
  var m := multiset{1, 1, 2};
  var holder := new Holder([m[1], m[2]]);
  var implicitHolder := new Holder();
  assert Static == [2] && holder.Initial == [2] && holder.Data == [2, 1] && implicitHolder.Data == [2];
  print Static, " ", holder.Initial, " ", holder.Data, " ", implicitHolder.Data, " ", Default(), "\n";

  var c := Left;
  var cases: seq<seq<I64>> := [match c case Left => [3] case Right => [m[1]],
                              match c case Left => [m[1]] case Right => [3]];
  var statement: seq<I64>;
  match c {
    case Left => statement := [m[1]];
    case Right => statement := [3];
  }
  var expected: seq<I64> := [2];
  assert cases[0] == [3] && cases[1] == expected && Choose(c, m) == expected && statement == expected;
  print cases, " ", Choose(c, m), " ", statement, "\n";

  var nested: ((I64, seq<I64>), (seq<I64>, I64)) := ((m[1], [m[2]]), ([m[1]], m[2]));
  var box: Box<seq<I64>> := Box([3]);
  var updated := box.(value := [m[1]]);
  var wrapper: Wrapper<seq<I64>> := Wrapper([3]);
  var wrapped := wrapper.(contents := [m[1]]);
  assert nested == ((2, [1]), ([2], 1)) && updated.value == [2] && wrapped.contents == [2];
  print nested, " ", updated.value, " ", wrapped.contents, "\n";

  var n: I64, xs: seq<I64> := ContextualOutputs();
  assert n == 2 && xs == [2];
  print n, " ", xs, "\n";
  assert Tail(1, [], m) == expected;
  print Tail(1, [], m), "\n";

  var two: I64 := 2;
  var direct: seq<I64> := [m[1], two][..1];
  var fromArray := new I64[] [m[1], m[2]];
  var fromSeq: seq<I64> := fromArray[m[0]..m[1]];
  var asBag: multiset<I64> := multiset([m[1], m[1], two]);
  var fromSet: multiset<I64> := multiset({m[1], two});
  assert direct == [2] && fromSeq == [2, 1] && asBag[2] == 3 && fromSet[2] == 1;
  print direct, " ", fromSeq, " ", asBag[2], " ", fromSet[2], "\n";

  var parallel := new seq<I64>[] [[0], [1]];
  forall i | 0 <= i < parallel.Length {
    parallel[i] := [m[|parallel[1 - i]|]];
  }
  assert parallel[0] == expected && parallel[1] == expected;
  print parallel[..], "\n";

  var it := new Give();
  var more := it.MoveNext();
  if more {
    assert it.xs == [2];
    print it.xs, "\n";
  }
}
