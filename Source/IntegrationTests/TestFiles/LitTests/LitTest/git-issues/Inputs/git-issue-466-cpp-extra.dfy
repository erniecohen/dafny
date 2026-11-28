// Additional native-layout, arithmetic and crossing-trait controls.
module CppLeft {
  import CppRight
  datatype Flag = Flag(b: bool) | Nothing
  datatype Left = Leaf(n: int) | Link(right: CppRight.Right)
  datatype Positive = Positive(n: int) | Other(n: int) {
    invariant n > 10
    witness Positive(17)
  }
  function Value(t: Left): int { match t case Leaf(n) => n case Link(r) => match r case Right(inner) => Value(inner) }
  type PositiveInteger = n: int | n > 0 witness CppRight.Middle + 15
  trait Counter { function Read(): int }
  class Implementation extends CppRight.Counter {
    constructor() { }
    function Read(): int { Start }
  }
  const End: int := 7
  const Start: int := CppRight.Middle + 1
}
module CppRight {
  import CppLeft
  datatype Right = Right(left: CppLeft.Left)
  trait Counter { function Read(): int }
  class Implementation extends CppLeft.Counter {
    constructor() { }
    function Read(): int { Middle }
  }
  const Middle: int := CppLeft.End + 1
}
module CppExtra {
  import A
  import CppLeft
  import CppRight
  method Checks() {
    var huge := 12345678901234567890123456789012345678901234567890;
    var x := CppLeft.Link(CppRight.Right(CppLeft.Leaf(huge)));
    var y := CppLeft.Link(CppRight.Right(CppLeft.Leaf(huge)));
    var z := CppLeft.Link(CppRight.Right(CppLeft.Leaf(huge + 1)));
    print x == y, " ", x != z, " ", |{x, y, z}|, "\n";
    var left: CppLeft.Counter := new CppRight.Implementation();
    var right: CppRight.Counter := new CppLeft.Implementation();
    print left.Read(), " ", right.Read(), "\n";
    var positive := new CppLeft.Positive[1];
    print positive[0].n, "\n";
    var nested := new A.Tree<CppLeft.Positive>[1];
    match nested[0] {
      case Leaf(p) => print p.n, "\n";
      case Node(_) => print -1, "\n";
    }
    var integers := new CppLeft.PositiveInteger[1];
    print integers[0], "\n";
    print {x} !! {z}, " ", {x} !! {y}, "\n";
    print CppLeft.Value(x) == huge, "\n";
    print CppLeft.Flag(true), "\n";
    print huge * huge + 42, "\n";
    print huge / 7, " ", huge % 7, "\n";
    print -huge / 7, " ", -huge % 7, "\n";
    print huge / -7, " ", huge % -7, "\n";
    print -huge / -7, " ", -huge % -7, "\n";
  }
}
