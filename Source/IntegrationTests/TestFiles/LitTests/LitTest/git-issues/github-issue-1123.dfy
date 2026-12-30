// RUN: %testDafnyForEachCompiler "%s"

// Regression (https://github.com/erniecohen/dafny/issues/1123): a "break" out of a labelled "match" statement was
// rejected, because the label was not part of the statement.

datatype Shape = Dot | Line(n: int) | Pair(a: Shape, b: Shape)

method Literals(o: int) returns (r: int)
  ensures r == if o == 1 then 1 else if o == 2 then 5 else 2
{
  r := 0;
  label L: match o {
    case 1 => r := 1; if r == 1 { break L; } r := 9;
    case 2 => r := 5;
    case _ => r := 2;
  }
}

method Nested(s: Shape) returns (r: int)
  ensures s.Pair? && s.a.Line? && s.b.Line? ==> r == if s.a.n < s.b.n then s.a.n else s.b.n
  ensures s == Pair(Dot, Dot) ==> r == 100
{
  r := -1;
  label A: label B: match s {
    case Pair(Line(x), Line(y)) =>
      r := x;
      label Inner: match x < y {
        case true => break B;
        case false => if x == y { break Inner; } r := y; break A;
      }
      assert x == y;
    case Dot =>
    case Pair(Dot, _) | Pair(_, Dot) => r := 100;
    case _ =>
      var i := 0;
      while true invariant 0 <= i <= 3 decreases 3 - i {
        if i == 3 { break A; }
        i := i + 1;
        r := i;
      }
  }
}

method InLoop(n: nat) returns (sum: int) {
  sum := 0;
  label Loop: for i := 0 to n {
    label M: match i % 4 {
      case 0 => continue;
      case 1 => if i > 4 { break M; } sum := sum + 10;
      case 2 => continue Loop;
      case _ => if i > 8 { break Loop; } sum := sum + 100;
    }
    sum := sum + 1;
  }
}

// A label also names a state.
class Cell { var f: int constructor () { f := 0; } }
method OldAt(c: Cell, b: bool) modifies c ensures c.f == old(c.f) + 1 {
  label Before: match b {
    case true => c.f := c.f + 1; break Before;
    case false => assert c.f == old@Before(c.f); c.f := c.f + 1;
  }
  assert c.f == old@Before(c.f) + 1;
}

method Main() {
  for i := 1 to 4 { var r := Literals(i); print r, " "; }
  var a := Nested(Pair(Line(2), Line(3)));
  var b := Nested(Pair(Line(3), Line(2)));
  var c := Nested(Pair(Line(4), Line(4)));
  var d := Nested(Pair(Dot, Dot));
  var e := Nested(Line(7));
  var f := Nested(Dot);
  print a, " ", b, " ", c, " ", d, " ", e, " ", f, "\n";
  var s := InLoop(20);
  var o := new Cell(); OldAt(o, true); OldAt(o, false);
  print s, " ", o.f, "\n";
}
