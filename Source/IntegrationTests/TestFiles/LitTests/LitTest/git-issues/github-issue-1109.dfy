// RUN: %testDafnyForEachCompiler "%s"

// Regression (https://github.com/erniecohen/dafny/issues/1109): a "break" out of a labelled "if" statement
// was compiled to a jump to a label that the compiled code did not have.

datatype Color = Red | Green | Blue(n: int)

method If(n: int) returns (r: int)
  ensures r == if n == 6 then 7 else n
{
  r := n;
  label Y: if r == 6 {
    r := 7;
    if r == 7 { break Y; }
    r := 8;
  }
}

method ElseAndTwoLabels(n: int) returns (r: int)
  ensures r == if n < 0 then 0 else if n < 10 then 1 else 2
{
  label A: label B: if n < 0 {
    r := 0;
  } else if n < 10 {
    r := 1;
    if n < 5 { break A; }
    break B;
  } else {
    r := 2;
  }
}

method Alternative(n: int) returns (r: int)
  ensures r == if n < 0 then -1 else 1
{
  r := 1;
  label Y: if
  case n < 0 =>
    r := -1;
    if n < -5 { break Y; }
    r := -1;
  case n >= 0 =>
}

method InLoopAndMatch(c: Color) returns (r: int)
  ensures r == if c == Red then 1 else if c == Green then 2 else 33
{
  r := 0;
  match c
  case Red =>
    label Y: if true {
      r := 1;
      if c == Red { break Y; }
      r := 10;
    }
  case _ =>
    label Y: if true {
      match c
      case Green =>
        r := 2;
        break Y;
      case Blue(_) =>
        for i := 0 to 3
          invariant r == 0 && i <= 1
        {
          if i == 1 { r := 33; break Y; }
        }
    }
}

// The label is also written when no "break" uses it, and here nothing can reach the end of the statement.
method NoBreak(n: int) returns (r: int)
  ensures r == n
{
  label Y: if n < 0 {
    return n;
  } else {
    return n;
  }
}

method Main() {
  var a := If(6); var b := If(3); print a, " ", b, "\n";
  a := ElseAndTwoLabels(-1); b := ElseAndTwoLabels(3); var c := ElseAndTwoLabels(7); print a, " ", b, " ", c, "\n";
  a := Alternative(-9); b := Alternative(-1); c := Alternative(4); print a, " ", b, " ", c, "\n";
  a := InLoopAndMatch(Red); b := InLoopAndMatch(Green); c := InLoopAndMatch(Blue(5)); print a, " ", b, " ", c, "\n";
  a := NoBreak(-9); b := NoBreak(9); print a, " ", b, "\n";
}
