// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// In Java, a "var ... :| ...; ..." expression did not compile if it used a local variable that is assigned more than
// once, or if a "var" or "match" expression in it used one of the variables that it introduces. Every value printed is
// asserted first.

datatype D = P(x: int) | Q

method Main() {
  var n := 3;
  n := n + 1;
  var t := var c, d :| 0 <= c < 6 && 0 <= d < 6 && c == n && d == c + 1; 10 * c + d;
  assert t == 45;
  print t, "\n";

  // the body uses a changed variable, too
  t := var c :| c in {n}; c * n;
  assert t == 16;
  print t, "\n";

  // the introduced variables in "var" and "match" expressions, in the constraint and in the body
  assert n in {1, n} && n - 1 in {n - 1, n} && (var k := n; k == n - 1 + 1);
  t := var c, d :| c in {1, n} && d in {n - 1, n} && (var k := c; k == d + 1); (var k := d; k + c);
  assert t == 7;
  print t, "\n";
  var o := P(2);
  t := var c, d :| 0 <= c < 6 && 0 <= d < 6 && (match o case P(x) => c == x && d == n case Q => false);
    match o case P(x) => 100 * x + 10 * c + d case Q => 0;
  assert t == 224;
  print t, "\n";

  // a bound that depends on an introduced variable
  var s := {n};
  t := var c, d :| c in s && d in (var k := c; {k + n}); (var k := c; k + d);
  assert t == 12;
  print t, "\n";

  // nested, and in a loop where the variable changes
  var i := 0;
  while i < 2
    invariant 0 <= i <= 2
  {
    t := var c :| c in {i + n}; (var d :| d in {c + i}; (var k := d; 10 * c + k));
    assert t == 11 * (i + n) + i;
    print t, "\n";
    i := i + 1;
  }
  var q := Tail(3, 0);
  assert Tail(1, 5) == Tail(0, 6) == 6;
  assert Tail(2, 3) == Tail(1, 5);
  assert q == 6;
  print q, "\n";

  // inside another "var" expression, and in a comprehension
  t := var m := n; (var c :| c in {m + n}; (var k := c; k + m));
  assert t == 12;
  print t, "\n";
  var sq := seq(3, j requires 0 <= j < 3 => var c :| c in {j}; (var k := c; k + j));
  assert sq == [0, 2, 4];
  print sq, "\n";
  var r, u := SuchThat();
  print r, " ", u, "\n";
  n, s, o := 0, {}, Q;
}

// In C#, the expression could not use an out-parameter (error CS1628).
method SuchThat() returns (r: int, t: int)
  ensures r == 4 && t == 8
{
  r := 4;
  t := r + var y :| y == r; y;
}

// The parameters of a tail-recursive function are variables that change
function Tail(n: nat, acc: int): int {
  if n == 0 then acc else Tail(n - 1, acc + var c :| c in {n}; c)
}
