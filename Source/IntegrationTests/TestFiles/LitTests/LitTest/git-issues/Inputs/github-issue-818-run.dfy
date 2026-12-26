// Used by github-issue-818.dfy: a program that verifies under --legacy-assumed-inhabitants although its
// assertions do not hold when it runs (https://github.com/erniecohen/dafny/issues/818).
type Empty = x: int | false witness *

method Pattern() returns (r: int)
  ensures r == 1
{
  var (a: Empty, b: int) := (0, 1);
  r := 0;
}

method Default(e: Empty := 0) returns (r: int)
  ensures r == 1
{
  r := 0;
}

method Guard() returns (r: int)
  ensures r == 1
{
  ghost var g := 0;
  if x: Empty {:nowarn} :| x == 3 {
    g := 1;
  }
  r := 0;
}

method Main() {
  var p := Pattern();
  var g := Guard();
  assert p == 1 && g == 1;
  print "p = ", p, ", g = ", g, "\n";
  var d := Default();
  assert d == 1;
  print "d = ", d, "\n";
}
