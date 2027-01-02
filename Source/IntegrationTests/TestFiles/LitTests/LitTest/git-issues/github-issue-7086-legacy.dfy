// RUN: %testDafnyForEachResolver "%s" -- --legacy-heap-assumptions

// The old rules accept this program, which is wrong

class C { var f: int }

method Pattern(d: C)
  ensures false
{
  label L:
  var c := new C;
  ghost var b := old@L(assert false by { var (y, z) := (c, 0); } d.f);
}
