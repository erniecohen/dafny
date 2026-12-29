class C { constructor () { } }

ghost predicate Q(o: object) { true }
type H = o: object | Q(o) witness *

method M(o: object, c: C, s: set<object>) {
  print o is H, "\n"; // error: ghost constraint
  print c is H, "\n"; // error: ghost constraint
  print |set h: H | h in s|, "\n"; // error: ghost constraint
  ghost var b := o is H && c is H;
}
