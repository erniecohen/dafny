// Proves false under --legacy-unchecked-function-stores (https://github.com/erniecohen/dafny/issues/1001).
// The datatype value behind the trait type holds the function.

trait G { function Ap(o: object): int }
datatype W extends G = W(f: object -> int) { function Ap(o: object): int { f(o) } }
class C {
  const g: G
  constructor (g: G) ensures this.g == g { this.g := g; }
}
function K(o: object): int { if o is C then (o as C).g.Ap(o) + 1 else 0 }
method Main() ensures false {
  var w := W(K);
  var c := new C(w);
  assert c.g.Ap(c) == w.Ap(c) == K(c);
  assert K(c) == c.g.Ap(c) + 1;
  print "start\n";
  print K(c), "\n";
}
