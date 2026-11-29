// The automatic-extensionality option activates arrow translation even when
// additional axioms are absent. Collection-result selection must remain inert.
lemma Probe() {
 var f: int -> map<int, int> := n => map[0 := n];
 assert f == f;
}
