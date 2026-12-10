include "git-issue-374-heap-decls.dfy"
class Cell { var x: int }
function Step(n: int): int requires n > 0 { n + 1 }
lemma InvalidKey(c: Cell) { var f := () reads c => map[Step(c.x) := 0].Keys; }
lemma InvalidValue(c: Cell) { var f := () reads c => map[0 := Step(c.x)].Values; }
lemma InvalidItem(c: Cell) { var f := () reads c => imap[0 := Step(c.x)].Items; }
lemma InvalidIndex(c: Cell, maps: seq<map<int, int>>) {
  var f := () reads c => maps[c.x].Keys;
}
lemma MissingReads(c: Cell, d: Cell) {
  var f := () reads c => map[0 := d.x].Items;
}
lemma InvalidRange(c: Cell) {
  var f := () requires 0 in map[Step(c.x) := 0].Keys reads c => 0;
}
lemma InvalidFrame(c: Cell) {
  var f := () requires c.x > 0 reads map[Step(c.x) := c].Values => 0;
}
lemma FormationPrecondition(c: Cell) requires c.x > 0 {
  var f := () reads c => map[Step(c.x) := 0].Keys;
}
lemma InvalidSubset(c: Cell) requires c.x >= 0 {
  var f: () ~> set<nat> := () reads c => map[c.x := 0].Keys;
}
lemma DifferentKeys(c: Cell) {
  var f := () reads c => map[c.x := 0].Keys;
  var g := () reads c => map[c.x + 1 := 0].Keys;
  assert H.Arity0.Pointwise(f, g);
}
lemma DifferentValues(c: Cell) {
  var f := () reads c => map[0 := c.x].Values;
  var g := () reads c => map[0 := c.x + 1].Values;
  assert H.Arity0.Pointwise(f, g);
}
lemma DifferentItems(c: Cell) {
  var f := () reads c => map[0 := c.x].Items;
  var g := () reads c => map[1 := c.x].Items;
  assert H.Arity0.Pointwise(f, g);
}
lemma DifferentRange(c: Cell) {
  var f := () requires c.x in map[1 := 0].Keys reads c => 0;
  var g := () requires c.x in map[2 := 0].Keys reads c => 0;
  assert H.Arity0.Pointwise(f, g);
}
lemma DifferentReads(c: Cell, d: Cell) requires c != d {
  var f := () requires false reads map[c := 0].Keys => 0;
  var g := () requires false reads map[d := 0].Keys => 0;
  assert H.Arity0.Pointwise(f, g);
}
lemma Snapshot(c: Cell) {
  var saved := c.x;
  var f := () reads c => map[c.x := 0].Keys;
  var g := () reads c => map[saved := 0].Keys;
  assert H.Arity0.Pointwise(f, g);
}
lemma mapKeysVacuity(c: Cell) requires c.x > 0 {
  var f := () requires c.x > 0 reads c => map[Step(c.x) := 0].Keys;
  var g := () requires c.x > 0 reads c => map[c.x + 1 := 0].Keys;
  H.Arity0.Extensionality(f, g);
  assert f == g && f() == g();
  assert false;
}
lemma mapValuesVacuity(c: Cell) requires c.x > 0 {
  var f := () requires c.x > 0 reads c => map[0 := Step(c.x)].Values;
  var g := () requires c.x > 0 reads c => map[0 := c.x + 1].Values;
  H.Arity0.Extensionality(f, g);
  assert f == g && f() == g();
  assert false;
}
lemma mapItemsVacuity(c: Cell) requires c.x > 0 {
  var f := () requires c.x > 0 reads c => map[0 := Step(c.x)].Items;
  var g := () requires c.x > 0 reads c => map[0 := c.x + 1].Items;
  H.Arity0.Extensionality(f, g);
  assert f == g && f() == g();
  assert false;
}
lemma imapKeysVacuity(c: Cell) requires c.x > 0 {
  var f := () requires c.x > 0 reads c => imap[Step(c.x) := 0].Keys;
  var g := () requires c.x > 0 reads c => imap[c.x + 1 := 0].Keys;
  H.Arity0.Extensionality(f, g);
  assert f == g && f() == g();
  assert false;
}
lemma imapValuesVacuity(c: Cell) requires c.x > 0 {
  var f := () requires c.x > 0 reads c => imap[0 := Step(c.x)].Values;
  var g := () requires c.x > 0 reads c => imap[0 := c.x + 1].Values;
  H.Arity0.Extensionality(f, g);
  assert f == g && f() == g();
  assert false;
}
lemma imapItemsVacuity(c: Cell) requires c.x > 0 {
  var f := () requires c.x > 0 reads c => imap[0 := Step(c.x)].Items;
  var g := () requires c.x > 0 reads c => imap[0 := c.x + 1].Items;
  H.Arity0.Extensionality(f, g);
  assert f == g && f() == g();
  assert false;
}
