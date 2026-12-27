// A local declared before "new;" may be read after it once it is assigned on every path
// (https://github.com/erniecohen/dafny/issues/809).
type GGG = x: int | x == 5 || x == 7 witness *

trait T extends object {
  var t: GGG
}

class C extends T {
  var f: GGG

  constructor AssignedBefore(g: GGG)
    ensures f == g
  {
    var x: GGG;
    x := g;
    f, t := g, g;
    new;
    f := x;
  }

  constructor AssignedAfter(g: GGG, b: bool) {
    var x: GGG;
    f, t := g, g;
    if b { x := g; }
    new;
    if !b { x := f; }
    f := x;
  }

  // Never read
  constructor Unread(g: GGG) {
    var x: GGG;
    f, t := g, g;
    new;
    t := f;
  }

  // The fields' trackers end at "new;", so fields may be read and assigned after it
  constructor Fields(g: GGG)
    ensures f == t == g
  {
    ghost var x: GGG;
    f, t := g, 5;
    new;
    this.t := this.f;
  }
}
