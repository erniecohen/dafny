// RUN: %verify --allow-warnings --type-system-refresh --general-traits=full --general-newtypes "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %verify --allow-warnings --type-system-refresh --general-traits=full --general-newtypes --bprint "%t.bpl" "%s" > "%t.out"
// RUN: %OutputCheck --file-to-check "%t.bpl" "%s"

// Triggers over values of a newtype that extends a trait, https://github.com/erniecohen/dafny/issues/825

trait Tr { }
newtype Pos extends Tr = x: int | x > 0 witness 1

// A trigger does not mention the adjustments of the box of an element, so that it also matches elements of a seq<Tr>
// CHECK-L: { Seq#Index(q#0, i#1) }
lemma Element(q: seq<Pos>, p: Pos)
  requires forall i {:trigger q[i]} | 0 <= i < |q| :: q[i] == p
{
}

// The facts about the inner comprehension are triggered by the box that the elements of the set have
// CHECK-L: { $NewtypeBox(Tag(Tclass._module.Pos()), $Box(x#0)) }
ghost function Nested(n: Pos): set<Pos> {
  set x: Pos | x < n && var m := map j: Pos | j == x :: 0 := j; 0 in m && m[0] == x
}
