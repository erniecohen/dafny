package Foreign

import "dafny"

type tools struct{}
var Tools = tools{}
// Foreign code calls generated siblings in its own package. No import edge
// points back to a separate generated package.
func (tools) Identity(x dafny.Int) dafny.Int { return x.Plus(Companion_G2_Default___.Zero()) }
func (tools) Echo(x G0_Tree) G0_Tree { return x }
func Ping(x dafny.Int) dafny.Int { return x }
func Plain(x dafny.Int) dafny.Int { return x }
func Same(_ dafny.TypeDescriptor, x interface{}) interface{} { return x }
func (*Actual) Value() dafny.Int { return Companion_G2_Default___.Count(dafny.IntOf(13)) }
func (*Owned) Value() dafny.Int { return Companion_G2_Default___.Count(dafny.IntOf(19)) }
