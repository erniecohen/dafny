// Input for ../github-issue-988.dfy: the assertion shown for a frame compares objects of related types, where any class
// is related to a subset type of "object".
class C { var x: int }
type S = o: object | o is C witness *

method Callee(c: C) modifies c { }
method Caller(s: S, c: C) modifies s { Callee(c); } // error: c == s is not known
