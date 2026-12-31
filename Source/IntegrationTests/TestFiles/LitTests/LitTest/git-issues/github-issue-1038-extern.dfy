// RUN: %testDafnyForEachCompiler --compilers java,js,go,py "%s" -- --type-system-refresh=true --general-traits=datatype --allow-external-contracts
// NONUNIFORM: C# does not allow a class with a member of the same name

// Existing target code may call the members of the trait, so they keep their names, and the classes follow
trait T {
  function {:extern "K"} K(): int
  function {:extern "Out"} Ext(): int
  method {:extern} E()
}

class K extends T {
  constructor () {}
  function K(): int { 1 }
  function Ext(): int { 2 }
  method E() { print "E of K\n"; }
}

class Ext extends T {
  constructor () {}
  function K(): int { 3 }
  function Ext(): int { 4 }
  method E() { print "E of Ext\n"; }
}

class E extends T {
  constructor () {}
  function K(): int { 5 }
  function Ext(): int { 6 }
  method E() { print "E of E\n"; }
}

method Main() {
  var k := new K();
  var x := new Ext();
  var e := new E();
  var ts: seq<T> := [k, x, e];
  for i := 0 to 3 {
    print ts[i].K(), " ", ts[i].Ext(), " ";
    ts[i].E();
  }
}
