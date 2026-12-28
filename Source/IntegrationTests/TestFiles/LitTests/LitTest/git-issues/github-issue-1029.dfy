// RUN: %testDafnyForEachCompiler --compilers cs,java,js,go,py "%s" -- --type-system-refresh=true --general-traits=datatype

// Two traits can declare members whose names differ only in the case of the first letter.
trait Constant {
  const c: int
}

trait Func {
  function C(): int
}

class Both extends Constant, Func {
  constructor () {
    c := 1;
  }
  function C(): int { 2 }
}

method Constants() {
  var k := new Both();
  var a: Constant := k;
  var b: Func := k;
  var f := b.C;
  print k.c, " ", k.C(), " ", a.c, " ", b.C(), " ", f(), "\n";
}

// Mutable fields, functions by method, methods with a body, constants with a value
module Lower {
  trait Members<X> extends object {
    var field: X
    function name(x: X): X { x } by method { return x; }
    method run() { print "run "; }
    const value := "value"
  }
}

module Upper {
  trait Members extends object {
    var Field: string
    function Name(): string
    method Run()
    const Value := "Value"
  }
}

module Client {
  import Lower
  import Upper

  // A trait inherits the members as well
  trait All extends Lower.Members<int>, Upper.Members {
    method Show() {
      print field, " ", Field, " ", name(5), " ", Name(), " ", value, " ", Value, " ";
      run();
      Run();
    }
  }

  class C extends All {
    constructor () {
      field, Field := 3, "Field";
    }
    function Name(): string { "Name" }
    method Run() { print "Run\n"; }
  }

  class D extends Upper.Members, Lower.Members<bool> {
    // These names clash with the inherited ones, too
    const show := 7
    method Show() { print show, "\n"; }
    constructor () {
      field, Field := true, "";
    }
    function Name(): string { "D" }
    method Run() { print "Run D\n"; }
  }

  method Test() {
    var c := new C();
    c.Show();
    c.field, c.Field := c.field + 1, c.Field + "!";
    var lower: Lower.Members<int> := c;
    var upper: Upper.Members := c;
    print lower.field, " ", upper.Field, " ", lower.name(6), " ", upper.Name(), " ", lower.value, " ", upper.Value, " ";
    lower.run();
    upper.Run();
    lower.field := 8;
    upper.Field := "new";
    c.Show();
    var d := new D();
    print d.field, " ", d.name(false), " ", d.Name(), " ", d.value, " ", d.Value, " ";
    d.run();
    d.Run();
    d.Show();
  }
}

// Datatypes
trait Size {
  function size(): int
}

trait SizeName {
  const Size := "Size"
}

datatype Tree extends Size, SizeName = Leaf | Node(left: Tree, right: Tree) {
  function size(): int {
    if Leaf? then 1 else 2
  }
}

method Datatypes() {
  var t := Node(Leaf, Node(Leaf, Leaf));
  var s: Size := t;
  var n: SizeName := t;
  print t.size(), " ", t.Size, " ", s.size(), " ", n.Size, "\n";
}

// The parameters of a constructor
datatype Pair<X> = Pair(x: X, X: X) | Single(x: X) | None

method Fields() {
  var p := Pair(1, 2);
  print p.x, " ", p.X, " ", p, " ", p.(X := 3), " ", Single(4).x, " ", p == Pair(1, 2), " ", p == Pair(1, 3), "\n";
  match p
  case Pair(a, b) => print a, " ", b, "\n";
  case _ =>
}

method Main() {
  Constants();
  Client.Test();
  Datatypes();
  Fields();
}
