// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/942): a datatype with a destructor that has the name of the datatype
// crashed or did not compile in Python, JavaScript, Go and Rust.

datatype Cell = Mk(Cell: int, n: int)

// The constructor has that name as well
datatype pair = pair(pair: int, n: int)

// Several constructors share the destructor, and the datatype has type parameters
datatype Tree<T> = Leaf | Node(Tree: T, left: Tree<T>) | Other(Tree: T)

// Control: no destructor has the name of the datatype
datatype Plain = Plain(cell: int, n: int)

method Main() {
  var c := Mk(1, 2);
  assert c.Cell == 1;
  print c.Cell, " ", c == Mk(1, 2), " ", c == Mk(2, 2), " ", c, "\n"; // 1 true false
  var c' := c.(Cell := 5);
  assert c' == Mk(5, 2);
  print c', " ", c' == Mk(5, 2), " ", |{c, c', Mk(1, 2)}|, "\n"; // true 2
  match c {
    case Mk(a, b) => print a, b, "\n"; // 12
  }
  var d := pair(1, 2);
  print d.pair, " ", d, " ", d == pair(1, 2), " ", d.(pair := 3), "\n"; // 1 pair(1, 2) true pair(3, 2)
  var t := Node('a', Leaf);
  var u := Other('b');
  assert t.Tree == 'a' && u.Tree == 'b';
  print t.Tree, u.Tree, " ", t == Node('a', Leaf), " ", t.left.Leaf?, "\n"; // 'a''b' true true
  var p := Plain(1, 2);
  print p.cell, " ", p, " ", p.(cell := 3) == Plain(3, 2), "\n"; // 1 true
}
