// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/943): forall statements, map comprehensions and quantifiers over
// characters did not compile in Java. Every value printed is asserted first, or follows from the comment beside it.

class Letter {
  var d: char
}

method Reverse<T>(a: array<T>)
  modifies a
  ensures forall i :: 0 <= i < a.Length ==> a[i] == old(a[a.Length - 1 - i])
{
  forall i | 0 <= i < a.Length {
    a[i] := a[a.Length - 1 - i];
  }
}

method ReverseRows<T>(a: array2<T>)
  modifies a
  ensures forall i, j :: 0 <= i < a.Length0 && 0 <= j < a.Length1 ==> a[i, j] == old(a[i, a.Length1 - 1 - j])
{
  forall i, j | 0 <= i < a.Length0 && 0 <= j < a.Length1 {
    a[i, j] := a[i, a.Length1 - 1 - j];
  }
}

// Each forall statement needs temporary storage
method ForallStatements() {
  var a := new char[3] ['a', 'b', 'c'];
  forall i | 0 <= i < 3 {
    a[i] := a[2 - i];
  }
  assert a[..] == ['c', 'b', 'a'];
  print a[..], "\n"; // cba
  var o, p := new Letter, new Letter;
  o.d, p.d := 'o', 'p';
  forall x | x in {o, p} {
    x.d := if x == o then p.d else o.d;
  }
  assert o.d == 'p' && p.d == 'o';
  print o.d, p.d, "\n"; // 'p''o'
  var m := new char[2, 2]((i, j) => if i == j then 'x' else 'y');
  forall i, j | 0 <= i < 2 && 0 <= j < 2 {
    m[i, j] := m[i, 1 - j];
  }
  assert m[0, 0] == 'y' && m[0, 1] == 'x';
  print m[0, 0], m[0, 1], "\n"; // 'y''x'
  // Control: other element types
  var b := new int[3](i => i);
  forall i | 0 <= i < 3 {
    b[i] := b[2 - i];
  }
  print b[..], "\n"; // [2, 1, 0]
}

method TypeParameters() {
  var a := new char[3] ['a', 'b', 'c'];
  Reverse(a);
  assert a[0] == 'c' && a[1] == 'b' && a[2] == 'a';
  print a[..], "\n"; // cba
  var b := new int[3](i => i);
  Reverse(b);
  print b[..], "\n"; // [2, 1, 0]
  var c := new bv8[2](i => if i == 0 then 200 else 1);
  Reverse(c);
  print c[0] == 1, " ", c[1] == 200, "\n"; // true true
  var d := new char[1, 2]((i, j) => if j == 0 then 'x' else 'y');
  ReverseRows(d);
  assert d[0, 0] == 'y' && d[0, 1] == 'x';
  print d[0, 0], d[0, 1], "\n"; // 'y''x'
}

method Comprehensions() {
  var m := map c | c in "abc" :: c := 1;
  var n := map i {:nowarn} | i in {1, 2} :: i := 'x';
  var o := map c | c in "abc" :: c := c;
  assert m['a'] == 1 && n[1] == 'x' && o['b'] == 'b';
  print m['a'], n[1], o['b'], " ", |m|, "\n"; // 1'x''b' 3
}

method Quantifiers() {
  var s := "hello";
  assert s[4] == 'o';
  print exists c {:nowarn} :: c == 'o' && c in s, " ", exists c {:nowarn} :: c == 'x' && c in s, "\n"; // true false
  var t := set c {:nowarn} | c == 'l' && c in s;
  assert s[2] == 'l';
  assert t == {'l'};
  print |t|, " ", 'l' in t, "\n"; // 1 true
  // Control: the characters come from a set
  print exists c {:nowarn} :: c in {'o'} && c in s, "\n"; // true
}

method Main() {
  ForallStatements();
  TypeParameters();
  Comprehensions();
  Quantifiers();
}
