// RUN: %testDafnyForEachCompiler --compilers cs,java,go,js,py "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=datatype

// https://github.com/erniecohen/dafny/issues/1144: in C#, Java and Python, every test for a constructor was false for a value of a
// codatatype that was not computed yet.

codatatype Stream = Cons(head: int, tail: Stream) | Nil
codatatype Option<T> = Some(value: T, next: Option<T>) | None

function Up(n: int): Stream { Cons(n, Up(n + 1)) }

function Down(n: nat): Stream {
  if n == 0 then Nil else Cons(n, Down(n - 1))
}

function Same<T>(value: T): Option<T> { Some(value, Same(value)) }

method Describe(s: Stream) {
  match s
  case Cons(x, _) => print "Cons ", x, "\n";
  case Nil => print "Nil\n";
}

method Main() {
  // A lazy value
  var tail := Up(3).tail;
  assert tail == Up(4) == Cons(4, Up(5));
  assert tail.Cons? && !tail.Nil?;
  print tail.Cons?, " ", tail.Nil?, "\n";
  Describe(tail);
  print if tail.Cons? then tail.head else 0, "\n";

  // The value is the same after it was computed
  print tail.Cons?, " ", tail.Nil?, " ", tail.tail.tail.Cons?, "\n";

  // A value that is not lazy
  var up := Up(3);
  print up.Cons?, " ", up.Nil?, "\n";
  Describe(up);

  // The end of a finite value
  var rest := Down(2);
  for i := 0 to 3 {
    Describe(rest);
    if rest.Cons? {
      rest := rest.tail;
    }
  }
  Describe(Down(0));
  var one := Down(1);
  assert one == Cons(1, Down(0));
  print one.tail.Cons?, " ", one.tail.Nil?, "\n";

  // With a type parameter
  var next := Same(true).next;
  assert next == Same(true) == Some(true, Same(true));
  print next.Some?, " ", next.None?, " ", next.value, "\n";
}
