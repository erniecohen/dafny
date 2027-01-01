// RUN: %testDafnyForEachCompiler --compilers cs,java,js,go,py "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=datatype

// https://github.com/erniecohen/dafny/issues/1114: the C# code of a datatype with one constructor and a field named create called the field.

datatype R = R(create: int)
datatype Generic<X(0)> = Make(create: X, create_Make: int)
codatatype Co = Co(create: int, tail: Co)
function Up(n: int): Co { Co(n, Up(n + 1)) }

method Main() {
  var r := R(3);
  var g := Make(true, 4);
  print r.create, g.create, g.create_Make, Up(5).tail.create, "\n";
  print r.(create := 7), g.(create := false), "\n";
}
