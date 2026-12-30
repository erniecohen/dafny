// RUN: %testDafnyForEachCompiler --compilers js,py "%s" -- --type-system-refresh=true --general-traits=datatype

// A module with a name that is reserved in JavaScript classes

module protected {
  datatype D = D(x: int, y: int)
}

method Main() {
  print protected.D(3, 4), "\n";
}
