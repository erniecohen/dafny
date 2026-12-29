// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 --compilers cs,java,js,go "%s"

// Go: names that differ only in capitalization, where a class comes before its trait

class ExtendsUpper extends Upper {
  const d: int := 13
  constructor() {}
  function c(): int { 14 }
  function D(): int { 15 }
}

trait Upper {
  const C: int := 16
  function c(): int
  function D(): int
}

method Main() {
  var u := new ExtendsUpper();
  var up: Upper := u;
  print u.d, " ", u.c(), " ", u.D(), " ", u.C, " ", up.c(), " ", up.D(), " ", up.C, "\n";
}
