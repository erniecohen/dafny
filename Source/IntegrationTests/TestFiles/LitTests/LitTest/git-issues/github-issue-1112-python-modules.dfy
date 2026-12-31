// RUN: %testDafnyForEachCompiler --compilers js,py "%s" -- --type-system-refresh=true --general-traits=datatype

// Many file systems ignore the case of the names of files, and each of these modules has a file

module Util {
  function F(): int { 1 }
  datatype D = D(x: int)
}
module util {
  import Util
  function F(): int { 2 + Util.F() }
  datatype D = D(x: int)
}
module UTIL {
  import util
  function F(): int { 3 + util.F() }
}
module copy { function F(): int { 4 } }
module Copy { function F(): int { 5 } }
module COPY { function F(): int { 6 } }

method Main() {
  print Util.F(), " ", util.F(), " ", UTIL.F(), " ", Util.D(1), " ", util.D(2), "\n";
  print copy.F(), " ", Copy.F(), " ", COPY.F(), "\n";
}
