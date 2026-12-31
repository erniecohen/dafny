module Util {
  function F(): int { 1 }
}
module util {
  import Util
  function F(): int { 2 + Util.F() }
}
module copy {
  import util
  datatype D = D(x: int)
  function F(): int { 3 + util.F() }
}
