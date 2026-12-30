// A library with modules whose names differ only in case
module Util { function F(): int { 1 } }
module util { function F(): int { 2 } }
module Library {
  module Part { function F(): int { 3 } }
  module part { datatype D = D(x: int) function F(): int { 4 } }
}
