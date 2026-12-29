// RUN: %exits-with 4 %verify --default-function-opacity autoRevealDependencies --rprint "%t.rprint" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %OutputCheck --file-to-check "%t.rprint" "%s"

// Each module stores one path to every declaration that it reaches, and shares it with the modules
// that import it.  The names of these paths appear in the reveal statements that
// autoRevealDependencies inserts, which the resolved program shows.

module Leaf {
  export Hidden provides Value
  export Visible reveals Value
  function Value(): int { 7 }

  module Inner {
    function Deep(): int { 13 }
  }
}

module Left {
  import L = Leaf`Hidden
}

module Right {
  import L = Leaf`Visible
}

// The first path only provides Value, the second reveals it, and the third comes too late.
module Diamond {
  import A = Left
  import B = Right
  import C = Right

  // CHECK-L: lemma ThroughB()
  // CHECK-L: reveal B.L.Value();
  lemma ThroughB()
    ensures B.L.Value() == 7
  {
  }

  // The path is that of the declaration, whichever way the program names it.
  // CHECK-L: lemma ThroughC()
  // CHECK-L: reveal B.L.Value();
  lemma ThroughC()
    ensures C.L.Value() == 7
  {
  }

  module Nested {
    class Box<T, U> {
      static function Eleven(): int { 11 }
    }
  }

  // CHECK-L: lemma ThroughNested()
  // CHECK-L: reveal Nested.Box<int, int>.Eleven();
  lemma ThroughNested()
    ensures Nested.Box<bool, bool>.Eleven() == 11
  {
  }
}

// The same declarations, one import further.
module Client {
  import D = Diamond

  // CHECK-L: lemma Far()
  // CHECK-L: reveal D.Nested.Box<int, int>.Eleven();
  // CHECK-L: reveal D.B.L.Value();
  lemma Far()
    ensures D.B.L.Value() + D.Nested.Box<bool, bool>.Eleven() == 18
  {
  }
}

// A path that reveals is not replaced by a later one that only provides.
module RevealedFirst {
  import B = Right
  import A = Left

  // CHECK-L: lemma Good()
  // CHECK-L: reveal B.L.Value();
  lemma Good()
    ensures B.L.Value() == 7
  {
  }
}

// Two paths, and both only provide Value.
module OnlyProvided {
  import A = Left
  import L = Leaf`Hidden

  // CHECK-L: lemma Bad()
  // CHECK-NOT-L: reveal
  lemma Bad()
    ensures L.Value() == 7 // error
  {
  }
}
