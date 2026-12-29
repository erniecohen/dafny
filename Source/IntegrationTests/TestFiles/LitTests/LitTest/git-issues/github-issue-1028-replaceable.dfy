// NONUNIFORM: The option for replaceable modules is specific to Python
// RUN: %baredafny run --no-verify --target py --python-reorder-replacements --type-system-refresh --general-traits=datatype "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

replaceable module A {
  trait Tr {
    function V(): int
  }

  type T extends Tr {
    function V(): int
  }

  method Make() returns (t: T)
}

module Client {
  import A

  method Test() {
    var t := A.Make();
    var u: A.Tr := t;
    print u.V(), "\n";
  }
}

// The replacement declares the datatype before the trait that it inherits
module B replaces A {
  datatype T = T(i: int) {
    function V(): int { i }
  }

  method Make ... {
    t := T(7);
  }
}

method Main() {
  Client.Test();
}
