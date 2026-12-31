// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

// Labels of "match" statements that cannot be the target of a jump
// (https://github.com/erniecohen/dafny/issues/1123).

module Labels {
  method M(o: int) {
    label L: match o {
      case 1 => continue L; // error: not a loop
      case 2 => label L: { } // error: shadows
      case _ => assert true by { break L; } // error: leaves the proof
    }
    break L; // error: not enclosing
  }
}

module Ghost {
  method M(o: int, ghost g: bool) {
    label L: match o {
      case 1 => if g { break L; } // error: ghost break out of a statement that is not ghost
      case _ => print o;
    }
  }
}
