// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

// These constructors get no discriminators, which resolution then does without
datatype Dt = A | B(x: int) | B(y: int)  // error: duplicate constructor name
datatype Et = C | D?(x: int)  // error: constructor name ends with '?'
datatype Ft = E(z: int) | E(z: int) | F(z: int)  // error: duplicate constructor name
datatype Gt = G(y: int) | H(w: int) | G(w: int)  // error: duplicate constructor name
datatype It = I(q: int) | J?(q: int) | K(q: int) | J?(q: int)  // error (twice): constructor name ends with '?'
datatype Lt = L?(z: int) | M(z: int)  // error: constructor name ends with '?'

// A datatype update leaves out the constructors without discriminators, which their names may not denote
function UpdateF(f: Ft): Ft {
  f.(z := 0)
}

method UpdateD(d: Dt) returns (r: Dt) {
  r := d.(y := 3);
}

function UpdateG(g: Gt): Gt {
  g.(w := 0)
}

function UpdateI(i: It): It {
  i.(q := 0)
}

function UpdateL(l: Lt): Lt {
  l.(z := 1)
}
