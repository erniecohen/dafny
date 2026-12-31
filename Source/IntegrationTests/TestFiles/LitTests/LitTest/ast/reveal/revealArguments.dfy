// RUN: %exits-with 2 %resolve --reject-hide-reveal-arguments "%s" > "%t"
// RUN: %exits-with 2 %resolve --reject-hide-reveal-arguments --type-system-refresh=true --general-newtypes=true "%s" >> "%t"
// RUN: %exits-with 2 %resolve "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// Without the option, only the type arguments of the two reveal statements are errors.

opaque function F(x: int): int { x + 1 }
function H(x: int): int { x }
opaque function G<T>(x: T): T { x }

class C {
  opaque function M(x: int): int { x }
}

method Arguments(c: C) {
  reveal F(5);
  reveal F(x := 5);
  reveal c.M(1), F();
  hide H(2);
}

method TypeArguments() {
  reveal G<int>;
  reveal G<int>();
  hide G<bool>;
}

method Accepted(c: C) {
  reveal F, F(), C.M, c.M();
  hide H, H();
  reveal G, G();
}
