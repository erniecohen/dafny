// Used by github-issue-875.dfy: an included iterator's body is not audited, like an included method's
include "github-issue-875-assumptions.dfy"

iterator OwnAssume() yields (ghost x: int) {
  assume {:axiom} x == 2;
}
