include "git-issue-374-reference-preconditions-decls.dfy"
function Quotient(i: int): int
  requires i != 0
{ 10 / i }
function Mark<T(!new)>(x: T): T { x }
