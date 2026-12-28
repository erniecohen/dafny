// RUN: %exits-with 2 %verify --type-system-refresh "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

type A = x | x == a // error: cycle
const a: A := 2

type B = x | x == FB() // error: cycle
const b := FB()
function FB(): B

const c0 := c1 // error: cycle
const c1 := c0

newtype D = x | x == d // error: cycle
const d: D := 2

newtype E = x | x == FE() // error: cycle
const e := FE()
function FE(): E

newtype F = x | x == f()
function f(): F

const g := g // error: cycle

datatype H = H1(m: int) | H2(m: HN)
newtype HN = x | x < H.H1(5).m // error: cycle

function FJ(a: J, b: int): int { 0 } // error: cycle
type J = x | FJ(x, 0) == 0

type K = x | FK(x, 0) == 0 // error: cycle
function FK(a: K, b: int): int { 0 }

greatest predicate PL(a: L, b: int) { true } // error: cycle
type L = x | PL#[3](x, 0)

lemma LO(a: O, b: int) { } // error: cycle
type O = x | (LO(x, 0); true)

greatest lemma LQ(a: Q, b: int) { } // error: cycle
type Q = x | (LQ#[3](x, 0); true)

// the signature of a prefix predicate or lemma is resolved on demand, with that of its extreme predicate or lemma
type M = x | CM.PM#[3](x)
ghost const n := CN.PN#[3](5)
type R = x | (CR.LR#[3](x); true)
class CM { static greatest predicate PM(a: int) { true } }
class CN { static least predicate PN(a: int) { true } }
class CR { static greatest lemma LR(a: int) { } }
