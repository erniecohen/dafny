# Integer bitwise references and newtype frontend (issue 193)

`--integer-bitwise` is disabled by default. It installs the ghost class
`IntegerBitwiseModel` and its explicit one-step unfold lemmas. On explicitly
width-qualified integer newtypes it enables the six basic bitwise operators,
`RotateLeft`, `RotateRight`, `bit` and `PopCount`. The optional native companions
supply checked conversion, Boolean, arithmetic, shift, rotation, bit-query and
population-count bridges. Runtime coverage and target-specific restrictions are
described in the backend sections below. The independent `--additional-axioms`
option does not expose this public interface.

Include `Source/DafnyStandardLibraries/optional/IntegerBitwiseCompiler.dfy` for
`Std.Arithmetic.IntegerBitwiseCompiler`, the checked consumer interface. This
source-only companion is outside the packaged standard library. Its range and
algebra contracts are proved, rather than installed as compiler assumptions.
The original M1 model and separate digit adapter remain ordinary Dafny sources.

## Definition and identity boundary

`AST/Types/IntegerBitwiseReferences.cs` is the canonical definition description.
It constructs fully resolved functions and lemmas in `_System`; it parses no
privileged source and discovers no intrinsics by a user name or attribute.
The raw functions return `int` and have no range contracts or bodies. Normal
bodyless-function lowering gives their fixed backend symbols, such as
`_System.IntegerBitwiseModel.andNat`. These are uninterpreted functions, not
recursive prelude bodies. Normal lemma-call lowering checks arguments and
preconditions and assumes the one defining equality in the installed unfold
lemma's contract. It neither recurses into fresh applications nor reveals user
functions. No globally quantified recurrence is installed.

The source spelling is an ordinary resolution binding to the compiler-owned
objects. A user may shadow that spelling, but then receives ordinary source
semantics; its declaration cannot replace the installed object. The compiler
signatures are reconstructed from the installed compiler on `.doo` reload.
`integer-bitwise` is a Global option with `OptionLibraryImpliesLocalError`:
an enabled library requires an enabled client. Its manifest also binds the reference
ABI to the full Dafny product version, including the fork revision. A missing or
different binding requires rebuilding the library: the numeric file version alone
is shared by fork revisions and cannot identify the installed equations. Disabled
libraries retain the existing manifest and compatibility path. Source and library
contents do not authenticate new compiler declarations.

Local declarations and opened imports retain their ordinary bindings, including
unqualified names inside an off-built library loaded by an enabled client. The
compiler identity recognizes both the nullable class and its non-null view.
Availability checks use the declaring module's option mode and the parsed file's
recorded mode. File provenance matters because the default module can combine
enabled client declarations with off-built library declarations. References to
the compiler-owned class, including types and static receivers, are rejected in
off-mode declarations; this check also traverses library bodies and signatures.

The following mapping is exact. Width `n` is `nat`; all other inputs and every
raw result are `int`. Arguments retain the M1 order.

| M1 function | Raw function | One-step lemma | Foundation proof |
|---|---|---|---|
| `P(n)` | `IntegerBitwiseModel.P(n)` | `unfoldP` | `Power` |
| `norm(n,a)` | `IntegerBitwiseModel.norm(n,a)` | `unfoldNorm` | `Normalize` |
| `andNat(n,a,b)` | `IntegerBitwiseModel.andNat(n,a,b)` | `unfoldAnd` | `And` |
| `notNat(n,a)` | `IntegerBitwiseModel.notNat(n,a)` | `unfoldNot` | `Not` |
| `orNat(n,a,b)` | `IntegerBitwiseModel.orNat(n,a,b)` | `unfoldOr` | `Or` |
| `xorNat(n,a,b)` | `IntegerBitwiseModel.xorNat(n,a,b)` | `unfoldXor` | `Xor` |
| `andNotNat(n,a,b)` | `IntegerBitwiseModel.andNotNat(n,a,b)` | `unfoldAndNot` | `AndNot` |
| `shlNat(n,a,k)` | `IntegerBitwiseModel.shlNat(n,a,k)` | `unfoldShl` | `LeftShift` |
| `shrNat(n,a,k)` | `IntegerBitwiseModel.shrNat(n,a,k)` | `unfoldShr` | `RightShift` |
| `rolNat(n,a,k)` | `IntegerBitwiseModel.rolNat(n,a,k)` | `unfoldRol` | `LeftRotate` |
| `rorNat(n,a,k)` | `IntegerBitwiseModel.rorNat(n,a,k)` | `unfoldRor` | `RightRotate` |
| `popNat(n,a)` | `IntegerBitwiseModel.popNat(n,a)` | `unfoldPop` | `Population` |

`bitsNat`, `value`, `bit`, `count`, `flip` and `zipAnd` remain ordinary checked
sequence definitions. There is no trusted sequence reference interface.

## Model and bootstrap argument

Interpret each new UF by the corresponding M1 total integer function. Its
one-step equation is precisely that function's body, with ordinary lets inlined.
`P`, `andNat` and `popNat` recur only at `n-1` in the positive-width branch.
The other functions form the same acyclic dependency graph as M1. Negative
integer arguments use Euclidean division/remainder; shifts outside `0 <= k < n`
return zero, rotations at width zero return zero, and positive-width rotations
reduce the count modulo `n`. These branches guard every partial source expression.
This interpretation satisfies all twelve equations together, and extends the
integer part of a model of the pre-existing theory.

The unfold contracts retain source-definedness premises: normalization requires
`P(n)>0`; active left shifts require `P(n)>0`; active right shifts require
`P(k)>0`; positive-width rotations require the powers used as denominators to
be positive. Width zero and inactive shifts require no such premises. The
foundation proves power agreement by induction first, then uses M1 positivity to
discharge those premises. AND and population agreement use induction at raw
signatures. Other agreements follow their exact defining dependencies. None of
these proof targets uses the later consumer range contracts. The independent
`IntegerBitwiseCompilerFoundation.dfy` input includes only M1 and those twelve
proofs; it is checked separately with every included body before the consumer
file is checked. The wrappers then prove range from agreement with M1, and transport M1's checked laws by equality.

This is a trusted **definitional rule**, not a soundness repair and not an
additional-axioms bridge. It therefore ships behind its own opt-in language option,
as selected in [the design](design/193-bitwise-integers.md#64-canonical-reference-functions-and-packaging).
Both options off constructs no new builtin and preserves the existing path.

## Checks and scope

`issue193-fixed-references.py` checks the actual emitted Boogie equalities against
M1's bodies, failing on unsupported syntax. It independently checks the companion
foundation together with included M1 bodies, then the consumer bodies, and runs
false and wrong-result controls with the defining facts active. `--full` additionally transports the existing M1 law calls and
symbolic width clients. Positive/bootstrap scopes have a 2,000,000-RU ceiling;
negative controls have a 200,000-RU ceiling. Warnings, resource exhaustion,
unexpected diagnostics or missing logged scopes fail the check.

The independent U/I cross-product checks fixed-reference availability alongside
the existing user-arithmetic option, ordinary functions with misleading bitwise
names, and existing Boolean/bitvector intrinsics. Neither flag enables the other.
The user-operator prototype requires the refreshed resolver; its legacy rejection
is checked explicitly. The frontend controls below exercise integer-newtype capability, count/result
checks and rejection of unsupported uses on actual source operators.

`unfold-slices.py` constructs finite integer-only SMT slices from those actual
emitted equations and a recursively evaluated M1 interpretation. It checks SAT
and sensitivity to changing each equation's right-hand side by one. These finite
slices do not assert SAT of the unsliced erased prelude or of a negated VC.

All results remain backend-qualified as required by
[issue 284](https://github.com/erniecohen/dafny/issues/284): the guarded-character
repair and canonical-map-payload repair are present in predecessor
`81062e7df6eecd9d73a0671abd83206d13b67893`, including repair commit
`0c8ce6f0b820f945b87de0b049d4b42011727425`, with
Boogie `3.5.5-review.dcd726f6`. The wider erased collection/boxing/handle theory
has no whole-theory closure proof here. This extension argument and the controls
do not establish unconditional consistency of that underlying theory.

## Integer-newtype frontend

This frontend milestone depends on PR 532. The source operators `&`, `|`, `^`,
`!`, `<<` and `>>` on a revealed `newtype {:bitWidth N} T` lower respectively to
`andNat`, `orNat`, `xorNat`, `notNat`, `shlNat` and `shrNat`, with the literal N
and operands converted to mathematical integers. An ordinary conversion back
to T checks its entire predicate, including inherited subset/newtype constraints.
There is no assumed closure or automatic range contract. Clients may call the
independently checked foundation and M1 range lemmas before an operation.
An operator in a specification also needs its membership checks justified in
that specification's well-formedness context.

Both resolvers accept the surface. The source count must satisfy `0 <= k <= N`,
including for bitvector counts; an ordinary checked assertion precedes the
shift reference call. Counts zero and N are legal; a shift by N yields zero
by the existing M2 definition, rather than by host count masking. Binary operands
and the result have the same nominal newtype. Type synonyms retain that identity;
distinct nested newtypes need their own annotation. Opaque exports expose no
capability. Newtypes with member invariants remain excluded from this milestone.
Malformed width attributes are diagnosed only with the feature enabled.

Width validation uses the existing resolved integer-bound discovery, including
implied base-type constraints. Its result must establish a nonnegative interval
below 2^N. It does not select a native carrier or rely on native-type annotations.
The compiler does not infer width from the interval. Attribute arguments are
positive integer literals. The interval comparison uses bit lengths so a large
width annotation does not allocate a correspondingly large power of two.

**Definitional model argument.** Interpret each reference by the M1 function as
above, and each source operator by that function at its annotation's width.
For AND, OR and XOR the unsigned operands are their finite N-digit expansions;
for complement use the N-digit complement. The existing M1 correspondence and
range lemmas prove those interpretations agree. For left/right shift use the
M1 shift interpretation at a checked count in [0,N], including the zero-valued
N endpoint. Each lowered term is exactly its reference application followed
by an identity conversion on integers. That conversion introduces T only after
checking its complete predicate. The count assertion introduces its conclusion
only after proving it. These are source definitions and checks, with no new
prelude formulas, trusted declarations, global recurrences, assumed range facts,
or native-BV bridge. They extend the same qualified model described above.

`IntegerBitwiseSyntaxExpr` retains source notation for serialization and formatting.
After inference, before the call graph and ghost checks, its semantic child is
an ordinary call/conversion (and a checked count assertion for shifts). Later
visitors therefore do not receive an integer under a BV opcode. Constant folding
cannot mistake semantic width for `AsBitVectorType.Width`; the opaque reference
call remains opaque. Clones use the standard resolved-child/type substitution;
source and `.doo` reload rebuild the selection from recorded options and visible
declarations. Off-built files cannot acquire the surface or width capability
from an enabled client, including in the merged default module. No source name
or attribute can replace the compiler-owned target. The reference call remains
the verifier meaning in compiled contexts as well.
These six source operators use the backend-specific lowerings documented below.
Targets without an integer-newtype lowering reject compiled uses explicitly.

`issue193-newtype-operators.py` verifies actual source clients against M1 at widths
8, 16, 32 and 64, checks live false assertions with every definition active, and
rejects missing range proofs, strict-predicate violations, invalid counts,
invalid width declarations, mixed nominal types and opaque capability. It
preserves existing BV and Boolean intrinsics. Negative controls must
finish within 200,000 RU; exhaustion is never accepted. The existing M2
foundation/emission controls remain separate gates.

## Checked native Boolean bridges

Include `Source/DafnyStandardLibraries/optional/IntegerBitwiseNative.dfy` with
`--integer-bitwise` to use `Std.Arithmetic.IntegerBitwiseNative8`, `16`, `32`
and `64`. The suffix selects the native `bvN` type. These ordinary ghost
lemmas work with `--additional-axioms` off. No collector, new prelude formula,
compiler assumption or globally installed bridge is added. Including the file
is explicit; the packaged standard library and all existing compiler inputs
are unchanged.

Each module exports `RoundTrip(a)` for `0 <= a < 2^N`, `InverseN(x)`, and
`And(x,y)`, `Not(x)`, `Or(x,y)`, `Xor(x,y)` and `AndNot(x,y)`. For example,
`And` proves `(x & y) as int == IntegerBitwiseModel.andNat(N,x as int,y as int)`.
Call the corresponding checked foundation lemma to transport the result to M1.
For integer inputs call `RoundTrip` first, then apply the Boolean bridge to the
checked conversions. Width-zero and other native widths are outside this API.
The existing checked cast still enforces its destination range; nothing here
makes a cast wrap or presumes closure of a stricter integer newtype predicate.

### Model argument for every checked rule

Fix `M = 2^N`, interpret a native word as its unsigned little-endian weighted
sum `U`, and interpret the compiler references by M1 as above. All following
rules are proved from the existing theory and finite M2 definitions. Their
model arguments explain the proof decomposition; they are not new axioms.

| Checked rules | Model and proof |
|---|---|
| `WidenN`, `WidenTo64` | Zero extension adds only zero high digits, preserving `U`. The smaller-word AND adapters use the same fact for both operands and their result. |
| `AddN` | Widen both words by one bit. Their sum is below `2M`, so native addition in that wider sort equals `U(a)+U(b)`. |
| `NoOverflowN` | Its checked premise equates the widened sum with the zero extension of the narrow sum. Substitute the widening and addition equations. The premise excludes carry out of the original width. |
| `Split64`, `DigitSplit64` | Write `x = 2h+l` with `h=x>>1`, `l=x&1`. Both narrow additions in the reconstruction fit. The low digit is zero or one, so Euclidean uniqueness gives `U(h)=U(x)/2` and `U(l)=U(x)%2`. Smaller copies of these support lemmas have the identical argument. |
| `NextN`, `Successor` | Excluding the all-ones word excludes the only overflowing increment. Checked addition gives `U(p+1)=U(p)+1`; substitute the stated integer value in `Successor`. |
| `InverseN` | Converting the unsigned weighted sum of a word back to its native width reconstructs exactly those digits. This inverse is checked against the existing native theory. |
| `RoundTrip` | Induction on nonnegative `a`. Zero is immediate. Reconstruct the preceding word by induction; it is not all ones because `a<M`. Its checked successor has value `a`; the native inverse identifies that successor with the checked cast of `a`. No integer round-trip axiom is used. |
| `Zero64` | A sum of nonnegative binary digits is zero exactly when every digit is zero. |
| `AndStep64` | Native AND commutes with removing the low digit; its low digit is one exactly when both operand low digits are one. Apply the checked digit decomposition to its result. |
| `AndPrefix64`, `AndRecurrence` | At width zero the range premises force both operands to zero. At positive width the checked digit equations divide each operand by two, satisfying the smaller range. Induction and one finite defining equation give the exact integer AND recurrence. The smaller native adapters zero-extend into this proof at their original semantic width. |
| `Power` | Explicit finite evaluations of the terminating M1 power recurrence, followed by the checked M2 power-agreement theorem, give the literal modulus for each supported width. |
| `NativeNot`, `Not` | Each complemented digit contributes with the original digit exactly once to `M-1`. Their widened native sum therefore equals `M-1`; checked addition proves subtraction from that value. For unsigned input, normalization is identity, giving the exact M2 complement definition. |
| `Or` | Native De Morgan identity is checked, then the checked complement and AND bridges instantiate the M2 OR definition. |
| `Xor` | The checked native identity `x^y == (x|y)&!(x&y)`, the preceding bridges, and the finite M2 XOR equation give the result. |
| `AndNot` | Apply checked complement to the second operand and checked AND to the pair, then instantiate the finite M2 ANDNOT equation. |

All recursive proof calls decrease a natural number. Every helper has a body;
there is no new bodyless declaration, `assume`, `{:axiom}` or `{:verify false}`.
No rotation operator is used, so these proofs introduce no reachability of the
rotation rewrite discussed in issue 147. The issue-284 backend qualification
above remains in force: checked source proofs and live controls do not establish
whole-theory consistency of the erased backend.

The permanent native regression independently checks all included proof bodies,
symbolic native and composed integer callers, wrong equations and an inhabited
false assertion after each rule. Invalid casts, overflowing increments/additions,
invalid prefix ranges and recurrence premises must fail. Mutation mode negates
every postcondition separately and requires rejection by its proof body. Recursive
fact mutations use an inhabited base input, keeping a broken induction hypothesis
from obscuring the counterexample; the unmodified proofs remain generic. It
removes each explicit guard separately and requires a concrete invalid caller
to lose its expected rejection; the guard making a recurrence contract
well-formed is checked directly in that rule's verification. Positive
construction has a 2,000,000-RU scope ceiling; live negative and vacuity controls must finish within
200,000 RU. Exhaustion never passes.

This checked Boolean/conversion companion depends on PR 538 and, through it,
PR 532. Checked shift, modular-arithmetic, order, rotation and population-count
companions are documented in their own sections below. This companion adds no
trusted emitter or runtime lowering.


## Checked native shifts and modular addition

This milestone depends on PR 543. Include
`Source/DafnyStandardLibraries/optional/IntegerBitwiseNativeShifts.dfy` with
`--integer-bitwise`. The modules `Std.Arithmetic.IntegerBitwiseNativeShifts8`,
`16`, `32` and `64` extend the explicitly included proof API. All bodies are
checked with additional axioms off; the compiler and packaged library inputs
are unchanged.

`Plus(x,y)` proves `(x+y) as int == (x as int+y as int) % 2^N`.
`NativeLeft(x,k)` and `NativeRight(x,k)` prove the unsigned integer observations
`(U(x)*P(k)) % 2^N` and `U(x)/P(k)`. Their natural count must satisfy `k <= N`.
`LeftShift` and `RightShift` transport these results to the compiler-owned
`shlNat` and `shrNat` references. Counts zero and N are included: the former
preserves the word and the latter produces zero. Integer inputs use the checked
conversion round trips from the predecessor. Integer-newtype clients still
prove their complete result predicate through the existing checked foundation.

### Model and proof decomposition

Interpret a word as its unsigned weighted digit sum U and put M=2^N. The native
carry equation writes the widened sum as the zero extension of the low word
plus either zero or M. Widened addition and `CarryValue` prove the corresponding
integer sum. Euclidean quotient/remainder uniqueness then gives `Plus`.
`PlusWitness` simply names the native result so later proofs can use its
observation without rediscovering a native equality in a mixed-theory context.

The existing shift rewriter narrows counts to `bit_length(N)` bits. The checked
count modules therefore supply exact conversions and predecessor equations for
widths 4, 5, 6 and 7. These are internal count helpers, not general word-operation
APIs at additional widths. Their proofs use exact widened addition, native
inversion and terminating induction, as in the predecessor's checked round trip.
`CountBound` checks agreement of the small native count bound with its integer
observation.

At positive count the checked native recurrences remove one low digit for a
right shift, and double the preceding shifted word for a left shift. The
witness lemmas name the result word explicitly. Induction decreases the integer
count. The right-shift proof combines digit decomposition with the already
checked division-product theorem. The left-shift proof uses `PlusWitness` and
the checked modular-shift law. Separate integer-only helpers establish the
power recurrence and the zero-count arithmetic. The reference adapters then
use the existing foundation, normalization identity and endpoint arithmetic.
Every helper has a body. No assumption, axiom, verification exemption or new
trusted compiler fact is introduced. No native rotation is used. The issue-284
backend qualification above remains applicable.

The regression independently checks all included bodies, symbolic native and
composed integer-newtype clients, endpoint and overflow examples, wrong equations,
and an inhabited false assertion after each rule. Invalid counts, count
conversions and helper premises are rejected. Serial mutation mode negates each
postcondition and removes each explicit precondition separately. Fact mutations
are checked on concrete inhabited inputs; recursive ones use base inputs to avoid
an inconsistent induction hypothesis. Guard mutations must lose a designated
invalid-caller rejection, or fail contract well-formedness when the guard defines
a later premise (the count/divisor guards in `RightArithmetic` and `LeftArithmetic`). Exhaustion never counts as a control or mutation pass.
The proof/control ceilings remain 2,000,000/200,000 resource units per scope.


## Checked native unsigned division and remainder

Include `Source/DafnyStandardLibraries/optional/IntegerBitwiseNativeDivision.dfy`
with `--integer-bitwise`. The modules `Std.Arithmetic.IntegerBitwiseNativeDivision8`,
`16`, `32` and `64` provide `Divide(x,y)` and `Remainder(x,y)`. Both require
`y != 0` and establish the unsigned observations
`(x/y) as int == (x as int)/(y as int)` and
`(x%y) as int == (x as int)%(y as int)`, respectively. Bounded integer clients
compose these facts with the existing checked round trips. A result cast still
checks the complete destination predicate, including stricter predicates that
exclude zero. This companion adds no runtime lowering of integer-newtype operators.

### Model and checked proof boundary

Interpret a word by its unsigned value U in [0,2^N). For a nonzero divisor y,
let d=U(y)>0, q=floor(U(x)/d) and r=U(x)-q*d. Euclidean division gives
U(x)=q*d+r and 0<=r<d. Also q<=U(x)<2^N and r<d<2^N, so both results fit
without wrapping. SMT unsigned division and remainder denote these same words;
their unsigned integer observations are q and r. The nonzero premise excludes
SMT's totalized zero-divisor case and satisfies Dafny's source-level checks.

The eight public equations are proved by long-division induction on the
unsigned dividend. Opaque quotient and remainder functions keep native division
out of the integer argument. A recursive call handles the high digits `x >> 1`;
the next trial remainder is twice its remainder plus the low digit `x & 1`.
The checked bounds make these additions exact. Comparing the trial remainder
with the divisor determines the next quotient digit and whether to subtract.
Euclidean uniqueness then proves the integer quotient and remainder equations.
The recursion explicitly decreases the unsigned dividend; automatic induction
is disabled.

The native recurrence is checked separately for each possible leading divisor
bit, written as a literal one followed by a narrower word. A chain of checked
dispatchers covers every nonzero divisor. Masking precedes narrowing, so every
cast is checked. These native bodies use the default bitvector engine with
`--solver-option O:smt.case_split=1`; there is no integer-blasting engine or new
axiom. The existing Boolean, conversion and modular-addition dependencies are
checked separately under their existing default search. Ordinary clients retain
their default solver settings. Including the companion remains explicit, with
no compiler or packaged-library change.

Qualification checks every proof declaration and the complete dependency
closure, symbolic native and composed integer clients, under both resolvers
with additional axioms off/on. Concrete witnesses inhabit every helper's
premises. Boundary clients cover zero numerators, divisor one, equal operands,
exact and inexact division, smaller numerators, maximum words and high-bit
divisors. Wrong results, signed interpretations, omitted remainders, zero
divisors, invalid conversions and stricter result predicates have designated
negative controls. Reachable false assertions follow every helper and the two
public rules together. Controls run with default search and the body's native
case split; they must be conclusively rejected, without exhaustion or timeout.

Serial mutations negate a fact from every proof declaration on concrete
inhabited inputs, alter each opaque quotient/remainder definition, and remove
each public nonzero premise. Removed premises must fail division-by-zero
well-formedness checks. Each mutant has its own process group and an explicit
wall limit of three times the clean body baseline (at least three seconds).
A mutant timeout counts as killed; the clean baseline and ordinary controls
must complete conclusively. Body/client and negative-control ceilings remain
2,000,000 and 200,000 resource units per scope, respectively.

## Checked native modular multiplication

Explicitly include `Source/DafnyStandardLibraries/optional/IntegerBitwiseNativeMultiplication.dfy`
with `--integer-bitwise`. The modules `Std.Arithmetic.IntegerBitwiseNativeMultiplication8`,
`16`, `32` and `64` provide `Times(x,y)`, specifying
`(x*y) as int == (x as int*y as int) % 2^N`. This is the unsigned
observation of the wrapped native product, including overflow. Bounded integer
clients first use the existing checked conversion round trips. No runtime
integer-newtype multiplication or new globally installed fact is introduced.
The optional companion is outside the packaged standard-library inputs.

For M=2^N, the native `Step` identity writes `x*y` as `x*(y-1)+x` modulo M.
`TimesWitness` names the native result under a checked equality premise and
inducts on the unsigned integer observation of y. At zero, the result is zero.
At positive y, the existing checked successor lemma gives
U(y-1)=U(y)-1, both proving that the recursive call decreases and identifying
its integer product. Checked modular addition combines the preceding native
product with x. The integer-only `Reduce` helper then uses the existing
modular-shift law to obtain (U(x)*U(y)) mod M. Its positive-modulus and two
remainder-equation premises are explicit. Every declaration has a proof body;
no axiom, assumption, verification exemption or compiler rule is added.

Qualification requires the included proof closure and symbolic native and
bounded integer clients under both resolvers, with additional axioms off/on.
The regression covers zero, identity, both operand orders, maximum values,
high-bit overflow and maximum-by-maximum wraparound. Wrong-result equations,
inhabited false assertions after every new rule, incorrect witness results,
invalid conversions and incorrect arithmetic premises must be rejected.
Serial mutation mode negates every new postcondition and removes each new
premise separately. Each fact mutation adds a concrete inhabiting premise, so
a negated postcondition is refuted rather than proved vacuously. Resource
exhaustion and timeout never count as successful controls; the proof/control
ceilings are 2,000,000/200,000 resource units per scope.

The new multiplication bodies are checked with the default bitvector engine of
the pinned solver. The induction works on an opaque product, so the native
multiplier never enters its integer reasoning, and each step uses one native
addition. Body runs, and the negative and vacuity controls beside them, select
Z3's own case-split heuristic (`--solver-option O:smt.case_split=1`) in place of
Boogie's relevancy-based one, which makes the bit-blasted step identities cheap;
this changes only the search order, adds no Dafny axiom and leaves every
theory solver at its default. The integer-based engine (`smt.bv.solver=2`) is
not used: it can report unsatisfiable for satisfiable queries
(https://github.com/erniecohen/dafny/issues/618). The included bitwise and
shift proof closure and all clients are checked with Boogie's settings. A
successful body run alone is insufficient qualification. This solver setting
belongs to the explicit proof gate and does not change compiler or verifier defaults.


## Checked native bit-sequence views

Include `Source/DafnyStandardLibraries/optional/IntegerBitwiseNativeViews.dfy`
with `--integer-bitwise`. The modules
`Std.Arithmetic.IntegerBitwiseNativeViews8`, `16`, `32` and `64` provide the
native-word sequence interface requested in
[issue 193](https://github.com/erniecohen/dafny/issues/193).
This is an explicitly included ghost proof API, independent of
`--additional-axioms`. It changes no compiler, packaged library or runtime code.

`Bits(x)` is an opaque little-endian Boolean sequence of exactly N digits.
`Word(s)` is its opaque inverse and requires exactly N digits: short and long
sequences are rejected rather than padded or truncated. `Observe` proves
`value(Bits(x)) == x as int`; `Build` proves
`Word(s) as int == value(s)`. `WordRoundTrip` and `SequenceRoundTrip` prove
both inverse laws. `Equality` reduces word equality to equality of bit views.
`Digit` observes digit i as `(U(x)/P(i))%2 == 1`. `Boolean` gives the five
pointwise native Boolean laws; `Shifts` gives zero-filled left/right shift views
for `k <= N`, including counts zero and N. Digit indices satisfy `i < N`.
No native rotation is used.

### Model and checked derivation

Interpret the native word by its unsigned weighted binary sum U. Define
`Bits(x) = bitsNat(N,U(x))` using the existing ordinary integer reference, and
`Word(s) = value(s) as bvN`. The existing `ValueBound` theorem puts a length-N
sequence's value below 2^N, so that cast is in range. `BitsValue` and normalization
identity prove `Observe`; the existing checked native `RoundTrip` proves `Build`.
The checked native inverse then identifies `Word(Bits(x))` with x, and
`ValueBits` proves the sequence inverse. Applying the word inverse to both
operands proves equality reflection. `BitAt` proves the digit formula.
The existing native Boolean/shift bridges and compiler-to-reference agreement
lemmas transport the ordinary `BooleanBits` and `ShiftBits` laws to the native
sequence API. Every new function and lemma has a checked body; there is no
assumption, axiom or verification exemption. The issue-284 backend qualification
above still applies.

The regression checks the complete included closure, symbolic words and
sequences, composed bounded-integer callers, low/high digits, all-ones words,
and zero/width shift endpoints with both resolvers and additional axioms off/on.
Negative controls reject invalid lengths, indices, counts, casts and equations.
An inhabited false assertion follows each lemma, the two functions and all
lemmas together; these controls run with the default bitvector engine. Serial mutation
mode negates every postcondition, removes every explicit precondition, and
changes each function definition, requiring a clean baseline for each mutation.
The proof/control ceilings are 2,000,000/200,000 resource units per scope;
exhaustion does not pass. A mutant exceeding three times its clean baseline
(with a five-second minimum) is stopped by its own process group and recorded
separately.

This companion supplies the native view API. Checked arithmetic, order,
bit-test, population-count and rotation APIs are provided by separate
companions described in this document. The runtime-lowering sections describe
compilation of integer-newtype source operations. These view lemmas are
qualified at native widths 8, 16, 32 and 64.

## Checked native unsigned equality and order

Include `Source/DafnyStandardLibraries/optional/IntegerBitwiseNativeOrder.dfy`
with `--integer-bitwise`. Modules `Std.Arithmetic.IntegerBitwiseNativeOrder8`,
`16`, `32` and `64` provide `Equal(x,y)`, `Less(x,y)` and `LessEqual(x,y)`.
They establish, respectively:

```dafny
(x==y) == (x as int==y as int)
(x<y) == (x as int<y as int)
(x<=y) == (x as int<=y as int)
```

These facts are unconditional, including zero, equal operands and maximum words.
Swap the operands to obtain greater-than and greater-or-equal, and negate the
`Equal` result to obtain inequality. Bounded integer clients compose the facts
with the existing checked round trips. For example, a pair can be sorted using a
native comparison while proving the resulting bounded integers are ordered and
preserve the two input values. This companion adds no runtime lowering of
integer-newtype operators.

### Model and checked proof boundary

Interpret a word by its unsigned little-endian weighted sum U in [0,2^N).
Uniqueness of the finite binary expansion makes U injective, giving equality
in both directions. For unequal words, consider the greatest position at which
the digits differ. Its weight is greater than the sum of all lower weights;
therefore the unsigned word comparison and the comparison of U have the same
sign. Non-strict order additionally includes equal words. This argument uses
unsigned order throughout, including operands with their high bit set.

All lemmas have checked bodies, on pinned Z3's default bitvector engine. Order
inducts on the unsigned observations: the checked digit split identifies the
native high digit and low bit with the integer quotient and remainder by two,
a bit-level lemma compares two words by those digits, and an integer lemma
compares two naturals the same way. Body runs, and the controls beside them,
select Z3's own case-split heuristic (`--solver-option O:smt.case_split=1`) in
place of Boogie's relevancy-based one, which makes the bit-blasted digit
comparison cheap. This is a proof-search setting: it adds no Dafny axiom and
leaves every theory solver at its default. The integer-based engine
(`smt.bv.solver=2`) is not used: it can report unsatisfiable for satisfiable
queries (https://github.com/erniecohen/dafny/issues/618). The existing
Boolean/conversion proof closure and ordinary clients are checked with Boogie's
settings. Including the companion is explicit; existing compiler, packaged-library and
optional proof inputs remain unchanged.

Qualification checks the full body closure and symbolic native and composed
bounded-integer clients under both resolvers, with additional axioms off/on.
Witnesses cover each truth value, zero, one, equal and unequal operands, maximum
words, and both directions across the high-bit boundary. Wrong equality, strict
and non-strict order, signed interpretations, invalid round trips and invalid
word conversions have designated negative controls. Reachable false assertions
follow each rule separately and all three together, with and without the body
search setting.
All rejections must be conclusive; timeout and exhaustion never count as a pass.

Serial mutation mode negates each postcondition on concrete inhabited operands,
(5,13) for the native lemmas, the base case (0,13) for the recursive order
lemma and (5,13) with their digits for the integer lemma, and removes each
digit premise of the integer lemma. Each mutated body must fail its
postcondition. There are no new caller preconditions to mutate. Body/client and negative-control
ceilings are 2,000,000 and 200,000 resource units per scope, respectively.


## Checked native single-bit access

Include `Source/DafnyStandardLibraries/optional/IntegerBitwiseNativeBits.dfy`
with `--integer-bitwise`. Modules `Std.Arithmetic.IntegerBitwiseNativeBits8`,
`16`, `32` and `64` provide `NativeBit(x,i)` and `BitTest(x,i)` for natural
indices `i < N`. The first establishes the arithmetic digit equation
`((x>>i)&1) as int == ((x as int)/P(i))%2`, where `P` is the checked reference
power function. The second establishes
`(((x>>i)&1)==1) == Std.Arithmetic.IntegerBitwiseCompiler.bit(N,x as int,i)`.
Index zero selects the least significant bit; index `N-1` selects the high bit.
The index equal to the word width is excluded, even though shifting by the
width is legal. It is not a position in the N-digit bit view.

Bounded integer clients compose these facts with the existing checked round
trips. A client can return the native test's Boolean result while specifying it
using the integer bit view. Both the source conversion and the index bounds
remain checked. This companion adds no runtime lowering of integer-newtype
operators and introduces no native rotation or population-count implementation.

### Model and checked proof boundary

Interpret the word by its unsigned little-endian weighted digit sum U. The
existing right-shift bridge gives `U(x>>i) = U(x)/2^i`. Its checked low-digit
split gives `U((x>>i)&1) = (U(x)/2^i)%2`, proving `NativeBit`. The masked native
word is either zero or one, so comparing it with one agrees with comparing its
integer observation with one. The existing checked `BitAt` theorem identifies
that digit with the indexed integer bit view, proving `BitTest`. The premise
`i < N` supplies both shift well-formedness and the bit-view index check.

All eight new lemmas and their entire shift/reference include closure are
checked with the default solver engine, with additional axioms off/on and both
resolvers. No assumption, added axiom, verification exemption, trusted emitter
or compiler change is introduced. The companion is explicitly included, and
existing compiler, packaged-library and optional proof inputs remain unchanged.

Qualification checks symbolic words and composed bounded integers, a Boolean
returning client, zero and maximum words, low and high bits, and alternating-bit
witnesses. Negative controls reject set/clear inversions, reversed endianness,
wrong digit values, out-of-range and negative indices, and invalid conversions.
Reachable false assertions follow each rule separately and both together under
the default bitvector engine. Each designated rejection must
be conclusive; exhaustion and timeout never count as a pass.

Serial mutation mode negates each of the eight postconditions on inhabited
operands (zero word, zero index), and removes each of the eight index premises.
A removed premise must fail the contract's shift or indexed-function
well-formedness check. Every site is run separately under both resolvers and
additional-axiom modes. Body/client and negative-control ceilings are 2,000,000
and 200,000 resource units per scope, respectively.

The single-bit qualification runner uses the default engine for every body,
client, negative control and mutation. No accepted single-bit body depended on
the alternative engine implicated in https://github.com/erniecohen/dafny/issues/618.

## Checked signed word interpretation

Include `Source/DafnyStandardLibraries/optional/IntegerBitwiseNativeSigned.dfy`
with `--integer-bitwise`. Modules `Std.Arithmetic.IntegerBitwiseNativeSigned8`,
`16`, `32` and `64` provide ghost functions `Encode(a)` and `Decode(x)`, and
checked lemmas `Range`, `RoundTrip`, `Inverse` and `SignBit`.

For width N, let M=2^N and H=M/2. `Encode` requires `-H <= a < H` and converts
`a+M` when a is negative, or a otherwise. `Decode` takes the existing unsigned
integer observation U and returns U below H, or U-M otherwise. `Range` bounds
the decoded result by `-H <= Decode(x) < H`. `RoundTrip` proves
`Decode(Encode(a)) == a`; `Inverse` proves `Encode(Decode(x)) == x`. `SignBit`
relates `((x>>(N-1))&1)==1` to `Decode(x)<0`.

The existing `x as int` observation remains unsigned. These are explicit proof
interfaces for a signed interpretation; they do not add signed arithmetic or
change integer-newtype operators, division/remainder conventions, direct cast
checks, or runtime lowering. A client can specify a native high-bit test using
the signed interpretation, or compose the two inverses at a bounded signed
integer newtype.

### Model and qualification boundary

Interpret each native word as its unsigned little-endian weighted digit sum U,
with `0 <= U < M`. Subtracting M on the upper half maps the word bijectively to
`[-H,H)`. Negative a encodes as `a+M` in `[H,M)` and nonnegative a encodes
unchanged in `[0,H)`. Both conversions therefore use an in-range unsigned
carrier, and the existing checked unsigned round trip and inverse prove the
two signed inverse laws. The high digit is `floor(U/H)`, which is zero below H
and one at or above H; the checked right-shift and low-digit rules identify it
with the native shift-and-mask test. No assumption, added axiom, exemption or
compiler change is introduced.

The new functions and lemmas, their dependency closure and every control are
checked with pinned Z3 5.1.0 and the default bitvector engine. Both resolver and
additional-axiom modes are qualified. The sign-bit proofs fix the power of two
for the high digit once, then combine two helpers per width: the native high
digit equals its own low bit, and an integer's quotient by H is one exactly on
`[H,M)`. The integer-based engine
(`smt.bv.solver=2`) is not used: it can report unsatisfiable for satisfiable
queries (https://github.com/erniecohen/dafny/issues/618).

Positive controls cover symbolic native words and bounded signed integers,
a Boolean-returning native sign-test client, minimum and maximum signed values,
minus one, zero and the high-bit boundary. Negative controls reject the two
signed bounds, wrong encodings and unsigned interpretations, wrong signs and
invalid direct conversions. Reachable false assertions follow each lemma
separately and all four together; controls must reject conclusively.

Serial mutations negate every lemma's postcondition, remove each explicit
encoding/round-trip premise, and perturb both conversion definitions. Every
mutation first checks its corresponding unmodified baseline on the same
inhabited inputs. A mutation that hangs is killed only through its own process
group after approximately three times that clean baseline, with a five-second
minimum. Such a kill is recorded separately from a failed proof; no timeout or
resource exhaustion qualifies a baseline or control. Body/client and
negative-control ceilings remain 2,000,000 and 200,000 resource units per scope.


## Checked arithmetic right shifts

Include `Source/DafnyStandardLibraries/optional/IntegerBitwiseNativeSignedShifts.dfy`
with `--integer-bitwise`. The modules
`Std.Arithmetic.IntegerBitwiseNativeSignedShifts8`, `16`, `32` and `64`
extend [the signed interpretation milestone](https://github.com/erniecohen/dafny/pull/611).
Their executable opaque function `Right(x,k)` requires `k <= N` and proves
`Decode(Right(x,k)) == Decode(x) / P(k)`. Division here is Euclidean floor
division by the positive power, so shifting -3 once yields -2. Count zero
preserves the word; count N yields zero for nonnegative words and all ones
(signed -1) for negative words. Existing native `bvN` shifts remain logical.
This API does not change integer-newtype operator lowering.

### Model and checked derivation

Put M=2^N, H=M/2 and U=`x as int`. A nonnegative word has U<H, and the
existing checked logical-shift bridge gives U/P(k); its value remains below H.
For a negative word put a=M-1-U, so a<H and `Decode(x)=-a-1`. Complement the
word, shift it logically, and complement the result. The existing checked
complement and logical-shift bridges give unsigned result M-1-a/P(k). Its
signed value is -1-a/P(k). `NegativeQuotient` proves this equals
(-a-1)/P(k) by constructing quotient -1-a/P(k) and remainder
P(k)-1-a%P(k), then invoking checked quotient uniqueness. The remainder is
nonnegative and below P(k). The identity holds for every integer a and
positive divisor, including endpoint powers. `SignDecision` checks that the
native unsigned comparison with H selects the decoded sign; `Observe` checks
the native result expression, and `Right` constructs that result and calls
`Observe`. `Shrink`, from the product sign rule `NonNegative`, bounds a
quotient of a natural by a positive divisor between zero and the dividend, so both observed results stay in their signed
half. Every function and lemma has a checked body. No axiom, assumption,
verification exemption or compiler fact is added.

The new bodies, the signed-interpretation dependency, the complete existing
logical-shift and conversion closure, symbolic word/signed-integer clients and
endpoint/concrete clients are all checked with Z3 5.1.0's default bitvector
engine. The integer-based engine (`smt.bv.solver=2`) is not used: it can
report unsatisfiable for satisfiable queries
(https://github.com/erniecohen/dafny/issues/618). Both resolvers and
additional-axiom settings are required for qualification. The existing issue-284
backend consistency qualification remains applicable.

Negative controls reject invalid counts, incorrect result witnesses, invalid
casts, wrong rounding/direction/sign results and nonpositive arithmetic
divisors. Reachable false assertions follow both sign cases, each rule,
zero/full-width function calls and the rules together; negative and vacuity
controls use literal result words for the reachable calls. Serial mutation mode negates each
postcondition and removes each explicit precondition, and separately changes
the branch, sign boundary, positive shift direction, negative sign extension,
inner complement and count in each executable function. Every mutant requires
a passing baseline. A mutant exceeding three times that baseline (with a
five-second minimum) is stopped by its own process group and recorded
separately; no baseline/control exhaustion or timeout passes.

Runtime qualification compares C# and JavaScript with an independent signed
integer oracle. It exhausts all 8-bit inputs, exercises structured and seeded
wider words, and tests every count from zero through N for every selected word.
The proof/control ceilings are 2,000,000/200,000 resource units per scope.
This companion adds a source-level native-word helper. Other native equations
are documented in their own companion sections. Signed division and remainder
conventions, arbitrary-width APIs and integer-newtype runtime lowering are
outside this companion. Native-word population counting uses the checked loop
below. The separate source `PopCount()` member has the backend-specific lowering
described in its source-member and runtime sections.

## Checked native population count

Include `Source/DafnyStandardLibraries/optional/IntegerBitwiseNativePopulation.dfy`
with `--integer-bitwise`. The modules `Std.Arithmetic.IntegerBitwiseNativePopulation8`,
`16`, `32` and `64` provide an executable `Count(x)` method returning `bv8`.
Its integer observation equals both `IntegerBitwiseModel.popNat(N,x as int)`
and the number of true digits in `IntegerBitwise.bitsNat(N,x as int)`, and is
at most N. The result fits a byte for every supported width.

`Step(n,x)` requires positive n and proves the recurrence relating the
population of the low n digits to the native low digit plus the population of
`x>>1` at n-1. This follows from the existing checked digit split and one local
unfolding of the integer population reference.

### Model and executable proof

Interpret the input as its unsigned weighted digit sum U. The loop maintains
`count + popNat(N-index,rest) == popNat(N,U)`. It adds one precisely when the
low digit is set, shifts the remaining word right by one, and advances the
index. The checked digit split and `Step` preserve that equation. The count is
at most the index, which is at most N, so neither byte increment overflows.
The natural measure N-index decreases by one. At exit the remaining population
has width zero and is zero. The existing checked foundation and bit-view
agreement give the two reference postconditions.

The executable state consists of the native input word and two byte counters.
Proof calls, integer observations and the bit-sequence specification are ghost
code. This is a verified shift-and-test algorithm, not a new hardware-popcount
intrinsic or a change to integer-newtype operator lowering. No compiler fact,
axiom, assumption or verification exemption is added. Existing compiler and
packaged library inputs are unchanged, and the companion is explicitly included.

The regression checks the complete included proof closure, symbolic native and
bounded-integer clients, zero/one/high-bit witnesses and exact negative/vacuity
controls with both resolvers and additional axioms off/on. False assertions
follow `Step`, `Count` and their composition. Invalid zero-width recurrence
calls and out-of-range input casts remain rejected. Wrong counts and bounds
must also fail conclusively. Bodies, clients and controls all use the default
bitvector engine.

Runtime comparisons use an independent binary-digit oracle: every 8-bit value,
all single-bit and single-cleared-bit wider values, boundaries, alternating
patterns and deterministic wider samples. Both C# and JavaScript execute the
same checked counting method. These comparisons exercise the algorithm and
existing backend operations; they do not establish whole-theory consistency
of the erased backend discussed under issue 284.

Serial mutations negate each postcondition, remove each explicit recurrence
guard, and perturb executable initializations, the low-bit test, increments,
right shift and loop progress. Every mutant first checks a clean baseline on
the same inhabited input. A hung mutant is killed only through its own process
group after approximately three times that baseline, with a five-second minimum;
a kill is recorded separately from a proof failure. Baselines and controls must
never time out or exhaust resources. The proof/control limits remain
2,000,000/200,000 resource units per scope.

## Checked native modular subtraction

Explicitly include `Source/DafnyStandardLibraries/optional/IntegerBitwiseNativeSubtraction.dfy`
with `--integer-bitwise`. The modules `Std.Arithmetic.IntegerBitwiseNativeSubtraction8`,
`16`, `32` and `64` provide `Minus(x,y)`, proving
`(x-y) as int == (x as int-y as int) % 2^N`. The result is the unsigned
observation of modular subtraction; it includes borrow and wraparound.

For M=2^N, the checked native `ComplementSum` identity expresses subtraction as
`x+!y+1`. Checked complement gives U(!y)=M-1-U(y). Two checked modular additions
and the integer-only `Reduce` lemma then give (U(x)-U(y)) mod M. The helper names the intermediate and final integer
observations, with checked
positive-modulus and remainder-equation premises. `MinusWitness` similarly names
the native result under its checked subtraction-equality premise. These interfaces
keep the mixed integer/native obligations local. Every declaration has a proof
body; no axiom, assumption, verification exemption or compiler fact is added.
The companion remains outside the packaged standard-library inputs.

The regression checks included proof bodies and symbolic native and bounded
integer-newtype clients with both resolvers, independently of additional axioms.
Concrete controls cover no borrow, borrow, zero, maximum values and self
subtraction. Wrong-result equations and inhabited false assertions must fail;
invalid conversion bounds, incorrect witness results, incorrect intermediate
observations and a zero modulus must be rejected. Serial mutations
negate every new postcondition and remove each new premise separately.
Resource exhaustion or timeout is never accepted as a successful control. The existing proof/control
ceilings are 2,000,000/200,000 resource units per scope.

## C# runtime lowering for integer newtypes

With `--integer-bitwise`, the six existing source operators compile to C#.
The resolved result conversion retains its ordinary compiler-owned reference
call as its verifier meaning. An internal width marker selects runtime emission
and survives resolved cloning and substitution. Compilability examines exactly
the source operands: a ghost operand remains forbidden, and a direct call to a
ghost reference function remains forbidden. The existing count assertion and
full result-newtype membership checks are unchanged. No axiom or new verifier
fact is introduced.

C# binds operands once, from left to right. A native newtype uses unsigned
machine operations and converts the checked result to its original carrier;
other newtypes use BigInteger operators. AND, OR and XOR preserve the finite
unsigned domain. Complement is masked to the semantic width; left shift is
masked after shifting; right shift is logical because operands are nonnegative.
A count at least the semantic width returns zero. Native intermediates also
return zero for counts at least 64, avoiding C# count masking. For a semantic
width larger than a native carrier, the existing result predicate must still
prove representability: any discarded high bits are zero in a verified result.
No bitvector or sequence conversion is executed. Semantic width is never
inferred from the carrier. These rules refine the weighted-digit reference:
masking is remainder modulo a power of two, complement flips exactly those
digits, and the two shifts move their indices with zero fill.

The fixed reference interface remains ghost-only. Compiled source expressions
use backend-specific lowering; each runtime section documents its coverage and
restrictions. Checked native bridges are separate proof companions.

`issue193-runtime-csharp.py` checks complete generated programs (including the
runtime drivers), symbolic reference contracts, both resolvers and axiom modes,
and an independent arithmetic-digit runtime oracle. It exhausts small-word
binary inputs, exercises wide structured/seeded inputs, and checks exact runtime
case identities as a vacuity control. Unsigned and signed native carriers at
widths 4/5/8/12/16/31/32/63/64 and nonnative 80/128-bit cases cover masks, signs and count endpoints. Wrong results, invalid
counts, ghost operands and unsupported targets are rejected. Generated-code
inspection, clone/substitution unit tests, serial mutations and paired
option-off/code/verdict/resource comparisons qualify the compilation boundary.

## Checked native rotation bridges

Explicitly include `Source/DafnyStandardLibraries/optional/IntegerBitwiseNativeRotations.dfy`
with `--integer-bitwise`. The modules `Std.Arithmetic.IntegerBitwiseNativeRotations8`,
`16`, `32` and `64` provide `LeftRotate(x,k)` and `RightRotate(x,k)` for a native
word and a natural count `k <= N`. They identify the unsigned native result with
the compiler-owned `IntegerBitwiseModel.rolNat(N,x as int,k)` or `rorNat`
reference. Both count zero and count N preserve the word. The API is explicitly
included and adds checked lemmas, with no compiler change, axiom or assumption.

### Model and checked derivation

Put M=2^N, a=U(x), and t=k mod N. The left result is
`(a*P(t)) % M + a/P(N-t)`, and the right result is
`a/P(t) + (a % P(t))*P(N-t)`. Euclidean decomposition bounds these sums below M.
The integer-only `Parts`, `LeftMeaning` and `RightMeaning` lemmas derive the
equations from the existing power, quotient and modular-product theorems.
`Finish` removes the final modulus using the sum's proved range. Count N is
handled separately because the native decomposition uses N while the reference
normalizes it to zero.

The native proof uses the same small count widths as the existing shift
rewriter: 4, 5, 6 and 7 bits. `WideCount` and `EmbedCount` check exact widening
and conversion to the native rotate count. `ComplementCount` checks N-k.
`NativeLeft` and `NativeRight` enumerate the finite legal count domain and
check the native identities `rol(x,k) == (x<<k)+(x>>(N-k))` and
`ror(x,k) == (x>>k)+(x<<(N-k))`. These are ordinary verified assertions at each
count, not trusted tables. The existing checked shift and modular-addition
witnesses then connect the unsigned observations. Finally the checked foundation
transports the independently defined integer rotation to the compiler reference.

These widths are powers of two. This does not justify using a larger native
carrier's rotation at a different semantic width: the regression retains the
12-bit-value/8-bit-carrier counterexample. It also does not close the separate
[backend consistency qualification](https://github.com/erniecohen/dafny/issues/284).
The runtime control checks the C# backend against integer arithmetic; it does
not claim coverage of every backend.

The regression checks every included proof body, symbolic native and integer
input clients, individual bit meanings, inverse rotations and endpoints with
both resolvers. Every new lemma has an inhabited `assert false` control;
out-of-domain calls and wrong observations must fail at their designated lines.
Serial mutation mode negates each postcondition and removes each domain guard
as a unit, checking that the proof fails or invalid callers lose a rejection.
Runtime controls exhaust byte inputs and legal counts, and sample wider words
including endpoint bits and all ones. Their oracle uses integer arithmetic,
with exact case-key coverage to detect missing executions. Additional-axiom
qualification is available separately. No rejected bitvector engine is used;
the proof/client ceilings remain 2,000,000/200,000 resource units per scope.


## Rotation and bit-query source members

The M6a source surface stacks on https://github.com/erniecohen/dafny/pull/621.
With `--integer-bitwise`, a revealed descriptor `newtype {:bitWidth N} T`
supports `x.RotateLeft(k)`, `x.RotateRight(k)` and `x.bit(i)`. Both resolvers
elaborate actual member calls; method values and opaque descriptors do not gain
this capability. These names are reserved on enabled width declarations, so a
user member cannot silently take the compiler-owned meaning. Count arguments
have type int (named `k` for rotations and `i` for bit queries).

**Definitional argument.** A rotation is exactly the existing compiler-owned
`rolNat(N,x as int,k)` or `rorNat(N,x as int,k)`, followed by the ordinary checked
conversion to T. The ordinary assertion checks `0 <= k <= N`. A bit query checks
`0 <= i < N` and returns `shrNat(N,x as int,i) % 2 == 1`; it never converts the
intermediate shift result to T. Thus its proof meaning is the unsigned reference
bit at i. Rotation endpoints zero and N are identities by the existing model.
Nested source calls retain each full result-predicate obligation. No axioms,
closure contracts, native-BV conversions or compiler identities are added.
Existing foundation agreement lemmas connect these expressions to the checked
integer model, independently of `--additional-axioms` and of native bridge PRs
https://github.com/erniecohen/dafny/pull/610,
https://github.com/erniecohen/dafny/pull/615 and
https://github.com/erniecohen/dafny/pull/622.

C# evaluates receiver and count once, in source order. Rotations use semantic N,
with guarded endpoints before any host shift masking. A native carrier is used
only when it can hold the N-bit intermediates; wider semantic widths use
BigInteger intermediates and cast only the final result. In particular a
12-bit semantic word stored in a byte rotates 16 left by eight to 1. Bit queries
use the existing guarded right shift followed by parity. Unsupported compilation
targets retain the explicit diagnostic from the C# runtime milestone.

`issue193-rotation-bit-source.py` checks symbolic reference contracts, legal
endpoints, exact runtime-case identities and an independent quotient/remainder
oracle, including non-power-of-two and nonnative widths. Invalid counts/indices,
wrong results, live false controls, stricter result predicates, ghost arguments,
malformed calls and member collisions must fail conclusively. Paired ordinary
and ghost definitions, resolution-cache checks, clone/substitution coverage,
serial mutations and baseline Boogie/verdict/resource comparisons qualify the
elaboration boundary. The `PopCount()` source member and its proof companion are described in the next section.


## Population-count source member

The M6b source extension stacks on https://github.com/erniecohen/dafny/pull/623,
which in turn stacks on https://github.com/erniecohen/dafny/pull/621. With
`--integer-bitwise`, a revealed `{:bitWidth N}` integer newtype supports the
direct call `x.PopCount()`. It takes no value or type arguments, has result
type `nat`, and reserves that member name on enabled width declarations.
Opaque exports, first-class member selection and @-labels do not acquire this
capability. Both resolvers retain the use-site and recorded declaration-mode
checks. Other source members and the option-off path retain their prior behavior.

Elaboration is a compiler-identity reference call `IntegerBitwiseModel.popNat(N,
x as int)` followed by an ordinary conversion to `nat`. No receiver-predicate
check applies to the count, and no range theorem or new axiom is injected.
Explicitly include `optional/IntegerBitwisePopulation.dfy`; its checked `View`
lemma transports the existing foundation agreement and sequence-count theorem,
establishing `0 <= popNat(N,x) <= N` for all integers x and natural N, including
zero width in the mathematical API. Call that lemma before source expressions
that need its bounds; source contracts can refer to a verified wrapper function.
The new `AllOnes` proof unfolds the existing recurrence and power equation and
inducts on N; zero and single-bit/power cases reuse the existing checked laws.

C# native carriers use `System.Numerics.BitOperations.PopCount` on their
nonnegative unsigned observation. Arbitrary-precision values are split into
disjoint 64-bit chunks: each low chunk contributes its native count, then a
logical shift on the nonnegative BigInteger exposes the next chunk. The chunk
weights do not affect the number of set bits. This loop terminates as the value
shrinks; it allocates no byte array and does not truncate to the storage width
or the first chunk. The result is a BigInteger natural, and the source receiver
is evaluated once through the existing static binding. Narrow native storage
for larger semantic widths remains valid because all stored high bits are zero.
Backend-specific implementations are documented in their runtime sections.
Targets without this lowering reject compiled source calls explicitly.

`issue193-popcount-source.py` checks generic reference/sequence agreement, bounds,
zero/all-ones/high-bit/power-of-two laws, complete compiled drivers and independent
arithmetic-digit execution. It exhausts small words and tests structured/seeded
inputs crossing chunk boundaries through width 256. Live false/wrong-count and
missing-range-proof controls, strict predicates, malformed calls, ghostness,
opacity, collisions, recorded library modes, reloads, refinement, recursive
resolution, equality/cache controls and serial mutations qualify the boundary.
Consumer/control scopes retain the 200,000-RU ceiling; dependency closure uses
2,000,000. Exhaustion is never accepted as a proved theorem or failing control.
No alternate bitvector solver engine is used.

Runtime implementations and their focused qualification are documented in the
backend-specific sections below.


## Python runtime lowering for integer newtypes

The opt-in source surface also compiles to Python: `&`, `|`, `^`, `!`, `<<`,
`>>`, `RotateLeft`, `RotateRight`, `bit` and `PopCount`. This milestone stacks on
https://github.com/erniecohen/dafny/pull/624. It changes no resolved reference,
verification obligation, result-membership check or added-axiom setting.

Python represents both native-hinted and nonnative integer newtypes with
arbitrary-precision integers. The backend binds source operands once, left to
right, as arguments to a lambda with fresh parameters. Complement and left
shift are masked with `2^N-1`; a full-width shift returns zero. Right shift is
logical because the source operand is nonnegative. Rotations combine the two
shifted parts at the declared semantic width, with identity cases at zero and
N. Bit queries reuse the checked right-shift and parity elaboration.
Population count uses `bin(value).count('1')`, which counts every significant
bit and is available on Python 3.8; it does not require `int.bit_count`.
Native storage hints never truncate a Python intermediate or determine its
semantic width. The already checked complete result predicate still applies.

These operations refine the existing weighted-digit model: AND, OR and XOR
act on corresponding nonnegative binary digits; masking takes the remainder
modulo `2^N`; complement flips precisely those N digits; shifts move digits
with zero fill. The disjoint shifted parts of a rotation partition the N
positions, and counting the binary ones equals the sum of the individual
digits. Leading zeros change none of those sums. No runtime reference body,
bitvector conversion, new axiom or assumed range fact is introduced.

`issue193-runtime-python.py` reuses the C# program generators and independent
arithmetic-digit oracles. It checks the complete drivers before executing them,
compares exact case identities and all outputs, exercises native and wide
carriers, narrow-storage/wide-semantic words, both count endpoints and strict
predicates, and inspects single operand evaluation and Python 3.8 syntax.
The same wrong-result, invalid-count and live-false controls must fail under
both resolvers and additional-axiom settings. Serial backend mutations and
paired parent Boogie/verdict/per-VC resource and option-off generated-source
comparisons cover the Python compilation boundary. Other backend implementations
have their own qualification sections.


## Java runtime lowering for integer newtypes

This opt-in runtime milestone stacks on https://github.com/erniecohen/dafny/pull/625.
Java compiles the same integer-newtype Boolean, shift, rotation, bit-query and
population-count surface. Resolution and verification remain the checked
compiler-reference path. No axiom, assumption, count check or result predicate
changes.

The backend reuses the existing beta-redex emitter to bind operands once,
left to right, outside a lambda, and unbox its parameters inside the body.
Native carriers at semantic widths up to 64 use long intermediates. Unsigned
bytes, shorts and ints are widened without sign extension; unsigned longs keep
their complete bit pattern. A mask retains the low N digits after complement
or left shift. Right shift uses `>>>`, and full-width shifts and rotation
endpoints are guarded before Java can mask a host count. The same weighted-digit
argument as for C# applies: truncation modulo `2^64` commutes with reduction
modulo `2^N` for N at most 64. Rotation parts occupy disjoint digit positions.

Nonnative values and wider semantic words use BigInteger operations and an
N-bit mask. A native value entering that path is observed through the existing
unsigned conversion helper where needed. Only the final result is converted
back to its checked native carrier. Native population count uses Long.bitCount;
BigInteger.bitCount counts nonnegative arbitrary-precision values. Both counts
become BigInteger naturals. Bit queries reuse the source right-shift/parity
elaboration. These APIs are available within the backend's existing Java target;
no runtime-version requirement changes.

`issue193-runtime-java.py` uses the Python gate's shared runner with the same C#
program generators and independent arithmetic-digit oracles. It verifies complete
drivers, checks exact runtime case identities, both source resolvers and axiom
settings, unsigned carrier boundaries, strict predicates and single argument
evaluation. An extra 80-bit semantic word on an unsigned 64-bit carrier checks
both endpoints and a high-bit wrap that distinguishes unsigned BigInteger
observation from sign extension. The same negative and live-false controls,
parent Boogie/verdict/resource comparisons, cache checks, and serial backend
mutations qualify the boundary. The original Python entry point retains its
existing CLI, programs, oracle checks and Python 3.8 syntax inspection.


## Go runtime lowering for integer newtypes

This opt-in milestone stacks on https://github.com/erniecohen/dafny/pull/626.
Go compiles the same Boolean, shift, rotation, bit-query and population-count
surface. The checked compiler references remain the verifier meaning; no axiom,
assumption, count obligation or complete result predicate changes.

The existing beta-redex emitter binds arguments once, left to right, outside
the function body. Native carriers at semantic widths up to 64 use uint64
intermediates. Masking after complement and left shift retains the N low
digits. Go shifts never mask their counts: a shift by the full carrier width
yields zero. Thus full-width source shifts and both rotation endpoints have
their checked meanings without a host-count adjustment. Rotation parts occupy
disjoint digit positions. Truncation modulo 2^64 commutes with the N-bit mask
for N at most 64, as in the C# native argument.

Nonnative words and wider semantic widths use the existing immutable Int
runtime operations with an N-bit mask. Native inputs enter that path as
unsigned mathematical observations, including a 64-bit carrier at width 80.
Only a final result proved to satisfy its complete native predicate is narrowed
back to that carrier. Bit queries reuse right shift and parity elaboration.
Population count repeatedly replaces a nonzero nonnegative value x with
x AND (x-1), removing exactly its least set digit. The count starts at zero,
increases by one per removed digit and ends at the weighted-digit reference
cardinality. Native counts are at most 64; nonnative counts use Int throughout.
No runtime helper or target version requirement changes.

`issue193-runtime-go.py` reuses the shared checked program generators and
independent arithmetic-digit oracles, including the Java milestone's wide
unsigned carrier and interior native/wide count controls. It checks exact case
identities, both resolvers and axiom modes, strict predicates, native high bits,
wide masks, endpoint counts and single argument evaluation. Generated Go is
also inspected for single evaluation outside the function body. Live-false and
wrong-result controls, serial backend mutations, paired parent proof/resource
comparisons and fresh/cold/warm/audit equality checks qualify this boundary.


## Bounded C++ runtime lowering

With `--integer-bitwise`, the C++ target compiles the six Boolean/shift operators,
rotation members, `bit(i)` and `PopCount()` on native integer newtypes with semantic
widths 1 through 64. Widths above 64 and nonnative word storage receive compiler
errors. Native carrier width does not replace semantic width: intermediates are
unsigned 64-bit values and results still require the complete source predicate.

C++ has no unbounded-integer runtime. Counts must be integer constants or native
integers; rotation and bit-query calls use `count as int` to meet their source
signatures. The compiler consumes that exact widening without materializing an
unbounded integer. Pure constant count arithmetic is folded before emission, so
`x << (32 + 32)` at width 64 needs no unbounded arithmetic runtime. `PopCount()` is a natural number independent of the receiver
predicate. It can be printed directly or explicitly converted to native storage
whose predicate must be proved. Ordinary unbounded `int`/`nat` storage is rejected
by the existing backend restriction. Compilation requires `--unicode-char:false`.

The lowering sequences operand declarations in an immediately invoked lambda,
once each and left to right. Unsigned intermediates avoid promotion and signed
shift issues. Explicit endpoint branches prevent shifts by 64: shifts at N yield
zero; rotations at 0 or N are identities. Complement, left shift and the wrapped
rotation portion are masked at N. Population count repeatedly clears the lowest
set digit. The bounded intermediate in `bit(i)` uses unsigned remainder by two.
No new axioms or verifier facts are introduced.

`issue193-runtime-cpp.py` verifies the source wrappers, then executes generated
C++ functions through a native consumer and compares every row against independent
arithmetic oracles. It covers signed/unsigned native carriers, endpoint counts,
non-power-of-two widths, narrow storage, single operand evaluation, and explicit
width/count/storage rejection. `--sanitize` also checks C++ undefined behavior.
The shared wrong-result, invalid-count and `assert false` controls remain failures.
A pre-existing runtime-header lookup error in set disjointness is corrected from
`other.find` to `other.set.find`; disjoint and overlapping sets are executed too.


## JavaScript runtime lowering for integer newtypes

The opt-in ten-operation source surface also compiles to JavaScript. Native
Number operands are exact within their selected safe-integer range; other word
and count operands use the existing BigNumber representation. Both are observed
as BigInt values before any operation. BigNumber observations and results pass
through decimal strings, preserving every digit above 2^53. No source operation
uses JavaScript's signed 32-bit Number bitwise operators.

The mask is computed at the declared semantic width, independently of native
storage. Left shifts and the wrapped portion of rotations are masked there;
complement is masked too. BigInt shifts do not wrap their counts at 32 or 64.
Rotations at zero or the width are identities. Only results with native storage
are converted back to Number, after the ordinary verifier has checked the full
result predicate. Other results are reconstructed as BigNumbers. Population
counts repeatedly clear the lowest set digit and return a BigNumber natural,
independently of the receiver predicate. Arguments are bound once, left to right,
through the backend's existing immediately invoked arrow-function convention.
No axioms or verifier facts are added.

`issue193-runtime-javascript.py` reuses the shared arithmetic-oracle runner and
source programs, selecting target-compatible native storage. Its Boolean matrix
checks digit arithmetic; rotation, bit-query and population matrices use integer
quotient/remainder arithmetic. Additional 53/54-bit checks straddle native
Number's precision boundary. The same strict/narrow predicates, full-width counts,
single-evaluation inspections, invalid-count and wrong-result controls, and
reachable `assert false` cases used for the other runtimes remain covered.

The JavaScript launcher also has a separate backpressure regression:
`javascript-process-pipes.py` sends output larger than pipe capacity to both
redirected streams, in text and JSON modes, for successful and failing child
exits. Both pipes drain concurrently through the shared process waiter. The
status writer retains stdout until disposal, so it publishes the complete
output once. Restoring serial stderr-before-stdout draining is detected by a
bounded timeout with a passing clean control.

## Rust runtime lowering for integer newtypes

All ten source operations compile to Rust with `--integer-bitwise` and the
backend's existing `--enforce-determinism` requirement. The Rust-specific DAST
lowering widens native inputs, calls the runtime's `integer_bitwise` module, and
converts only the final result back to its declared storage. It preserves each
operand once in source order and uses an absolute runtime path so source modules
cannot capture the helper namespace. No ghost reference body is compiled.

The runtime uses arbitrary-precision `BigInt` intermediates for every carrier.
Complement, left shift and rotations mask at the declared semantic width, even
when it exceeds the carrier width. Shifts use the whole count; zero and full-width
rotations preserve the value, while full-width shifts yield zero. Population
count returns an unbounded integer independently of the receiver predicate.
Unsigned 128-bit native words and nonnative words use the same exact operations.
Erased and explicitly wrapped newtypes are both covered. Under this option, the
Rust DAST type mapping erases the builtin `nat` alias by declaration identity,
including inside generated newtype constraint checks.
The optional `small-int` runtime still has its existing signed 128-bit integer
limit; an unrepresentable result is rejected rather than truncated.

`issue193-runtime-rust.py` reuses the arithmetic digit oracles for Boolean
operators, shifts, rotations, bit queries and population count. It exercises
native and nonnative words, narrow carriers, strict predicates, wide and native
counts, endpoint counts, output aliases, single evaluation and source order.
Verification uses the Rust translation target itself. The full matrix selects
unsigned 128-bit native storage where supported. Wrong
results, invalid counts and triggered `assert false` controls must still fail.
The Rust runtime regression has the same verifier obligations as the other
backend fixtures. No verifier encoding, axiom or default option is changed.

The remaining integrated acceptance is planned in
[the final acceptance checklist](integer-bitwise-final-acceptance.md). It must
run against the final merged revision, rather than a stacked intermediate.
