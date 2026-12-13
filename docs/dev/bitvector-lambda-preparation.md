# Bitvector operations during lambda preparation

https://github.com/erniecohen/dafny/issues/663 reports preparation crashes for
bitvector narrowing and composite shift amounts in source lambdas. Boogie's
[maximum-hole lambda lifter](https://github.com/erniecohen/boogie/blob/v3.5.5%2Breview.76ad65b4/Source/Core/MaxHolesLambdaLifter.cs)
records templates for function applications, but has
no corresponding handlers for `BvExtractExpr` or `BvConcatExpr`.

Before checksums and Boogie preparation, Dafny replaces those nodes **inside
lambdas** with applications of functions carrying `bvbuiltin` attributes:

* `value[end:start]` uses `(_ extract end-1 start)`, with the operand's bitvector
  sort as its parameter and `bv(end-start)` as its result sort.
* `high ++ low` uses `concat`, with the two operand sorts in that order and
  their combined width as its result sort.

These are the same SMT operations as the dedicated Boogie nodes. The functions
have neither bodies nor definition axioms. This representation change supplies
no additional fact: it preserves the value of every expression in every
valuation of its free and bound variables. In particular, lambda-bound operands
remain arguments of the application, so the lifter still sees their dependence
on the binder. Reads, conversion-fit, and shift-bound obligations are unchanged.
In unsigned integer representatives, extraction denotes
`floor(value / 2^start) mod 2^(end-start)` in both representations; concatenation
denotes `high * 2^width(low) + low` in both representations.

Conversions outside lambdas retain their original representation. The existing
free-variable lambda-lifting route, selected by Boogie's
`/freeVarLambdaLifting` option, also retains its original representation.
The repair is enabled by default as a crash fix, independent of the additional
axiom and source-lambda options.

The regression exercises captured and bound operands, nested lambdas, lambdas
under an outer conversion, invalid conversions and shifts, missing reads,
incorrect results, and two `assert false` controls. C# and JavaScript execution
independently check the expected values. Structural unit tests check builtin
signatures, absence of definition axioms, and both lambda-lifting routes under
both resolvers.
