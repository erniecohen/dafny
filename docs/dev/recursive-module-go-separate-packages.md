# Recursive groups and separate Go packages

The experimental `--recursive-modules` option does not permit a cycle in the
resulting Go package graph. A recursive Dafny group shares one generated package;
foreign Go packages can remain separate when their actual imports are acyclic.
Mutual Dafny imports alone do not imply a cycle between those native packages.

When building or running a recursive group in GOPATH or module mode, Dafny asks `go list
-e -json` to load the generated program and its dependencies after copying the
native inputs. A reported import cycle produces a compiler diagnostic naming the
closed package chain, before invoking `go build` or `go run`. The loader handles
blank imports, aliases, raw-string paths, transitive dependencies and file
selection according to Go's own rules. This check does not parse native imports
with a regular expression. Other errors, or unavailable loader metadata, retain
the ordinary Go build/run path; a successful preflight never replaces native
compilation. Translation alone does not load an eventual consumer's packages.
Module-mode translation likewise retains its existing external build workflow.

## Why there is no general separate-package lowering

The [Go specification's import rules](https://go.dev/ref/spec#Import_declarations)
forbid a package from importing itself directly or indirectly. A native callback
can introduce a back-edge from a foreign package to the generated group package.
Changing import aliases, source-file order or module paths does not remove that
edge. Splitting a generated group into its original modules can introduce more
such edges, including dependencies through mutually recursive nominal types.

Go also requires a method's receiver base type to be defined in the same package
as the method ([method declarations](https://go.dev/ref/spec#Method_declarations)).
Moving a foreign type, or emitting its methods in another package, therefore
cannot preserve the existing native interface. Type aliases do not provide a
general escape from this restriction.

The supported alternative is an explicit `{:goGroupPackage "Owner"}` placement:
generated and compatible native declarations share one owner package. This
preserves that owner's identity; it does not silently relocate other native
packages. Otherwise, the native interface must remove the back-edge.

An interface or callback-registration protocol could break some function-only
cycles. It would require a new interface agreed with native code and defined
initialization, default-value and reentrant-call behavior. It cannot represent
all existing concrete-type dependencies or foreign receiver methods. No such
partial rewrite is attempted under the current option.

## Controls

`git-issue-466-go-separate-packages.dfy` checks direct and transitive cycles for
both build and run, including blank imports and aliased raw-string imports.
Acyclic native dependencies retain distinct package directories and execute;
import-looking comments and strings do not become edges. An unrelated native
type-checking failure retains its Go diagnostic. Independent C# and Go execution
agrees, fresh/cold/warm/audit per-VC verdicts and resource counts agree, warm
result replay is observed, and a reachable `assert false` still fails. The
existing foreign-owner matrix remains the positive control for co-location.

This is an opt-in compiler diagnostic. It changes no verifier lowering, axiom,
assumption, proof result, native declaration or generated package identity.
Without `--recursive-modules`, the loader preflight is not invoked.
