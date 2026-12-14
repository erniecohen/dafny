# Recursive module compilation (issue 466, stage 7)

The executable targets admitted for recursive module groups are C#, Java, Go, JavaScript, Python, Rust and C++.
The feature remains behind the hidden, experimental `--recursive-modules`
option and its existing prerequisites. Other executable targets are rejected
before code generation, with the target named in the diagnostic. Library
production keeps the complete-group archive rules of stage 6.

## Why the existing C# lowering applies

`CsharpCodeGenerator.CreateModule` emits a namespace, rather than a separately
imported compilation unit. All namespaces are emitted into the same C# source,
so a declaration can refer to another namespace regardless of emission order.
Calls, datatype fields and trait implementations already use qualified names.
Abstract modules are omitted as before; refinement keeps its existing nominal
types and references to the original siblings.

Constants with initializers are emitted as getters (or functions where type
descriptors are needed), so their dependencies are evaluated on use. The
resolver's group call graph already rejects constant cycles. A chain that
alternates between modules therefore needs no module initialization order.
Datatype default construction still follows the grounding constructors found
over the group, and invariant-bearing datatypes use their checked witnesses.
The regression exercises both generic and non-generic defaults, with datatype
wrapper erasure enabled and disabled.

Executable admission is in
`SynchronousCliCompilation.CompileDafnyProgram`: the qualified targets join the library backend
as allowed targets. There is no verifier change, added fact, axiom or trusted
assumption. Java was still rejected by the C# milestone, so admitting it is an
opt-in feature extension and needs no soundness opt-out. Programs without a group
take the same compilation path as before, except for the explicitly opt-in C++ lowering described below.

## Controls

`git-issue-466-stage7.dfy` executes a three-member function cycle, interleaved
constants, mutually recursive generic and non-generic datatypes, trait dispatch,
a refinement above the group, invariant witnesses and an all-abstract group.
It repeats execution with scheduled resolution and without datatype-wrapper
erasure, then builds a `.doo` and compiles its retained source with `--input`.
As with ordinary libraries, `--library` alone supplies contracts; separate
compilation also requires the compiled implementation.

A bad invariant construction and a reachable false assertion must both fail
verification before C# execution. The earlier termination and export controls
remain in the issue's regression suite. The original resolver continues to
reject the feature's member-invariant prerequisite.

`git-issue-466-stage7-targets.dfy` checks the explicit rejection for
resolved Dafny (`dfy`) without invoking a native compiler. Restoring the blanket executable rejection must break the C# positive test; admitting
an unqualified target must break its rejection control. These mutations change only the target
admission site and are built and run separately.

## Why the existing Java lowering applies

Java emits each module as a package and each declaration as a qualified Java
type. Package references may be cyclic, and `JavaBackend.CompileTargetProgram`
submits all generated Java source files to one `javac` invocation. It does not
compile a package before its siblings. Traits, datatype fields and refinement
therefore keep their existing qualified references, including references to the
original siblings from a refinement. Abstract modules emit no executable code.

Initialized constants are emitted as getters, as in C#, so a chain of constant
dependencies needs no package initialization order. Non-generic datatypes cache
their default values in static fields; generic defaults are methods. The existing
grounding analysis supplies a finite constructor tree across the group. Type
descriptors defer default construction through lambdas, so obtaining a descriptor
does not recursively initialize its default value. Member-invariant witnesses use
the existing checked defaults. No Java emitter or verifier rule changes here.

`git-issue-466-java.dfy` compares C# and Java execution byte for byte for every
case of the C# fixture, also printing a constructed recursive datatype and
entering the non-generic default chain from its sibling first. It repeats the
comparison with wrapper erasure disabled, scheduled resolution and additional
axioms, then executes the client against a complete `.doo` supplied with
`--input`. The existing invalid construction and reachable false assertion must
both fail before Java compilation. The remaining targets retain explicit
rejection controls. Removing Java admission must break the Java runtime test.

## Go group emission

`GoCodeGenerator.CreateModule` creates one package and source file for a group,
using its first member in ordinal full-name order. Every member writes into that
same file. Before emitting any declaration, it registers every sibling against the
same package import. References inside the group are unqualified references in
that package; clients import the package once (the existing `goimports` pass
removes duplicate imports). Dependencies below the group retain their packages.
Abstract groups contribute no executable declarations.

A member's index in ordinal full-name order prefixes every top-level declaration
name. The same identity is used for classes, traits, datatypes, default classes and their
generated helpers. Thus identically named declarations in different members stay
distinct. Datatype constructor strings and class strings retain their Dafny
names. Refinement above a group retains its original sibling references, rather
than joining the package or rebinding the group. Library sources retained in a
complete `.doo` reconstruct the same partition and name-based identities.
Source-position order depends on file locations. Name-based identities also
let a client use an equivalent library interface rebuilt after source-file relocation.

Constants with initializers remain getters, including interleaved dependencies
that cannot follow a module order. Datatype defaults are methods, following the
group's grounding constructors; type descriptors defer construction. The eager
package variables are the existing companion records and trait identities. Go
orders their initialization by dependencies within the single package, so a
sibling's identity is available before a companion that uses it. No static
initializer needs another package in the same group to have initialized first.

Extern linkage preserves two identities: the shared package for generated group
declarations, and each extern module's foreign package and import path. Extern
types keep their specified names; references through their non-null types use
the same identity. Unqualified extern methods in ordinary members complete the
shared package, including methods of generated partial extern classes. Foreign
source files are copied to distinct filenames under the existing experimental
option, preserving generated code and multiple inputs for one package. See
`docs/Compilation/Go.md`, "Recursive module groups", for the linkage convention
and Go's remaining foreign-package restrictions.

`git-issue-466-go.dfy` compares Go against C# for every case of the Java fixture,
with and without wrapper erasure, with scheduled resolution and additional
axioms, and through a complete `.doo` input. It retains the invalid invariant
construction and reachable false assertion. Its additional names fixture has
multiple groups, nested members, repeated type names, defaults of constrained types,
cross-module trait dispatch, printed class and iterator names and dependencies
outside the groups. A separately emitted producer and a client using
`--library` link and run against the same group package. Their fixture deliberately
includes files in an order different from file-name order. The client's verified
archive is rebuilt from renamed copies of those sources, to check that relocation
and the archive round trip preserve the package and declaration identities.
`git-issue-466-go-extern.dfy` compares extern linkage with C#: module-, type-
and member-level extern names, partial classes, sibling types in foreign method
signatures, qualified generic functions with result coercions, type descriptors and erased
ghost arguments, function values, newtype custom receivers, protected aliases for
foreign dependencies outside the group, built-in type names, multiple foreign
files, calls within and outside a group, complete `.doo` inputs and separately
translated producer/client packages. It repeats the foreign-module comparison
with additional axioms and scheduled resolution.

Qualified foreign functions inherited by a refinement above a group use the same
Go dot selectors as calls within the group. With `--recursive-modules`, non-null
extern class references also retain their renamed class identity outside the
group, including allocation in a refinement. These paths previously used a
Dafny module separator or the source class name in the refining package.

`git-issue-466-go-foreign-matrix.dfy` compares the three-member recursion,
unordered constants, mutually recursive datatypes, implicit defaults, invariant
witnesses, trait dispatch, refinement and complete archive inputs with independent
C# emission. Foreign identity calls occur in the recursion, constants, witness,
datatype construction and trait implementation. A partial extern class is completed
in the shared package and, separately, in the refining package. The source run
also repeats with additional axioms and scheduled resolution. As in the Rust
extern matrix, the archive uses a concrete counter because arbitrary extern
contracts cannot form a modular termination certificate.

Go's package ownership rules remain in force. `{:goGroupPackage "Foreign"}` on
a group member explicitly places the generated group in that native package.
Foreign sources retain their own package declarations and can refer directly to
generated siblings; the compiler suppresses the now-local import and selectors.
Partial extern classes owned by that package receive generated methods there.
Without the annotation, the existing separate generated package remains unchanged.
Separate packages cannot import each other cyclically or attach methods to each
other's types: the unannotated rejection controls remain in
`git-issue-466-extern-boundaries.dfy`.
The [separate-package design note](recursive-module-go-separate-packages.md)
explains this boundary. GOPATH builds and runs of recursive groups diagnose the
actual cycle using Go's package loader; acyclic foreign packages stay separate.

`git-issue-466-go-package.dfy` compares independent C# and Go execution of the
complete foreign runtime matrix, including native callbacks into generated
siblings, generated members on a native-owner class, generic native function
values, refinement and complete archives. Both wrapper-erasure modes, scheduled
resolution, additional axioms and fresh/cold/warm/audit verdict/resource checks
are covered. Invalid, conflicting and colliding owner annotations are rejected;
incorrect results, invalid invariants and a reachable false assertion remain
errors. No native source is moved between package identities, and no verifier
rule, fact, axiom or assumption is changed.

`git-issue-466-go-module-groups.dfy` repeats the package-owner matrix in Go
module mode. The attribute still names a package identifier; its generated
import path is the `--go-module-name` prefix followed by that identifier. A bare
foreign owner and an explicit matching module-qualified import path refer to
the same local package. A different foreign import path remains a different
owner, even when its final component has the same spelling. Separate clients
use the producer's module name from the translation record, rather than
rebinding the native owner under the client module.

The gate supplies local `go.mod` files and the ordinary external Go runtime
module, then executes the emitted module with Go directly. It compares source,
archive and separate-module execution with independent C#, checks both wrapper
erasure modes, and retains cache-hit, wrong-result, invalid-invariant and
reachable-false controls.

`git-issue-466-go-module-launcher.dfy` additionally exercises Dafny's own
`build`, `run` and `test` commands with `--recursive-modules --go-module-name`.
With the runtime embedded, translation emits a `go.mod` with the declared module
name and Go 1.21 language version. With `--include-runtime`, both runtime
packages live under that module;
`System_` imports its sibling `dafny` package through the module prefix. Native
build/run executes Go in this root, with module mode enabled and workspace
inheritance disabled. Relative executable outputs remain relative to the
caller's directory. Nonzero native exits fail the Dafny command; package cycles
retain the checked diagnostic in module mode as well as GOPATH mode.

Module execution requires `--recursive-modules` and the embedded runtime.
Omitting the option is a checked error, never a successful skip.
`--include-runtime:false` fails explicitly for module-mode build/run/test.
Translation remains
available for externally managed runtime versions and foreign dependencies:
without the embedded runtime, translation preserves a caller-supplied `go.mod`
and does not create a manifest when none exists. Callers provide their
dependency directives and execute Go themselves. The compiler does not invent
dependency versions or rewrite foreign package identities. The launcher gate compares source, complete archives, generic
and non-generic defaults, argument forwarding and native callbacks with
independent C# execution. It checks native compilation/exit failures, libraries
without a main method, inherited environment isolation, ordinary emission and
reachable false assertions. Native standard-library imports are not qualified
for module mode; module execution with `--standard-libraries` is diagnosed
before native compilation. GOPATH execution and translation retain their
standard-library paths. With the option off, ordinary translation is unchanged.

This is an opt-in compilation feature. It adds no verification condition, axiom,
trusted assumption or verifier-lowering site. With recursive modules off, the
existing Go emission paths are unchanged.

## Python group emission

Python cannot initialize cyclic imports merely by adding the missing sibling
imports: a class definition evaluates its trait bases immediately, before a
partially initialized sibling necessarily has defined them. A group instead
emits one file, named from its first member in ordinal full-name order. All
declarations have a member prefix in that file. References within the group use
those local names, including datatype constructor helpers. A wrapper file for
each member exports the original names, so external clients keep their normal
module-qualified references and share exactly the same class objects.

Each declaration is collected before the file is assembled. Assembly visits
parent traits before a declaration that extends them; datatype constructor
classes follow their datatype base. Importing the file therefore creates the
trait bases before its subclasses, even when each member has a subclass of a
trait in the other member. Constants remain getters. Defaults, witnesses and
type descriptors defer construction until called, after the group has finished
initializing. No new initialization dependency is introduced by their bodies.
Printed datatype, class and iterator names retain their Dafny spelling.

Only dependencies below the group are imported into its implementation file.
Every sibling is registered before the next module is emitted. The optional
replacement-ordering pass visits a whole group together, applies replacements
to its external dependencies, and omits its internal import edges. It retains
the existing rejection of cycles introduced by replacements. A refinement above
the group remains a separate module referring to its original siblings.

The wrappers also preserve separate-compilation interfaces. Their imports use
`--python-module-name` when present. Group and declaration identities and file
assembly order depend on names, so relocating sources and reloading a complete
archive preserve the implementation file.

### Python foreign interfaces

A group member with an extern or omitted declaration is a complete foreign
Python module. No declarations from that member, including ordinary bodies,
are added to the group's implementation, and no generated wrapper replaces its
foreign interface. This follows Python's existing whole-module input convention:
`# Module: Name` overrides the input filename, and otherwise the `.py` filename
selects the module. Dotted extern module names use the ordinary directory
layout. The generated group filename comes from a generated member, so a
foreign name does not become an implementation path. Extern module and declaration names keep their ordinary
spelling; internal group prefixes never appear in the foreign API. Static
functions with a two-argument extern qualifier retain Python's underscore
separator, while static methods retain the dot separator.

A group's foreign interfaces are registered before its implementation file's
imports are emitted, after lower dependencies have been generated. This is
necessary even when the foreign member appears later in compilation order.
Generated siblings use module-qualified references to foreign declarations and
datatype constructors. Foreign imports are resolved on first export use through
private bindings. Python's ordinary importer caches the actual module; its
exported classes and callables are returned unchanged. A dotted binding preserves
its prefix tree, including an owner that has both its own exports and foreign
children. An ordinary acyclic owner sharing that prefix retains its exports. An
implicit prefix reports absent attributes without importing a nonexistent module.

Groups with foreign members emit module-level function companions before other
declarations. Their bodies defer references until invocation. Generated wrappers
install a module attribute lookup before entering the implementation file, then
bind every export already present when that import returns. When the group
finishes, it publishes the remaining ordinary bindings to wrappers already loaded;
it does not import new wrappers to do so. A wrapper reentered
during native class initialization can therefore expose a completed companion or
class without demanding every other export. Datatype constructor aliases use the
same mapping. Unknown names raise `AttributeError`; known unfinished exports
raise the explanatory `AttributeError` described below.

This admits foreign initialization callbacks that use completed declarations,
including functions that do not depend on the unfinished class. It does not
invent values for unfinished declarations, replay foreign initialization, change
class bases, or substitute temporary classes. If defining a generated class needs
a foreign base whose initialization demands that same unfinished class, foreign
code must still defer the callback. This is a foreign-code initialization
requirement, not an extra verifier assumption. Groups without foreign members
retain their previous declaration order and eager export emission.

After the companions, these groups complete classes and traits whose entire
ancestor graph is generated in the same group, in parent-before-child order. Apart
from the built-in `object` root, every ancestor must have its own generated group
declaration. An absent ancestor or an ancestry cycle excludes the declaration and
all its descendants from this early phase. This includes foreign ancestors reached
through generated traits and generated ancestors outside the group.

These class definitions only install generated methods and properties: calls,
constants and field defaults stay inside their bodies. The Python backend does not
emit native metaclasses or subclass hooks for these generated declarations, and
extern declarations or members make their module foreign rather than generated.
The ancestry check therefore cannot import a foreign base or run a foreign
metaclass or subclass hook. A later declaration can import native code that calls
back into the actual completed classes, even when their modules sort after the
importing declaration. No placeholder or replay is needed. Foreign ancestry stays
on the existing late path; groups without foreign members keep their existing
order.

The remaining runtime rejection is emitted by `EmitEarlyGroupExports`: a known
export absent from the implementation module raises `AttributeError` with
`Python recursive-group initialization needs an unfinished generated declaration: <name>; foreign initialization must defer this callback`.
Module attribute lookup is already late-bound, and foreign imports already occur
inside that lookup. Moving an import into a function or adding another getter
helps only when native code invokes it after the required class has finished.
It cannot resolve a base-import cycle or a subclass hook demanding its own
unpublished class. Python must obtain bases before constructing the class and
bind its name after class creation; replacing either object changes identity and
creation hooks. See the [Python class definition semantics](https://docs.python.org/3.13/reference/compound_stmts.html#class-definitions)
and [class creation protocol](https://docs.python.org/3.13/reference/datamodel.html#creating-the-class-object).

`git-issue-466-python-unfinished-callbacks.dfy` compares independent C# execution
with Python source and package execution. Native initialization uses a completed
base-free class from a later module, audits its public/internal identity and the
native subclass hook, and checks unknown exports. Base-import and subclass-hook
self cycles remain rejected. Wrong results, reachable false assertions and
option-off cycles provide negative and exclusion controls.

`git-issue-466-python-generated-ancestors.dfy` extends that comparison to a
generic diamond spanning generated group members. Source execution with both
wrapper settings and scheduled resolution, and package-qualified execution, agree
with C#. Native metaclass and subclass hooks audit completed class identities and
run once. Direct and transitive native ancestry remains late; base-import,
metaclass and subclass-hook cycles still raise the existing explanatory
`AttributeError`. Incorrect results, reachable false assertions and option-off
cycles remain controls.

Ordinary builds copy foreign files supplied with `--input` using the existing
backend convention. For package translation, place those files in the generated
package. Dotted foreign group owners use package-qualified import paths while
retaining their ordinary names inside generated code. A separate client uses the
producer's translation record. The Python backend records translation options for
omitted group members in the current source scope, including groups with no
generated sibling. Already translated library members are excluded from that
record, so a packaged client cannot claim its producer's foreign modules.
Ordinary foreign dependencies outside groups keep their existing lowering and
package restrictions.

`git-issue-466-python.dfy` compares Python with C# for every runtime case of the
Java fixture: source execution, both wrapper-erasure settings, scheduled
resolution, additional axioms and complete `.doo` inputs. Its invalid invariant
construction and reachable false assertion still fail verification.
`git-issue-466-python-link.dfy` adds repeated names in several groups, nested
members, defaults of constrained types, printed classes and iterators, opposing
cross-module trait bases, an entry point inside a group and replacement
ordering. Each entry-point group member depends on a different replacement, so
the compiler must schedule both dependencies before emitting the group.
It compares the implementation emitted from relocated sources byte
for byte, builds those sources into an archive, and runs a separately translated
client against the producer's Python package using the archive and translation
record.
`git-issue-466-python-extern.dfy` now accepts the six former module, type and
member rejection cases. `git-issue-466-python-foreign.dfy` compares complete
foreign-module execution with C#, constructs a foreign datatype, tests renamed
classes and members and explicit static qualifiers, exercises callbacks through
each group, inherits a lower generated trait in two foreign modules, and runs
both a complete archive input and a separately translated
client using the producer's package and translation record.
`git-issue-466-python-foreign-groups.dfy` qualifies wholly omitted producers,
dotted foreign owners with shared prefixes, and callbacks executed during native
module initialization. Independent C# comparisons cover source builds, both
wrapper settings, scheduled resolution, refinements, foreign class/trait identity,
complete archive inputs and separate packages. A package containing only a wholly
omitted group is linked through its own translation record. The consumer's record
must not claim the producer's omitted modules. Incorrect-result and reachable
false assertions fail with additional axioms off and on. Wrong package metadata,
an early class-definition cycle, an absent namespace attribute and option-off
cycles retain negative controls. A full foreign hierarchy still cannot receive a
modular-termination library certificate; archive comparisons use its concrete
variant and retain that certificate rejection. No library admission rule changes.

`git-issue-466-python-early-exports.dfy` qualifies a foreign module that calls a
generated companion while supplying a generated class's native base. Independent
C# comparisons cover wrapper erasure, scheduled resolution, refinements and
package execution. Foreign subclass hooks and runtime identity checks require
the actual generated classes, constructor aliases and companions. Incorrect
results and reachable false assertions fail with additional axioms off and on;
a callback requesting the unfinished class and an unknown export still fail.
The existing foreign-trait certificate rejection remains tested. Concrete archive
and separately packaged client variants qualify linkage without that hierarchy;
the early class-definition callback is qualified by source and direct-package
execution. No library admission or verifier rule changes.

This extends an opt-in compilation feature. It changes no verifier rule,
verification condition, axiom, trusted assumption or obligation producer.
With recursive modules off, declaration names, imports and emission stay on
their existing paths.

## JavaScript group emission

Groups without extern declarations emit one closure and module object. Names of
classes, traits, datatypes, iterators and default classes carry a member prefix;
qualified type, constructor, conversion and entry-point references use the same
identity. Both the group name and member order depend on full module names,
so separately translated clients reconstruct them after source relocation.
The generated constructor strings retain their Dafny names.

A group containing extern declarations instead initializes its ordinary module
objects inside one shared group closure. Generated objects are declared outside
that closure; preloaded extern module objects are extended in place. Classes and
members retain the ordinary JavaScript backend's public names. This preserves
foreign object identity and the paths used by separately translated clients,
including fully foreign classes and partial classes with generated members.
Qualified extern functions and methods use the existing foreign calling convention;
extern attributes on members with bodies continue to compile those bodies.

Declarations initialize only class objects: sibling type descriptors, constants,
trait identities and datatype defaults are evaluated when used, after all member
closures have initialized. No ordering of the members is needed. Abstract groups
emit nothing, and refinement retains its original sibling references.

Supported foreign modules are preloaded objects (`{:extern}` or a single name)
or CommonJS exports loaded by a two-argument module extern. Required libraries
are loaded once per member before entering the shared initialization closure.
Their exported objects are retained and extended, just like preloaded objects;
foreign code that captures the exports object sees generated declarations there.
This preloading does not call generated functions or evaluate datatype defaults.
Required libraries must defer callbacks into generated declarations until group
initialization has completed, as ordinary foreign code must. CommonJS's own
module-cache and native import-cycle behavior is unchanged. A native library is
responsible for meeting its declared extern contracts; recursive groups introduce
no additional trust or verification rule. Required module names must be unqualified
ASCII identifiers, with ordinary JavaScript keyword escaping. Dotted namespaces,
empty names, punctuation, unescaped JavaScript keywords, Node wrapper parameters
(`require`, `module`, `exports`, `__filename`, `__dirname`) and the bindings
`BigNumber`, `_dafny`, `_System` and `_module` retain a precise rejection. Supporting an external
namespace path needs an ownership convention for its root object. This restriction
does not apply to preloaded module paths or to the Node library specifier.
An unqualified extern type must belong to an extern module. A two-argument
extern type owner selects the specified native object, independently of the
module owner. Fully imported classes and imported traits with generated companions
support this convention. A qualified partial class instead keeps its generated
subclass in the concrete Dafny module and extends the explicitly qualified native
base. Allocations, generated static members and runtime type tests use that
module-local subclass. Concrete refinements receive distinct subclasses over the
same native base; no generated wrapper replaces or augments the qualified native
class. A qualified owner may also be below a native subnamespace of a foreign
member preloaded with the same recursive group. The full native base path must
not equal a generated declaration slot, pass through one, or contain a generated
slot below it, including slots owned by siblings and concrete refinements.
Generated-only roots, later foreign refinement owners not preloaded with that
group, module-root aliases and colliding declaration paths remain rejected. Foreign code must not alias native
namespace/base slots to generated declaration slots.

The disjoint-namespace check relies on the existing loader order: all required
foreign objects are bound before the shared group initializer, while supplied
objects are provided by the native input. Each generated declaration writes its
protected top-level slot; when no such slot overlaps the native base path,
those writes preserve every namespace object and the native constructor reached
by that path. The check uses actual protected slot names across all compilation
modules, including acyclic modules and dotted preloaded owners. Foreign trait owners are
also reserved because their generated companions extend the native object.
Import aliases are excluded because they write no JavaScript namespace slot. Concrete refinements retain distinct module-local
subclasses over the same native base. This adds no emission or verifier premise.

`git-issue-466-js-native-subnamespaces.dfy` compares independent C#/JavaScript
source, archive and separately translated clients for own/sibling native owners,
required and supplied objects, deeper native namespaces, generic descriptors and
concrete descendants of abstract refinements. Incorrect-result and reachable-false
controls remain failures. Uninitialized owners, root aliases, generated path
prefixes, a sibling module writing the exact native base slot, and module owners
that would augment the native class itself are rejected, as are foreign trait
companions sharing its owner. Constructor/storage restrictions remain in force.

An imported factory returning the partial type must construct the generated
subclass, for example by using `new this(...)` in an inherited static method.
Unqualified imported
members require an extern type or, for module-level members, an extern module.
Instance methods and fields use their receiver and the second extern name,
ignoring the first argument as in ordinary receiver-based lowering. Functions
retain their existing qualified-call convention. Native constructor qualifiers
belong on the type owner; qualified constructor members remain rejected.
Concrete refinements of group members
may contain fully imported or partial extern classes, including through abstract
refinements. Each concrete refinement must name its own preloaded or require-based
extern module object; inherited classes use that object's public type names. A
require-based refinement loads its library once, then extends that exact exports
object with inherited and generated declarations, preserving native class and
trait identities. Concrete descendants of abstract refinements use their own
required namespace; the abstract intermediate emits nothing. Fully imported
ancestor traits in acyclic modules may also belong to required owners. Their
ordinary module loader extends the exact exports object and preserves the
selected imported trait identities before group initialization. Unrelated traits
in the same owner retain ordinary generated emission. Fully imported
classes emit no
generated class layout. Partial classes use the ordinary JavaScript lowering: a
generated subclass extends the concrete module's foreign class (or the explicitly
qualified native base), forwards its type
descriptors to `super`, initializes generated fields, and supplies Dafny constructor
bodies and members. A partial class may also use native constructors with generated
instance storage. The generated constructor accepts the type-descriptor prefix
and a rest argument suffix, then forwards both to the native base. Ghost
arguments are erased at allocation and actual expressions are evaluated once.

For these native-constructor classes, generated backing fields (including
inherited fields and constructor-assigned constants) receive their Dafny defaults
on the generated subclass prototype. Installation happens after all translated
module and refinement classes have been defined, so defaults can refer to sibling
datatypes and witnesses. Each property is writable and configurable, but not
enumerable. A native base reads these defaults through its receiver during
`super(...)`; assignments create instance properties. The generated constructor
does not reset those fields after `super`, preserving native writes. Explicit
Dafny constructor assignments still execute afterward and take precedence. A
class may combine native and Dafny constructors only when it declares a bodiless
nullary extern constructor. This declares that the native base accepts allocation
with just the descriptor prefix and no native argument suffix; otherwise the
compiler retains the mixed-constructor diagnostic.

Only shareable, compilable defaults are admitted. Codatatype defaults are rejected
without inspecting their recursive constructors; codatatypes remain frozen. Every
datatype traversal uses a cycle guard, including grounding defaults. Scalars, empty immutable
collections, null class/array references and immutable grounding datatype values
are supported. Non-null array defaults allocate mutable empty arrays and remain
rejected, including when nested in a datatype's grounding constructor. Defaults
that need an instance's type descriptor remain rejected; empty `seq<T>` does not
need that descriptor and is supported. Datatypes may still need descriptor arguments
when their grounding constructor has no payload; a collection descriptor itself is
global and does not need an instance. Default function values can also be shared;
their result defaults are constructed on each call, including fresh mutable arrays.
Compiled witnesses are conservatively
checked through their possible representation values: mutable reference payloads
remain unsupported. Entirely imported classes have no generated layout and retain
their existing native storage convention. Descriptor fields themselves are still
installed after `super`; native callbacks must wait for descriptor initialization
before using members that need them. Prototype installation is part of group
initialization; native callbacks must wait until it finishes. Imported fields
and members retain receiver-based linkage.
Abstract refinements emit nothing. Imported extern traits preserve their native
objects, including through abstract refinements and when the trait or an ancestor
requires generated members. These objects are runtime identities: native
implementations may capture them before generated code runs. Generated companion
members are emitted in a temporary class and copied by property descriptor onto
the native object. Its identity, name and prototype remain unchanged; getters are
copied without invoking them. The fully imported hierarchy retains its existing
no-emission fast path. Ghost members remain erased. Generated implementations use
the same concrete namespace's trait object. The native implementation supplies
forwarding members and the complete ancestor identity list, including generic and
diamond-shaped inheritance. Generated ancestors use their ordinary emitted
identities, so native callbacks into them must wait until initialization completes.
Before emission,
the compiler identifies every imported ancestor of a supported group trait,
including ancestors declared in acyclic modules, and preserves its preloaded
identity. These selected ancestors undergo the same module, type and member
linkage checks as declarations in the group. Unrelated acyclic traits retain
ordinary emission. An ancestor supplied only through `--library` may instead be
owned by another recursive group, including a concrete refinement of that group.
Its separately compiled producer must be linked before the dependent group. An
acyclic library-only ancestor retains a diagnostic: its producer must also
contain the dependent group so that ancestor preservation occurs there. Complete
archive inputs remain supported.
Other extern type kinds in refinements remain rejected with an explicit diagnostic.
Fully imported
foreign classes declared in a group or its concrete
refinements support bodiless extern constructors. Allocation passes the ordinary
type-descriptor prefix followed by
non-ghost constructor arguments, evaluated once in order. Constructor extern
names do not select a separate JavaScript member: allocation invokes the class
itself with `new`. The same allocation convention supports partial foreign classes
with generated methods and directly declared imported instance fields, using the
forwarding constructor described above.

`git-issue-466-js.dfy` compares the existing group fixtures against C#, including
wrapper-erasure settings, scheduled resolution, additional axioms, complete
archives, repeated names, nested groups, constrained defaults, value-type trait
conversions and a group entry point. It links a separately translated client to
a producer using an archive rebuilt from relocated source files. The invalid
invariant and reachable false assertion remain errors.
`git-issue-466-js-extern-runtime.dfy` repeats the three-member recursion, unordered
constants, mutual datatypes, implicit defaults and extern-backed witnesses, traits,
refinement and library comparisons with extern members. It exercises foreign
classes, instance functions, methods and fields, both wrapper-erasure settings,
additional axioms, source relocation and separately translated clients.
`git-issue-466-js-require.dfy` qualifies required modules against independent C#
emission using the extern runtime fixture: three-member recursion, unordered
constants, mutually recursive datatypes, defaults and extern-backed witnesses,
traits, refinement and library inputs. It checks both wrapper-erasure modes,
scheduled resolution with additional axioms, a relocated archive producer and
separate producer/client translation. A real CommonJS module captures its exports
object through a native CommonJS cycle and calls a generated sibling through it; copying that object or failing
to populate it breaks execution. The test also checks that each required object
is bound once outside the group closure. Dotted, empty and punctuated required
module names, unescaped keywords and runtime binding collisions are rejected.
Generic native constructors in required group members check descriptor-backed
defaults and ghost erasure against C#. Native constructors with non-shareable generated
instance defaults retain explicit negative controls. Require-based refinements are
qualified separately below.
Incorrect-result and inhabited false
assertions fail with additional axioms off and on. The existing certificate
restriction for arbitrary extern contracts remains a negative control. Ordinary
acyclic require-based and preloaded extern tests provide option-off comparisons.
`git-issue-466-js-require-refinements.dfy` checks direct concrete refinements and
concrete descendants of abstract refinements against independent C# compilation.
It repeats the full runtime matrix with native generic constructors, partial
classes and imported ordinary, generic and diamond-shaped trait hierarchies.
Both wrapper-erasure modes, scheduled resolution with additional axioms,
relocated complete archives and separately translated producers and clients are
covered. Real CommonJS loaders retain each exported owner and native trait
identities; native callbacks call generated recursive functions through those
captured owners, so extending a copy fails at runtime. Incorrect results and
reachable false assertions after native calls, construction, generated field
initialization and trait dispatch fail with additional axioms off and on.
Malformed required names, native constructors with non-shareable generated defaults,
foreign-contract certificates and unsupported ancestor linkage remain rejected.
Only the refinement-owner admission check changes; no verifier rule, obligation,
axiom or assumption changes. Ordinary emission with the option off is unchanged.
`git-issue-466-js-constructors.dfy` repeats that runtime matrix with generic native
constructors, ghost parameters, descriptor-backed defaults and observable argument
order. Source builds, both wrapper-erasure settings, archives rebuilt from relocated
source, and separately translated producers and clients agree with C#. Wrong
constructor results and a reachable false assertion remain verification errors.
A native constructor with an array nested in a tuple retains its explicit
rejection, and an acyclic extern constructor retains the option-off allocation output.
`git-issue-466-js-refinement.dfy` repeats the runtime matrix with fully imported
classes in a direct refinement and a concrete descendant of an abstract refinement.
Distinct foreign namespaces return different values and print constructor traces,
so aliasing an ancestor or dropping native arguments changes the result. Source
builds, both wrapper-erasure settings, relocated archives and separately translated
clients agree with independently emitted C#. Wrong constructor results and a
reachable false assertion remain errors. Bodiless native constructors with
mutable tuple payload defaults, traits requiring generated members and refinements
without their own preloaded extern owner retain tested rejections.
`git-issue-466-js-partial-refinement.dfy` repeats the matrix with partial classes in
the group and both refining namespaces. Generic fields, generated constructors,
updates, descriptor-backed defaults and generated members calling recursive
siblings agree with independently emitted C#. Distinct foreign fields and methods
check each concrete namespace. Both wrapper-erasure modes, relocated archives and
separately translated clients are covered. Wrong constructor results, wrong field
and update results, and a reachable false assertion remain verification errors.
`git-issue-466-js-trait-refinement.dfy` repeats the matrix with imported ordinary
and generic traits in the group and both concrete refinements. Native factories,
generated implementations, ghost members and cross-namespace runtime type tests
agree with independently emitted C#. Native implementations capture the original
trait identities before generated initialization, so replacement is observable.
Two ordinary empty traits check that generated identities remain distinct. Both
wrapper-erasure modes, relocated archives and separately translated clients are
covered. Wrong reads, wrong generated fields and a reachable false assertion
remain verification errors. The same matrix covers generic ancestors and diamond
inheritance: native implementations retain every captured ancestor, generated
implementations list the same concrete namespace's ancestors, and cross-namespace
casts remain distinct. An ordinary generated parent and a transitive imported
ancestor with a generated body also compile in refinements. A fully
imported ancestor in an acyclic module is covered by
`git-issue-466-js-acyclic-ancestors.dfy`, with the same runtime matrix from source
and with the acyclic ancestor supplied by a complete archive input, including
generic ancestor identity checks and generated implementations. The existing
complete-group archive and separately translated producer/client comparisons
remain covered by the group-local hierarchy. An unrelated imported trait in the
same module still receives ordinary emission. Unsupported ancestor owners and library-only acyclic
ancestors have negative controls; qualified owners and instance members have
runtime controls below. Both option settings preserve ordinary emission
when no group uses the hierarchy; option-off output is unchanged.
`git-issue-466-js-required-ancestors.dfy` combines required acyclic ancestors
with required group and concrete-refinement owners, including abstract
intermediates. Independent C# runtime comparisons cover source, both wrapper
modes, scheduled resolution with additional axioms, a relocated complete ancestor
archive and separate producer/client translation. The producer contains the group;
the separate client consumes the ancestor-owner archive and receives a native
group implementation through that interface, checking shared ancestor identities.
The full foreign hierarchy still cannot form a whole-group termination certificate;
that rejection is retained. A native CommonJS cycle captures the
ancestor owner's exports and its generic and ordinary trait objects before
generated emission. Native callbacks then call a generated function through the
captured owner. Wrong results and reachable false assertions remain errors with
additional axioms off and on. Required-name validation and acyclic library-only ancestor producers retain rejection
controls. Generated ancestor bodies also compile.
Only compiler admission changes; no library, cache, verifier rule or default
emission path changes.
`git-issue-466-js-partial-native-constructors.dfy` extends that runtime matrix
with native constructors on partial classes. Generic and nongeneric generated
subclasses forward the descriptor prefix and non-ghost argument suffix to their
native bases. Generated methods call native functions, access imported fields,
allocate descriptor-initialized arrays and implement an acyclic ancestor trait.
The matrix covers required group owners, concrete refinements through abstract
intermediates, both wrapper modes, scheduled resolution, complete ancestor-owner
archive inputs and a separately translated client receiving a partial-class native
object. Independent C# execution agrees. Ghost fields remain erased. Wrong
results and reachable false assertions fail with additional axioms off/on.
Native constructors with inherited backing fields and mixed native/Dafny
constructors with a declared nullary native allocation now compile; the prototype-default matrix below qualifies their
initialization order. Non-shareable mutable storage and native constructors on
non-extern classes retain negative controls. An entirely imported class with the
same hierarchy still compiles.
Ordinary option-off constructor emission is unchanged. No verifier, library or
cache rule changes.
`git-issue-466-js-foreign-members.dfy` covers generated members on imported
traits, generated imported acyclic ancestors and ordinary generated ancestors,
generic companion methods, constants, static functions, qualified trait owners,
fully imported qualified classes, and qualified receiver methods and mutable
fields. Independent C# runtime adapters use C#'s enclosing-module type convention;
JavaScript adapters use explicit type owners. The source contracts are identical.
Captured trait identities, prototypes and names must survive generated extension.
The matrix includes concrete refinements through an abstract intermediate,
preloaded and require-based owners, both wrapper modes, scheduled resolution with
additional axioms, a relocated ancestor-owner archive and separately translated
producer/client execution. Wrong results and reachable false assertions must fail
with additional axioms off and on. Native constructors with unshareable generated defaults,
qualified constructor members and unsupported trait static fields, unbound receiver members, missing owners and
acyclic library-only ancestor producers retain explicit rejection controls.

`git-issue-466-js-qualified-partials.dfy` qualifies explicit native bases with
both native and Dafny constructors, generic descriptors, generated fields and
methods, required and preloaded owners, a group without extern module objects,
and concrete refinements through an abstract intermediate. Fixed expected output
and independent C# execution cover source, archive input and a separately emitted
JavaScript client. Native-side checks retain the base identities, require distinct
module-local wrappers and reject copying generated material onto the native base.
Incorrect-value and reachable-`assert false` controls run with and without
`--additional-axioms`. Native constructors with shareable direct and inherited
storage defaults are qualified by the prototype-default controls above.
Unshareable defaults and qualified constructor members retain their diagnostics.
Qualified native bases that overlap generated declaration slots or use in-group
owners not preloaded with their group remain rejected. Native and generated owners
must be distinct.

### Qualified static fields

In group members and concrete refinements, module constants and class static
constants may name a separate native owner with `{:extern "Owner.Path", "name"}`.
`TypeName_Companion` selects that explicit owner for field access before selecting
the enclosing generated class or native type. The ordinary selection code still
supplies the member name and any runtime descriptors. This covers the generic
constant path too, which bypasses the ordinary member-selection helper.

The binding denotes the supplied native property (or descriptor-parameterized
constant function); it does not copy the owner, install a new property or change
native initialization order. Concrete refinements retain the explicit owner
instead of rebasing it to their generated wrapper. As with other externs, the
native implementation must satisfy the declared Dafny interface. No verifier fact
or cache format changes. Ordinary acyclic and option-off emission is unchanged.

`git-issue-466-js-static-fields.dfy` compares independent C#/JavaScript execution
for module, class, generic and inherited constants, two distinct native owners,
and a member owner different from its imported type's owner. It combines the
three-member recursion, constants, datatype defaults, invariant witnesses and
trait-dispatch matrix in source runs. Complete-archive and separate-client
linkage use the corresponding concrete-counter variant: unverified extern
contracts with cross-module traits still fail the modular-termination archive
certificate, and that rejection remains a negative control.
Incorrect-result and reachable-false assertions remain failures. Qualified
constructor members retain their existing rejection.

#### Native trait constants

With `--recursive-modules`, a static extern constant declared on an explicitly
foreign trait may name its own two-argument native owner. Reads select that
owner and the compiled member name, independently of the trait companion or
concrete refinement namespace. Generic traits keep the ordinary descriptor
arguments and function-call convention; nongeneric traits use property reads.
Generated-only traits and selected acyclic foreign ancestors retain their
qualified-static-field diagnostic. Module/class static constants are qualified
separately in https://github.com/erniecohen/dafny/pull/672.

An imported constant emits no declaration or initializer. Selecting its explicit
owner therefore adds no early evaluation during companion construction. Generated
trait bodies are still copied onto the original native trait object, preserving
its identity and prototype. Their immediately invoked extension statement has an
explicit leading separator: otherwise a preceding datatype class assignment can
be parsed as a call to that class. Foreign providers must make native owners
available before reads and permit generated companion properties. Refinements
retain the constant's explicit owner rather than rebasing it to the wrapper.
No verifier rule, obligation or axiom changes.

`git-issue-466-js-trait-static-fields.dfy` covers distinct field and type owners,
generic descriptors for integer, boolean and sibling datatype defaults, concrete
and abstract refinements, native trait identity, source/archive/separate-client
execution and a datatype immediately preceding a native companion. The independent
C# reference changes only these static-only traits to classes, because C# does
not honor qualified constants on trait companions; no instance or subtyping
observation is made. Static signatures, bodies, foreign values and client code
are preserved. Wrong-result and reachable-false controls fail in both axiom modes;
constructor qualifiers, generated-only trait constants and acyclic ancestor
constants retain checked diagnostics. This slice does not complete milestone 7.

### Separately produced JavaScript ancestor groups

A native trait in a recursive group, or a concrete refinement of one, already
receives identity-preserving companion emission from its own producer. A later
group can therefore extend that trait through a complete `--library` archive
without emitting its ancestor again. The archive preserves validated group
ownership; the consumer still requires a separately compiled JavaScript producer,
linked before the dependent group. An archive alone supplies no runtime code.
This relaxes only the compiler admission check, using the same group/refinement
predicate as existing companion emission. It adds no verifier fact or emission.

The check visits every imported ancestor, including transitive ancestors.
Uncompilable ancestors remain rejected. Library-only acyclic ancestors also
remain rejected: an ordinary producer need not preserve their native identity or
install generated companion members. They must be compiled together with the
dependent group, rather than assuming the group-aware producer convention.

`git-issue-466-js-group-ancestor-libraries.dfy` compares independent C# and
JavaScript execution, including generated companion functions and constants,
generic forwarding, captured native identities, generated implementations and
concrete refinements. It covers complete archive inputs and two separately
translated recursive groups, including a refined ancestor owner. Wrong-result
and `assert false` controls remain verification errors with additional axioms
off and on; an acyclic library-only ancestor and the option-off cycle remain
rejected.

### Initialization boundaries retained

Native constructors can read shareable generated defaults from subclass
prototypes, including defaults for inherited backing storage. Native writes
create instance properties and survive `super`; explicit Dafny constructor
assignments still run afterward. This is the prototype-default lowering
qualified by https://github.com/erniecohen/dafny/pull/685.

Direct non-null array defaults use per-receiver lazy accessors. Each field's
WeakMap caches the fresh empty array for that receiver, including reads during
`super` and reentrant construction. A prototype read does not replace the
accessor or share its array with instances. Native writes before or after a read
install an ordinary own property, so generated initialization cannot reset them.
Empty multidimensional arrays and arrays with generic element types need no
instance descriptors and use this same lowering.

Arrays inside datatype payloads or compiled witnesses, other mutable defaults,
and per-instance-descriptor-dependent defaults retain the shareability diagnostic;
codatatype defaults remain excluded. Mixed native
and Dafny constructor bodies require a declared bodiless nullary extern
constructor. Native callbacks requiring generated instance descriptors must wait
until those descriptors have been initialized after `super`.

Python's deferred foreign imports, qualified separately in
https://github.com/erniecohen/dafny/pull/638, allow callbacks after the generated
classes and public wrappers exist. They cannot resolve an early class-definition
cycle: defining a generated class needs its foreign base, while initialization of
that foreign base's module demands the unfinished generated class or wrapper.
The foreign module must defer that callback itself. Substituting a temporary base
would change class identity, method resolution, metaclass selection and class
creation hooks; replaying opaque foreign initialization is not a sound general
lowering. The early-cycle runtime rejection control in that change remains
applicable; this JavaScript change adds no Python initialization workaround.

`git-issue-466-js-extern.dfy` checks each group-specific foreign linkage rejection.
Archives with arbitrary extern contracts still cannot provide the modular
termination certificate required by cross-module trait implementations; the
library comparison for group-local hierarchies uses a concrete-counter variant
and retains that rejection as a negative control. A hierarchy inheriting an
acyclic foreign trait also introduces cross-module trait contracts: even its
concrete-counter variant cannot be archived together with arbitrary extern
contracts. A separate negative control retains this certificate restriction;
the positive archive-input comparison archives the acyclic ancestors alone.

This milestone depends on https://github.com/erniecohen/dafny/pull/535. It adds
no verifier rule, axiom or trusted assumption. Programs without a recursive
group and groups without extern declarations use their existing emission paths.

## Remaining compilation work

The seven admitted executable targets have runtime comparisons for three-member function
recursion, constants whose dependencies follow no module order, mutually recursive
datatypes, defaults and witnesses, traits, refinement and library inputs. The
compiled-DAST `dfy` target remains unqualified for the reasons below; the separate
`dfy-source` mode provides a proof-preserving source round trip. Further foreign-linkage
qualification must preserve the same matrix; parsing or native compilation alone
does not establish support.

No additional group-specific boundary is recorded for C# or Java beyond their
ordinary backend restrictions. The remaining group-specific or foreign-interface
boundaries include:

| Target | Remaining boundary |
| --- | --- |
| Go | Cycles across packages that remain separate (diagnosed for GOPATH and module build/run), generated methods outside the chosen native owner, and module execution without the embedded runtime or with `--standard-libraries`. Externally managed runtime/dependency versions require translation and an external Go build. Native-owner placement, module-qualified imports and embedded-runtime module build/run are supported. |
| Python | Callbacks requesting any export that is still unfinished remain rejected, including base-import and class-creation-hook cycles. Classes with a checked entirely generated ancestor DAG complete in topological order before foreign-base imports and are available to initialization callbacks; native ancestors, including those reached through generated traits, stay on the late path. Completed exports, wholly omitted package groups and dotted foreign owners are supported. Ordinary acyclic dotted-package restrictions remain. |
| JavaScript | Native constructors with codatatype, mutable datatype/witness payloads or instance-descriptor-dependent generated defaults; direct descriptor-free fresh-array defaults are supported; mixed native/Dafny constructors without a declared bodiless nullary extern constructor; qualified partial bases through generated declaration slots or in-group owners not preloaded with their group; qualified constructor members; qualified static fields on generated-only traits or acyclic imported ancestors; library-only acyclic imported ancestor producers. Disjoint preloaded native subnamespace bases, module/class/foreign-trait qualified static constants and separately produced ancestor groups are supported. |
| Rust | Native-owned trait storage requires the explicit `rust_trait_storage` contract below; external-crate reexports use its `"external"` form with provider-owned runtime upcasting and no generated inherent bodies. Complete native groups support archive and separate Cargo producer/client linkage when their unchecked extern contracts require no modular-termination certificate; cross-module inheritance requiring such a certificate remains rejected. Unannotated/non-class storage, extern trait/field declarations and foreign enclosing paths on generated bodies retain diagnostics; ordinary trait/implicit-default restrictions remain. |
| C++ | Descriptor-dependent trait inheritance, constrained datatype-invariant witnesses, and the ordinary backend limitations documented below. Generated class defaults, generic calls, datatype grounding, native newtype witnesses and generic subset-witness companions carry lazy default factories under the option. |
| Compiled-DAST Dafny (`dfy`) | The printer and execution pipeline are unimplemented even for acyclic programs. This is distinct from the supported proof-preserving `dfy-source` mode. |

The Python milestone depends on https://github.com/erniecohen/dafny/pull/535,
through it https://github.com/erniecohen/dafny/pull/533, and through that
https://github.com/erniecohen/dafny/pull/529. Python foreign linkage is described
above. Its remaining foreign-initialization boundary is an import that demands a
generated declaration still being defined; ordinary dotted extern dependencies
outside groups retain their package restriction. The compiled-DAST `dfy` target
remains rejected for the capability reasons below. C++ group emission and the
separate proof-preserving `dfy-source` mode are qualified below.
This milestone does not complete issue 466.


## Compilation boundary diagnostics

The remaining unsupported initialization and ownership cases do not justify
inventing storage layouts, placeholder classes or runtime default descriptors.
The group-specific paths therefore preserve the following boundaries:

- Rust group compilation supplies backing storage for mutable trait fields and
  constants without defining expressions on generated classes, including
  inherited fields from acyclic ancestors. Mutable storage uses the ordinary
  `dafny_runtime::Field<T>` representation; constants use their declared value
  type. Trait getter/setter methods dispatch to the concrete class storage;
  inherited generic signatures retain the original borrowing convention.
  Constructor assignments and the initialization separator track these fields
  exactly like class-owned fields, preserving the receiver through parallel
  assignments. Computed trait constants keep their existing generated getter.
  Ghost fields are erased. Native owners require the explicit storage contract
  described below; unannotated owners, extern trait/field declarations and
  non-class implementations remain diagnosed before lowering. Implemented
  functions,
  methods and constructors cannot specify another foreign enclosing path:
  generated bodies belong to their declared type. This check covers group
  members, concrete refinements, static members and complete library inputs;
  the existing more specific refinement diagnostics remain in place.
  `git-issue-466-rust-boundaries.dfy` compares accepted class-owned storage and
  trait calls with independent C# source/archive execution, and checks direct,
  inherited, constructor, static, ghost and reachable-false controls.
- Python public wrappers expose completed generated declarations without
  placeholders. Requesting a known but unfinished declaration now raises
  `AttributeError` explaining that foreign initialization must defer the
  callback. Unknown exports retain ordinary `AttributeError` lookup, and the
  compiler does not intercept errors from importing a foreign module. The
  early-export runtime matrix retains class, constructor, companion and
  separate-package identity checks and tests the diagnostic during a real
  class-definition cycle.
- C++ uses generated default factories for the qualified generic cases below,
  including generic subset-witness companions. Descriptor-dependent trait
  inheritance retains its explicit diagnostic: factory placement across inherited
  storage has not been qualified. The shared runtime ABI is unchanged.

JavaScript constructor/storage combinations retain the initialization-order
rejections explained above. Acyclic library-only ancestor producers remain
rejected: an archive compiled without its dependent group does not certify that
its generated JavaScript preserved the native trait object. Accepting an older
producer merely because the consumer can inspect its source would risk losing
runtime identity. Separately produced recursive ancestor groups remain supported.
Python cannot replay opaque foreign initialization to finish a class-definition
cycle. Rust native storage requires the explicit field-accessor contract below; a
foreign owner cannot receive generated bodies by ignoring its path.
The compiled-DAST `dfy` target still has neither a printer nor an execution
pipeline; `dfy-source` remains the supported proof-preserving source round trip.
These are intentional checked or runtime boundaries, not new support claims.
With these boundaries diagnosed, milestone 7 is complete: each admitted
target runs the three required shapes and the `dfy` target is rejected by name
(https://github.com/erniecohen/dafny/issues/466#issuecomment-7693824019).

No verifier rule, axiom, assumption or obligation producer changes. The new
emission and diagnostics are confined to `--recursive-modules`; ordinary
option-off compilation retains its existing behavior.


## Rust group emission

Rust places each group in one generated container. Member modules remain distinct
inside it, and public facades at the original module paths re-export their
contents. This preserves type identity, associated constructors, constants,
entry-point calls and references from separately translated clients. Rust permits
forward module references, so no runtime initialization ordering is required.
Container names are chosen deterministically from member names and checked for
collisions after Rust identifier escaping. Nested facade modules merge with other
modules at the same enclosing path.

The Rust milestone depends on https://github.com/erniecohen/dafny/pull/535.
It extends only the existing experimental option and changes no verifier rule.
Extern modules, types and members retain the ordinary Rust linkage convention.
Each member keeps its extern attributes and `requiresExterns` flag when moved into
the container. Imports still start at the translation root's `_dafny_externs`,
not at the container; two-argument member externs still name their foreign path
directly. The public facades re-export imported types and default classes as well
as generated declarations. Foreign implementations can therefore name sibling
types and complete generated classes through the same public paths as in an
acyclic program; they never name the group container.

With recursive groups enabled, module externs may specify both their public name
and foreign namespace, and class externs may specify their foreign namespace and
type name. A mixed trait implementation forwards its foreign slots to native
inherent methods while generating its remaining slots. Ordinary acyclic emission
retains its existing diagnostics. Abstract refinements of a group member
containing extern types are allowed: they emit no imports or implementations.
The complete extern runtime matrix includes such an abstract refinement of the
member containing a fully imported foreign class.

Concrete refinements may inherit, extend or introduce extern classes with
native-owned storage and allocation. Generated field accesses use the ordinary
Rust field layout (`dafny_runtime::Field<T>` for mutable fields). Native class
refinements require the native storage contract below for inherited trait fields. Generated group classes retain
computed trait constants and backing storage for inherited mutable fields and
constructor-assigned trait constants. The `git-issue-466-rust-trait-storage.dfy`
matrix covers diamonds, generic and concrete actual types, function/reference
fields, trait-typed aliases,
default trait methods, generated refinements, conditional and parallel
initialization, source/archive
execution against independent C#, and fresh/cold/warm/audit resource identity.
Separate producer/consumer translation uses public trait paths and the normal
translation record. Each resolved inherited field has one class backing cell;
trait interfaces introduce no extra storage, so diamond and alias views read and
write the same object. Accessors preserve the field's instantiated type while
retaining the trait signature's borrowing convention. Constants remain protected
by Dafny's constructor-assignment checks. This changes executable lowering only,
without adding verifier facts or changing obligations.
Unannotated foreign-owned storage retains the explicit diagnostic described above.
Trait parents follow the ordinary Rust implementation rules. Executable
members may be bodiless foreign members or implemented functions, methods and
constructors, including functions with method bodies. An implemented extern member
may rename itself, but may not name a different foreign enclosing path. A refinement
can add or rename foreign members, introduce generic foreign classes, and generate
inherent implementations on those classes. Ghost declarations remain erased.

The refining module imports each class by its compiled name from its own foreign
namespace beneath the translation root's `_dafny_externs`. Ordinary class lowering
then emits inherent implementations on that imported type, including generated
members inherited through an abstract refinement. Each refinement therefore has
its own foreign identity, as in independent C# emission; it does not alias the
ancestor's foreign type or attach generated methods to that ancestor type. Foreign
source must supply each refined type and its bodiless foreign members. Generated
constructors use the type's ordinary zero-argument Rust `_allocate_object()` hook,
then execute
the Dafny constructor body. Bodiless foreign constructors continue to pass their
arguments directly to the allocation hook. No layout is inferred for the foreign
type. This also works with renamed generic classes, nested namespaces and separate
producer/client translation.

Wholly foreign trait parents retain their ordinary ownership convention.
Mixed parents instead get generated forwarding methods for their foreign slots. Foreign source supplies
the trait implementations and upcast support for wholly foreign types and parent
traits not implemented by generated class methods. An empty foreign implementation
can select a trait's generated default methods. These declarations name the public
refining namespaces, without referring to the group container.

Other concrete refinements containing extern types remain rejected, with the type,
refining module and supported class shape named in the diagnostic. Inherited trait
fields still require getter/setter lowering; ghost fields remain erased.
Members with bodies and a foreign enclosing path remain unsupported: a generated body belongs on the refining type. A refinement
chain through an abstract intermediate module still checks its concrete descendant.
Inherited bodiless extern members with explicit foreign paths remain supported. No
new verifier fact or check is involved, and compilation without
`--recursive-modules` is unchanged.

Rust's existing implicit datatype-default and general-trait limitations remain:
the runtime comparisons use the existing three-member producer with explicit
initializers for nonempty arrays and reference traits (`--general-traits=legacy`).
C# comparisons disable wrapper erasure, which Rust already disables.

Empty arrays may omit their element initializer, including when the zero extent
is computed at runtime. Rust's required `--enforce-determinism` already makes
verification prove that an array without an initializer has a zero extent.
For allocations that would otherwise require default elements, the group lowering
evaluates every dimension once, in source order, and checks that at least one is
zero before allocating and finalizing the empty array. The check halts even with
verification skipped if all extents are nonzero. There are no element slots to
initialize, so recursive datatype and invariant-bearing element types need no Rust
`Default` implementation or evaluation of a witness. Generic auto-initializable
parameters retain the backend's existing Rust `Default` bound. Explicit element
initializers retain their existing lowering. Nonempty arrays still require an explicit
initializer under `--enforce-determinism`; this does not add general datatype
default construction or change verification. Programs without a recursive group
retain their existing array emission.

`git-issue-466-rust-empty-arrays.dfy` compares source and complete-archive execution
with independent C# emission for the existing recursion, constants, recursive
datatypes, witnesses, traits and refinement matrix. It adds dynamic empty arrays
of different ranks, a zero in each dimension position, generic elements and
inherited allocation in a refinement. A function-by-method prints the dimension
evaluation order, including dimensions after a zero extent. Controls retain the
verifier's nonempty-array and reachable-false failures, exercise the runtime halt
with verification skipped, and compare emission with the option off.

`git-issue-466-rust.dfy` compares the resulting recursion, constants, values,
witness construction, traits, refinement and complete-archive execution with C#.
It also tests repeated declaration names, nested groups, Rust keywords, entry-point
arguments and a separately translated producer/client pair compiled into one crate.
The facades export constructors through their types; clients do not need the
private layout of a group container. `git-issue-466-rust-rejected.dfy` supplies
module/type extern arity controls and a qualified mixed-slot rejection control
and a refinement-with-extern-types control.

`git-issue-466-rust-extern.dfy` compares foreign linkage with C#'s independent
module emission for three-member recursion, constants without a module order,
mutually recursive datatypes, explicit defaults, member-invariant witnesses,
reference traits, refinement and complete library archives. A separately translated
producer/client pair also links through the public facades with the same foreign
source. The archive variant uses a concrete counter: arbitrary extern contracts
cannot receive a modular termination certificate; the source comparison separately
checks the cross-module trait implementation. No certificate or runtime-trust rule
is changed. It covers zero- and one-argument module externs, nested foreign names,
renamed instance members,
two-argument static members, partial foreign classes and foreign implementations
of generated class methods. An extern round trip of a mutually recursive datatype
checks sibling type identity across the foreign boundary. The ordinary Rust extern
tests are option-off controls.

`git-issue-466-rust-imported-refinement.dfy` extends the complete extern runtime
matrix with concrete refinements of fully imported classes. Independent C# and
Rust runs compare three-member recursion, unordered constants, recursive datatypes,
explicit defaults, invariant witnesses, traits, refinement and complete archives.
Distinct foreign return values check the identity of each refining namespace;
a renamed generic foreign class transports a recursive datatype. A separately
translated client exercises the producer's foreign imports through the translation
root. Controls cover native-owned class fields, including fields added by a
refinement, and retain the rejection of unannotated inherited trait fields and members whose
bodies name a foreign enclosing path. A reachable false assertion after foreign construction and a call
remains rejected. This milestone adds no verifier fact, axiom or assumption, and
changes no emission with
`--recursive-modules` disabled.

`git-issue-466-rust-extended-refinement.dfy` qualifies extensions and newly declared
foreign classes against independent C# emission using the same full runtime matrix,
complete archives and separately translated producer/client pair. It adds a
renamed foreign member and a generic foreign class in a refinement, a ghost
function used by a proof, and another foreign member above an abstract refinement.
Distinct foreign return values check the refining namespaces, and foreign generic
round trips preserve recursive datatype values. Both an incorrect result assertion
and a reachable false assertion after a new foreign call remain rejected.
The eligibility check depends on the kinds of compiled members and the class
layout, rather than whether declarations were copied by refinement. Compilation
with the option disabled and all verifier rules remain unchanged.

`git-issue-466-rust-partial-refinement.dfy` extends the same runtime matrix with
generated functions, methods and function-by-method bodies on foreign classes,
including a renamed generic class transporting values through a foreign member.
It compares independent C# and Rust source runs, complete archives and separately
translated producer/client outputs. A concrete descendant above an abstract
refinement exercises inherited implementations and another generated method;
distinct foreign return values distinguish the refining namespaces. Incorrect
result and reachable false assertions remain rejected after a generated method
calls a foreign member. A constructor with a compiled field retains its layout
rejection, alongside the existing fields and foreign-enclosing-path controls.

`git-issue-466-rust-constructor-refinement.dfy` qualifies generated constructors
using the same independent C#/Rust runtime matrix, complete archives and separate
producer/client translation. An unnamed constructor calls foreign setters in order;
a named generic constructor transports a recursive datatype. Both are inherited
through an abstract refinement, with distinct foreign namespaces for the concrete
types. Foreign setter traces detect skipped, duplicated or reordered execution.
Incorrect-result assertions for both classes and a reachable false assertion remain
rejected after construction. A constructor with a body naming a different foreign
enclosing path has its own explicit rejection control. Allocation remains supplied
by foreign source; generated constructors use native-owned ordinary field storage.
No verifier rule, fact or assumption changes.

`git-issue-466-rust-trait-refinement.dfy` qualifies generated and wholly foreign
implementations of a generic trait against independent C# emission through the full
runtime matrix, complete archives and separate producer/client linkage. The trait
inherits a default method and an erased ghost field. Concrete descendants through
an abstract refinement use their own trait and foreign type identities. Calls
through generic trait objects and parent upcasts preserve recursive datatype values;
distinct foreign tags check the namespace pairing. Incorrect-result assertions for
both implementation paths and a reachable false assertion remain rejected. A negative
control rejects a compiled field inherited through two traits. The formerly rejected
mixed implementation is admitted by the later foreign-groups qualification. This
changes no verifier rule or default-option emission.

`git-issue-466-rust-body-refinement.dfy` qualifies locally named extern members
with bodies through the same full C#/Rust runtime matrix, complete archives and
separate producer/client linkage. Renamed functions, methods and constructors,
generic functions and function-by-method bodies use ordinary generated
implementations on their imported foreign type. Concrete descendants through an
abstract refinement retain their own foreign identities. Foreign source supplies
allocation and bodiless members; it must not duplicate the generated bodies.
Constructor arguments are passed only to the generated body, after zero-argument
allocation. Evaluation and setter traces detect duplicated, skipped or reordered
execution. Bodiless foreign constructors retain their ordinary argument-taking
allocation hooks. The adjustment applies only to Rust programs containing a
recursive group; emission without the option remains unchanged.

Incorrect-result assertions for constructors, functions and function-by-method
bodies, and a reachable false assertion after a generated method call, remain
rejected. Functions and constructors with bodies naming a foreign enclosing path
remain explicitly rejected. Fields inherited from traits remain rejected as well.
This changes no verifier rule, fact or assumption.

`git-issue-466-rust-foreign-groups.dfy` qualifies compiled class fields through
concrete refinements, qualified module/type imports and mixed trait slots against
independently compiled C#. Foreign source supplies the field layout and allocator;
it must not duplicate generated inherent methods, mixed trait impls or upcasts.
A wholly foreign trait parent still supplies its own impl and upcasts. Foreign
slots in a mixed parent use unqualified native hook names, including renamed
hooks, and the ordinary generated signature, borrowing and return-value rules.
Native layouts and hooks remain extern implementation obligations. Public imports
and qualified owners start at the translation root, including when separately
translated clients use `--rust-module-name`.

The regression compares complete source and archive execution with both ordinary
and scheduled resolution, and audits fresh, cold, warm and checked translation
and result replay with identical verdicts and per-VC resource counts. It checks
cache hits explicitly and retains incorrect-result and reachable-false controls.

## C++ group emission

C++ joins the executable targets under `--recursive-modules`. The ordinary C++
backend retains its existing feature limits when the option is off. The opt-in
requires a C++17 compiler and GMP development headers and libraries (`gmpxx` and
`gmp`). On macOS the compiler also queries `brew --prefix gmp` for the package
include and library directories.

Namespace declarations precede every value wrapper. Each inductive datatype
wrapper holds one shared pointer to a const payload; payloads are defined only
after all wrappers and classes are complete. Every datatype edge therefore has
finite native layout, including edges between different members and edges through
single-constructor records. Factories construct the selected payload directly,
without first evaluating a default. Equality and hashing inspect the constructor
and fields, so sharing does not turn value equality into reference equality.
Defaults follow the resolver's grounding constructor, and invariant-bearing
datatypes call their checked witness. Wrapper erasure and destructor emission
use the same erasure decision.

Class declarations are emitted after their trait ancestors, including crossing
ancestor edges between siblings. Trait calls use virtual methods and virtual
inheritance. Initialized constants and compiled subset witnesses are methods;
their bodies follow the completed declarations. Constant chains are evaluated
on use rather than in native static-initialization order. Refinement retains
its original sibling identities, as in the other qualified targets.

Unbounded integers use `mpz_class`. Literals are constructed from their decimal
text, without a machine-integer intermediate. Division uses a nonnegative
Euclidean remainder and the exact quotient `(a - remainder) / b`, including
negative divisors; see the [GMP division contract](https://gmplib.org/manual/Integer-Division).
Native array lengths and indices are checked for nonnegativity and `size_t`
representability before direct word export (without an unsigned-long intermediate). Array initialization preserves the element's compiled witness.
A failed runtime `expect` or checked conversion returns a failure exit status.

This qualifies the shared recursion, constants, mutually recursive datatypes,
defaults, witnesses, traits, refinement and complete-library matrix, with wrapper
erasure enabled and disabled. `git-issue-466-cpp-groups.dfy` compares independent
C# and C++ execution for source and archive inputs, audits fresh/cold/warm/cache-check
verdicts and per-VC resources, and asserts warm translation/result hits. Additional
controls exercise structural hashing, crossing trait ancestors, large integer
arithmetic, signed division, array witnesses and native error propagation.
Wrong-result and reachable-false controls must fail before native emission.

The backend's ordinary runtime-descriptor limitation remains outside the opt-in
path. With the option, generated default factories preserve the qualified
constrained defaults described below. Descriptor-dependent trait inheritance
and constrained datatype-invariant witnesses
retain checked boundaries. This qualification
does not add support for higher-order values, codatatypes, external classes,
multidimensional arrays, ordinals or real arithmetic. It changes no verification
rule, axiom or assumption. The unrelated ordinary-runtime set-disjointness lookup
is corrected from `other.find` to `other.set.find`; both overlapping and disjoint
sets are runtime controls.

### Native newtype witnesses

With `--recursive-modules`, a native integer newtype may supply a compiled witness,
including parameters marked `(0)`. Its companion declares a static `Witness`
returning the native carrier. Type arguments remain on the companion, definition
and call; auto-initializable parameters also receive lazy default factories as
described below. The body follows all module declarations and evaluates the source
witness on demand, preserving sibling references and separate refinement
companions without static initialization order. The native carrier alias stays
erased; its source witness does not. `get_Default` forwards the same factories to
the instantiated companion witness.

The existing source well-formedness check proves the witness satisfies the newtype
constraint and hence its selected carrier bounds. No new verifier fact is emitted.
The runtime helper represents the evaluated witness as an exact GMP integer;
a native source base is converted through its exact decimal spelling. For a
carrier with `digits` value bits it checks `0 <= x < 2^digits` when unsigned,
or `-2^digits <= x < 2^digits` when signed. The magnitude is exported into the
corresponding unsigned carrier. For negative values, `-(magnitude - 1) - 1`
constructs even the signed minimum without overflow or an out-of-range signed
conversion. Thus the result is the same mathematical value as the checked source
witness. An unverified out-of-carrier witness is rejected instead of truncated.
The witness is evaluated once per default request; this adds no global initializer.

`git-issue-466-cpp-native-witnesses.dfy` compares independent C#/C++ source and
complete-library execution for all eight integer carriers, nonzero and sibling
witnesses, native newtype bases, refinements through abstract modules, array,
datatype and class defaults, both wrapper-erasure modes and scheduled resolution
with additional axioms. Parameterized witnesses add two distinct actual types,
two type parameters, a recursive-datatype actual, generic class fields and
refinements; their positive runtime comparisons use independent C# emission.
Separately translated producer/client sources link in
one translation unit, preserving the runtime header's existing linkage convention.
A native harness checks minima, maxima, zero, native-source conversions and both
out-of-range neighbors for every carrier under undefined-behavior sanitization.
Incorrect-result, reachable-false and invalid-witness controls remain failures.
Constrained grounding and auto-initializable native-witness controls now check
successful preservation of their source defaults; the factory suite below checks
remaining descriptor boundaries. Ordinary option-off lowering is unchanged.

### Generated C++ default factories

A source type's default cannot be reconstructed from its C++ carrier alone.
For example, a positive integer subset with witness `17` and a negative subset
with witness `-11` both erase to `mpz_class`. Under `--recursive-modules`, generated
declarations needing a `(0)` parameter receive a `std::function<T()>` factory.
Generated classes store those factories before their ordinary fields are
initialized; their instance methods use the stored factories. Retained datatype
instance members receive factories as explicit formals, including internal calls;
the immutable payload layout is unchanged. Calls on retained datatype values use
value access rather than class-pointer access. Generic/static calls forward the
required prefix. Native-witness companions use the same prefix.
Static constants on generic owners preserve both owner type arguments and the
factory prefix. No new option, shared runtime type or runtime-header change is
introduced. Output without `--recursive-modules` is unchanged.

A concrete factory returns the existing compiled witness, empty collection,
reference default or datatype grounding value. Non-null array defaults allocate
an empty array through the existing runtime API; nullable arrays retain null.
The native control checks both non-nullness and zero length. Datatype grounding substitutes
source actual types into constructor fields before producing defaults; it does
not reconstruct a constrained argument from the erased carrier. The existing
carrier-only C++ datatype constructor stays available, while emitted Dafny defaults
use explicit grounding factories. Erased wrappers follow their ordinary erasure
rule. Factories stay lazy and capture required factories by value, so forwarding
through a temporary generated receiver cannot retain a dangling `this` pointer.
The correctness argument is substitution: each supplied factory returns the
concrete source default; forwarding and field initialization use that same
factory, and grounding construction applies this property recursively to its
fields. No verifier rule, axiom or obligation changes.

`git-issue-466-cpp-default-factories.dfy` compares C# and C++ execution for source
and complete archives, both wrapper-erasure modes, scheduled resolution and
refinements. Separately translated producer/client sources link using the existing
runtime convention. A sanitized native control checks laziness, exact invocation
counts, escaping closure lifetime and native companion defaults. Negative and
reachable-false controls remain failures in both axiom modes. The independent
C# oracle inlines two pure constant witness-function bodies because its native
witness static fields otherwise reference unavailable descriptors; it explicitly
initializes the empty array because its generic non-null array default is null.
The C++ fixture retains the witness calls and implicit array default.

`git-issue-466-cpp-factory-scopes.dfy` additionally qualifies defaulted outputs,
array allocation and internal calls in retained generic datatype instance members
with both carrier and constrained actuals. It selects the existing reference-trait
mode with `--general-traits=legacy` and uses `--relax-definite-assignment`
to exercise implicit output initialization and disables wrapper erasure for the
instance-call checks; erased-wrapper instance calls are outside this qualification.
Trait-derived generic classes preserve their existing carrier defaults for safe
actuals such as `int`, `bool` and empty sequences, including instance storage
and arrays. An empty sequence default does not consult its element default. Their
method-level `(0)` parameters still receive factories. A carrier boolean default
may differ between backends; the runtime comparison checks its consistency rather
than selecting one allowed boolean value.

Trait-derived classes have no inherited factory-placement contract. Instantiations
requiring a constrained witness, an outer default factory or a non-null array
default therefore remain rejected at the use site, rather than rejecting every
generic class declaration. Auto-initializable trait parameters and constrained
datatype-invariant witnesses retain their diagnostics. No native storage
contract is introduced for those cases.

`git-issue-466-cpp-receiving-formals.dfy` qualifies transport through unconstrained
class formals, generic trait views and opaque extern signatures. Default factories
are requested per receiving `(0)` formal, rather than by the actual type alone.
Thus `Holder<T>` with `T(0)` and `Holder<array<int>>` need no holder factory when
`Holder`'s formal lacks `(0)`. Mixed generic owners still forward factories for
their other `(0)` formals, and inherited storage requiring factories remains
rejected. Trait/opaque signatures introduce no default storage. Its independent
C# runtime oracle omits only an unused opaque signature and the C++-specific
`{:extern "struct"}` forward-declaration hint; runtime subjects stay unchanged.

The scope test's ordinary variant retains `(0)` parameters, defaulted outputs,
array allocation, internal datatype calls and generic instance members. Ordinary
C++ cannot compile generated traits or the GMP subset witness, so only that
witness and the inheritance edge are removed; the source trait remains explicitly
excluded from native emission with `{:compile false}`. Static `(0)` declarations
also remain compiled. The ordinary backend misorders template headers for a
generic instance member on a generic owner; that owner-independent member is
retained on a nongeneric owner instead. The ordinary client calls an
unconstrained boolean identity because concrete descriptor actuals are already
unsupported without the flag. Its C++ source and header must match checked-in
SHA-256 digests produced by the review commit named in the oracle file. Both baseline and candidate compile and execute that variant.

### Generic subset-witness companions

Under `--recursive-modules`, a compiled subset witness receives lazy default
factories for its `(0)` parameters, just as a native newtype witness does. Both
`Witness` and `get_Default` preserve the subset's complete type-argument list and
factory prefix. A default in a generic class, array or enclosing witness therefore
uses the source subset witness rather than the erased carrier's default. Aliases
bind the subset's own formals, including unused and reordered parameters, after
every sibling carrier has been forward-declared. Witness bodies remain after the
completed declarations; no eager static witness or shared runtime ABI is added.
The carrier still has to satisfy the existing storage restrictions.

`git-issue-466-cpp-subset-companions.dfy` compares scalar, sequence, nested and
crossing datatype carriers with independent C# source/archive execution, including
refinements, multiple factories and descriptor-free generic subsets. C# has an
existing static-witness descriptor-capture limitation, so its oracle inlines only
the definitionally equal `Seed` and `Empty` witness bodies (`7` and `[]`), retaining
the original constraints, type parameters and clients. Direct native companion
calls, fresh/cold/warm/audited per-VC identity, wrong-result, reachable-false and
trait-exclusion controls qualify the new path. Native probes specialize the
witness callees to observe the forwarded factory values; the independent Dafny
runtime comparisons use the original function bodies. The ordinary C++ output
oracle in the factory-scope test is unchanged.

Forward declarations alone do not solve descriptor-dependent trait inheritance:
the most-derived C++ constructor must initialize virtual trait bases, and inherited
field defaults need factories for the substituted ancestor formals. No placement
or multiple-inheritance initialization contract is introduced here. Those cases
retain `trait default factories require an inherited descriptor placement contract`.

## Resolved-Dafny qualification boundary

The internal target `dfy` also remains rejected. It is the
`ResolvedDesugaredExecutableDafnyBackend`, whose compiler sends DAST to
`PrettyPrinter.PrettyPrint`. That printer is an unimplemented placeholder:
`D2DPrettyPrinter` calls `WrapException.Throw`, which currently reports the
unrelated `/runAllTests` unsupported-feature diagnostic. An ordinary acyclic
program already reaches this placeholder. In addition, the backend inherits
the no-op target runner and emits no main call. There is no implemented emitted
program or execution pipeline on which to compare the required runtime behavior.

The regression checks a specific group diagnostic for both source and archive
inputs, and an acyclic control checks the current printer-placeholder failure.
Its compiled-DAST printer remains unimplemented. The separate proof-preserving
source mode below qualifies a source round trip without changing that target. Neither a successful DAST construction nor the inherited runner's
success status would establish a runtime comparison.

Both decisions retain the existing admission check before target emission and
native compilation. Unknown targets retain the generic diagnostic. No verifier
rule, fact, axiom, trusted assumption or obligation producer changes. With the
option off, the existing emission and diagnostics remain unchanged.


## Proof-preserving Dafny source output

The experimental hidden `translate dfy-source` subcommand is a separate opt-in
mode. It serializes the pre-resolution source snapshot using the existing source
printer, retaining contracts, ghost statements, loop specifications, subset
constraints, export sets and refinements. All parsed modules are retained,
including `{:compile false}` proof dependencies and modules loaded from libraries.
No DAST lowering, main wrapper, verification suppression or new proof fact is used.

For example:

```text
dafny translate dfy-source --type-system-refresh --member-invariants --recursive-modules input.dfy --output printed
dafny verify --type-system-refresh --member-invariants --recursive-modules printed-DafnySource/printed.dfy
dafny run --target cs --type-system-refresh --member-invariants --recursive-modules printed-DafnySource/printed.dfy
```

The output directory prevents the default output name from overwriting its input.
`build --target dfy-source` also emits source; `run --target dfy-source` rejects
direct execution. Re-verify and run the emitted file explicitly. Use the same
language and verification options and any external dependencies on each pass.
Source output does not retain an archive's trust status or manifest: included
library bodies are checked again as source. If standard-library modules were
expanded, use `--standard-libraries:false` on the next pass to avoid duplicates.
Native compilation ownership options (`--outer-module` and translation records)
are rejected rather than changing source identities. The existing `dfy` target
and its placeholder/admission diagnostics are unchanged.

The source round-trip regression covers three-member function recursion,
out-of-order constants, mutually recursive datatypes, defaults and witnesses,
traits, refinements, abstract groups, archive inputs and library dependencies.
Its additional fixture retains pre/postconditions, a subset constraint, loop
invariants/decreases, an export view and a non-compilable ghost proof module.
Original and emitted programs are verified and executed independently; the
runtime matrix also uses Go as an independent backend. Fresh/cold/warm/oracle
verification compares per-VC outcomes and resource counts, and repeated emission
under the resolution oracle must remain byte-identical. Incorrect-result and
reachable-false assertions survive deliberate unverified emission. A manually
contract-erased division example fails re-verification, demonstrating why the
compiled-DAST target cannot substitute for source preservation.

`git-issue-466-js-prototype-defaults.dfy` qualifies native reads before generated
constructor initialization, preserved native writes, constructor-assigned constants,
inherited storage and explicit Dafny initialization. Independent C# execution
agrees for two instances, generic classes with descriptor-independent defaults,
concrete refinements, both datatype wrapper modes and scheduled resolution.
Preloaded, CommonJS and qualified native owners, sibling datatype/subset defaults,
archive consumers and separate translation
exercise deferred prototype installation. Wrong-result and reachable-false
controls fail with additional axioms off and on. Mutable datatype payloads,
per-instance descriptor defaults and reference-valued compiled witnesses retain
checked rejection. Removing prototype defaults or restoring post-`super` resets
breaks runtime controls. `git-issue-466-js-prototype-boundaries.dfy` checks the
nullary allocation promise and the arguments-required rejection, and preserves
the resolver's codatatype freeze. `JavaScriptPrototypeDefaultTests` checks a
recursive `Stream` field directly at the backend boundary and qualifies cycle
guards and nested nullable defaults. The acyclic library-only ancestor rejection is unchanged.

### Rust native trait-storage contract

Under `--recursive-modules`, an extern class marked `{:rust_trait_storage}`
keeps its native type, allocation and private fields. Generated implementations
of its generated Dafny ancestor traits delegate field reads and writes to native
inherent hooks. The native provider supplies `__dafny_trait_get_<field>(&self)`
for each inherited mutable field and constructor-assigned constant, returning
its ordinary compiled value type, and `__dafny_trait_set_<field>(&self, value)`
for each inherited mutable field. Here `<field>` is the Rust-escaped Dafny
compiled field name, after the existing Rust name escaping of the complete hook
name. For ordinary identifiers such as `value`, these are exactly
`__dafny_trait_get_value` and `__dafny_trait_set_value`.
The double leading underscore is part of the native spelling.

The setter uses the same inherited formal-type borrowing convention as the
Dafny trait accessor. A field declared with a type parameter takes a borrowed
value even when instantiated with `bool`; a field declared directly as `bool`
takes a value. Constants with defining expressions keep their generated getter
and need no native hook. Ghost fields are erased. Native constructors must be
bodiless extern declarations and must establish the declared field contracts.
Native code remains responsible for those unchecked extern contracts; runtime
comparisons qualify the test providers, not arbitrary user implementations.

The annotation assigns the generated trait implementations to the compiler.
Native providers must not supply duplicate implementations of those traits.
Missing or incorrectly typed hooks fail Rust compilation, rather than resolving
recursively to a generated accessor. Native storage is never declared or
initialized by generated code. Generic and concrete classes, qualified owners, concrete refinements and diamond
ancestors use the same convention, including function-valued and reference-valued
fields. Each concrete refinement supplies its own native type in its recorded
foreign namespace; it does not reuse its ancestor's native storage identity.

With no argument, this contract uses the existing source-input extern convention:
provider types are defined in the generated crate, even when their modules lie
outside the recursive group. The compiler supplies runtime upcasting as before.

For a type reexported from another Rust crate, use
`{:rust_trait_storage "external"}`. Its defining crate supplies both the native
hooks and the runtime `UpcastObject<dafny_runtime::DynAny>` implementation, using
the same runtime crate as the generated program. That conversion must preserve
the object and allocation, as the runtime's `UpcastObjectFn!` macro does; this is
part of the provider's unchecked native contract. The generated crate supplies
only its local Dafny trait implementations and upcasts to those traits. It omits
the wholly foreign runtime upcast implementation that would violate
[Rust's orphan rule](https://doc.rust-lang.org/reference/items/implementations.html#trait-implementation-coherence).
This introduces no runtime crate, wrapper or changed object identity.
The default object-pointer configuration is qualified by the regression below;
other pointer/runtime configurations require their corresponding provider ABI.

External storage classes cannot declare generated inherent functions, methods or
constant getters; their native crate owns those members. Constructors remain
bodiless extern declarations. The contract may appear only once per declaration.
Duplicate annotations, invalid contract arguments and generated inherent bodies
receive explicit compiler diagnostics. An omitted provider runtime upcast
or hook remains a checked Rust compilation error. Argument-free annotations do
not silently transfer ownership: an external reexport under that form retains
Rust's coherence error. External native traits themselves remain outside the
contract. Unannotated/non-class storage and extern trait/field declarations remain
rejected. Public module/type extern paths and native object identity remain
unchanged. With recursive modules off, the argument is inert and ordinary output
is byte-identical.

`git-issue-466-rust-crate-linking.dfy` compares external-crate generic, concrete,
function-valued and reference-valued storage with an independent C# constructor
implementation, including cross-module diamond and ancestor inheritance. Ghost
member bodies are checked to remain erased. It builds a complete native-group `.doo`, recompiles it, separately
translates its producer and a translation-record client, and links the producer as
a Cargo library dependency. The Rust paths agree with independent C# source and
archive execution. The complete-group manifest and erased client emission are
checked, along with fresh/cold/warm/audit verdict/resource identity in both axiom
modes, missing-upcast and incorrect-write controls, ordinary-output exclusion,
and reachable-false failures.

This native archive has its trait and class in the same Dafny module, so it uses
no modular-termination design and claims no certificate for its unchecked native
constructor contracts. Cross-module inheritance activating modular termination
still refuses such an archive; the regression checks that diagnostic and absence
of an output archive. Qualification does not bypass or weaken certificate checks.

`git-issue-466-rust-foreign-storage.dfy` compares native execution with an
independent C# constructor implementation, exercises private native storage,
mutable and constant accessors and aliasing, and repeats source/ancestor-library
verification through fresh, cold, warm and audited caches. Wrong native writes,
missing hooks, absent contracts, unsupported owners and reachable-false controls
retain failures. The existing rejection of extern trait/field declarations and
non-class storage implementations remains in force.

### Receiver-local JavaScript array defaults

`git-issue-466-js-mutable-defaults.dfy` compares independent C# and JavaScript
native constructors. The native implementations check distinct arrays across
instances and fields, stable repeated reads, reentrant construction, writes both
before and after reads, inherited backing fields and constructor-assigned constants.
JavaScript additionally reads the generated prototype before constructing each
instance; that receiver must not poison subsequent defaults. Source runs cover
both wrapper modes, concrete refinements, scheduled resolution and additional
axioms, qualified/preloaded/CommonJS native owners, complete archives and separate
producer/client linkage. Fresh/cold/warm/audit verification preserves every VC
verdict and resource count, with explicit warm-hit and audit controls. Wrong-result
and reachable-false assertions still fail,
and descriptor-dependent, nested mutable, compiled-witness and codatatype shapes
remain excluded. No verifier emission, option default or ordinary compilation changes.
