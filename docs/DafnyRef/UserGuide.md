# 13. Dafny User's Guide {#sec-user-guide}

Most of this document describes the Dafny programming language.
This section describes the `dafny` tool, a combined verifier and compiler
that implements the Dafny language.

The development of the Dafny language and tool is a GitHub project at [https://github.com/dafny-lang/dafny](https://github.com/dafny-lang/dafny).
The project is open source, with collaborators from various organizations; additional contributors are welcome.
The software itself is licensed under the [MIT license](https://github.com/dafny-lang/dafny/blob/master/LICENSE.txt).

## 13.1. Introduction

The `dafny` tool implements the following primary capabilities, implemented as various [_commands_](#sec-dafny-commands) within the `dafny` tool:

- checking that the input files represent a valid Dafny program (i.e., syntax, grammar and name and type resolution);
- verifying that the program meets its specifications, by translating the program to verification conditions
and checking those with Boogie and an SMT solver, typically Z3;
- compiling the program to a target language, such as C#, Java, Javascript, Go (and others in development);
- running the executable produced by the compiler.

In addition there are a variety of other capabilities, such as formatting files, also implemented as commands;
more such commands are expected in the future.

## 13.2. Installing Dafny

### 13.2.1. Command-line tools

The instructions for installing `dafny` and the required dependencies and environment
are described on the Dafny wiki:
[https://github.com/dafny-lang/dafny/wiki/INSTALL](https://github.com/dafny-lang/dafny/wiki/INSTALL).
They are not repeated here to avoid replicating information that
easily becomes inconsistent and out of date.
The dafny tool can also be installed using `dotnet tool install --global dafny`
(presuming that `dotnet` is already installed on your system).

Most users will find it most convenient to install the pre-built Dafny binaries available on the project release site or using the `dotnet` CLI.
As is typical for Open Source projects, dafny can also be built directly from the source files maintained in the github project.

Current and past Dafny binary releases can be found at
[https://github.com/dafny-lang/dafny/releases](https://github.com/dafny-lang/dafny/releases) for each supported platform.
Each release is a .zip file with a name combining the release name and the
platform. Current platforms are Windows 11, Ubuntu 20 and later, and MacOS 10.14 and later.

The dafny tool is distributed as a standalone executable. 
A compatible version of the required Z3 solver is included in the release.
There are additional dependencies that are needed to compile dafny to particular target languages,
as described in the release instructions.
A development environment to _build_ dafny from source requires additional dependencies, 
described [here](https://github.com/dafny-lang/dafny/wiki/INSTALL#building-and-developing-from-source-code).


### 13.2.2. IDEs for Dafny {#sec-ides}

Dafny source files are text files and can of course be edited with any
text editor. However, some tools provide syntax-aware features:

- VSCode, a cross-platform editor for many programming languages has an extension for Dafny. 
  VSCode is available [here](http://code.visualstudio.com) and the Dafny extension can be installed from within VSCode.
  The [extension](#sec-dafny-language-server-vscode) provides syntax highlighting, in-line parser,
  type and verification errors, code navigation, counter-example display and gutter highlights.
- There is a [Dafny mode for
    Emacs](https://github.com/boogie-org/boogie-friends).
- An old Visual Studio plugin is no longer supported

Information about installing IDE extensions for Dafny is found
on the [Dafny INSTALL page in the wiki](https://github.com/dafny-lang/dafny/wiki/INSTALL).

More information about using VSCode IDE is [here](#sec-dafny-language-server-vscode).

## 13.3. Dafny Programs and Files

A Dafny program is a set of modules.
Modules can refer to other modules, such as through `import` declarations
or `refines` clauses.
A Dafny program consists of all the modules needed so that all module
references are resolved.
Dafny programs are contained in files that have a `.dfy` suffix.
Such files each hold
some number of top-level declarations. Thus a full program may be
distributed among multiple files.
To apply the `dafny` tool to a Dafny program, the `dafny` tool must be
given all the files making up a complete program (or, possibly, more than
one program at a time). This can be effected either by listing all of the files
by name on the command-line or by using `include` directives within a file
to stipulate what other files contain modules that the given files need.
Thus the complete set of modules are all the modules in all the files listed
on the command-line or referenced, recursively, by `include` directives
within those files. It does not matter if files are repeated either as
includes or on the command-line.[^fn-duplicate-files]

All files recursively included are always parsed and type-checked.
However, which files are verified, built, run, or processed by other
dafny commands depends on the individual command. 
These commands are described in [Section 13.6.1](#sec-dafny-commands).

[^fn-duplicate-files]: Files may be included more than once or both included and listed on the command line. Duplicate inclusions are detected and each file processed only once.
For the purpose of detecting duplicates, file names are considered equal if they have the same absolute path, compared as case-sensitive strings (regardless of whether the underlying file-system is case sensitive).  Using symbolic links may make the same file have a different absolute path; this will generally cause duplicate declaration errors.

### 13.3.1. Dafny Verification Artifacts: the Library Backend and .doo Files {#sec-doo-files}

As of Dafny 4.1, `dafny` now supports outputting a single file containing
a fully-verified program along with metadata about how it was verified.
Such files use the extension `.doo`, for Dafny Output Object,
and can be used as input anywhere a `.dfy` file can be.

`.doo` files are produced by an additional backend called the "Dafny Library" backend,
identified with the name `lib` on the command line. For example, to build multiple
Dafny files into a single build artifact for shared reuse, the command would look something like:

```bash
dafny build -t:lib A.dfy B.dfy C.dfy --output:MyLib.doo
```

The Dafny code contained in a `.doo` file is not re-verified when passed back to the `dafny` tool,
just as included files and those passed with the `--library` option are not.
Using `.doo` files provides a guarantee that the Dafny code was in fact verified,
however, and therefore offers protection against build system mistakes.
`.doo` files are therefore ideal for sharing Dafny libraries between projects.

`.doo` files also contain metadata about the version of Dafny used to verify them
and the values of relevant options that affect the sound separate verification and
compilation of Dafny code, such as `--unicode-char`.
This means attempting to use a library that was built with options
that are not compatible with the currently executing command options
will lead to errors.
This also includes attempting to use a `.doo` file built with a different version of Dafny,
although this restriction may be lifted in the future.

A `.doo` file is a compressed archive of multiple files, similar to the `.jar` file format for Java packages.
The exact file format is internal and may evolve over time to support additional features.

Note that the library backend only supports the [newer command-style CLI interface](#sec-dafny-commands).

### 13.3.2. Dafny Translation Artifacts: .dtr Files {#sec-dtr-files}

Some options, such as `--outer-module` or `--optimize-erasable-datatype-wrapper`,
affect what target language code the same Dafny code is translated to.
In order to translate Dafny libraries separately from their consuming codebases,
the translation process for consuming code needs to be aware
of what options were used when translating the library.

For example, if a library defines a `Foo()` function in an `A` module,
but `--outer-module org.coolstuff.foolibrary.dafnyinternal` is specified when translating the library to Java,
then a reference to `A.Foo()` in a consuming Dafny project
needs to be translated to `org.coolstuff.foolibrary.dafnyinternal.A.Foo()`,
independently of what value of `--outer-module` is used for the consuming project.

To meet this need,
`dafny translate` also outputs a `<program-name>-<target id>.dtr` Dafny Translation Record file.
Like `.doo` files, `.dtr` files record all the relevant options that were used,
in this case relevant to translation rather than verification.
These files can be provided to future calls to `dafny translate` using the `--translation-record` option,
in order to provide the details of how various libraries provided with the `--library` flag were translated.

A `.dtr` file also lists the members that were renamed.
If a class `K` implements a trait that has a member `K`, then the member is named `__K` (`K__` in Go and Python) in the class,
since some target languages do not allow a class to have a member with its own name, and also in the trait.
In Go there is another reason to rename members.
Go capitalizes the names of members, so if a type inherits a constant `c` from one trait and a function `C` from another,
the constant is named `Go__c` in both the trait and the type.
A program that uses such a library must be translated with the `.dtr` file of the library.

Currently `--outer-module` is the only option recorded in `.dtr` files,
but more relevant options will be added in the future.
A later version of Dafny will also require `.dtr` files that cover all modules
that are defined in `--library` options,
to support checking that all relevant options are compatible.

## 13.4. Dafny Standard Libraries {#sec-dafny-standard-libraries}

As of Dafny 4.4, the `dafny` tool includes standard libraries that any Dafny code base can depend on.
For now they are only available when the `--standard-libraries` option is provided,
but they will likely be available by default in the next major version of Dafny.

See https://github.com/dafny-lang/dafny/blob/master/Source/DafnyStandardLibraries/README.md for details.

## 13.5. Dafny Code Style

There are coding style conventions for Dafny code, recorded [here](https://dafny-lang.github.io/dafny/StyleGuide/Style-Guide).
Most significantly, code is written without tabs and with a 2 space indentation. Following code style conventions 
improves readability but does not alter program semantics.

## 13.6. Using Dafny From the Command Line {#command-line}

`dafny` is a conventional command-line tool, operating just like other
command-line tools in Windows and Unix-like systems.
In general, the format of a command-line is determined by the shell program that is executing the command-line 
(.e.g., bash, the windows shell, COMMAND, etc.), 
but is expected to be a series of space-separated "words", each representing a command, option, option argument, file, or folder. 

### 13.6.1. dafny commands {#sec-dafny-commands}

As of v3.9.0, `dafny` uses a command-style command-line (like `git` for example); prior to v3.9.0, the 
command line consisted only of options and files.
It is expected that additional commands will be added in the future.
Each command may have its own subcommands and its own options, in addition to generally applicable options. 
Thus the format of the command-line is
a command name, followed by options and files:
`dafny <command> <options> <files>`;
the command-name must be the first command-line argument.

The command-line `dafny --help` or `dafny -h` lists all the available commands.

The command-line `dafny <command> --help` (or `-h` or `-?`) gives help information for that particular \<command\>, including the list of options.
Some options for a particular command are intended only for internal tool development; those are shown using the `--help-internal` option instead of `--help`.

Also, the command-style command-line has modernized the syntax of options; they are now POSIX-compliant.
Like many other tools, options now typically begin with a double hyphen, 
with some options having a single-hyphen short form, such as `--help` and `-h`.
 
If no \<command\> is given, then the command-line is presumed to use old-style syntax, so any previously 
written command-line will still be valid.

`dafny` recognizes the commands described in the following subsections. The most commonly used
are [`dafny verify`](#sec-dafny-verify), [`dafny build`](#sec-dafny-build), and [`dafny run`](#sec-dafny-run).

The command-line also expects the following:
- Files are designated by absolute paths or paths relative to the current
working directory. A command-line argument not matching a known option is considered a filepath, and likely one
with an unsupported suffix, provoking an error message.
- Files containing dafny code must have a `.dfy` suffix.
- There must be at least one `.dfy` file (except when using `--stdin` or in the case of `dafny format`, see the [Dafny format section](#sec-dafny-format)) 
- The command-line may contain other kinds of files appropriate to
the language that the Dafny files are being compiled to. The kind of file is determined by its suffix.
- Escape characters are determined by the shell executing the command-line.
- Per POSIX convention, the option `--` means that all subsequent command-line arguments are not options to the dafny tool; they are either files or arguments to the `dafny run` command.
- If an option is repeated (e.g., with a different argument), then the later instance on the command-line supersedes the earlier instance, with just a few options accumulating arguments.
- If an option takes an argument, the option name is followed by a `:` or `=` or whitespace and then by the argument value; if the argument itself contains white space, the argument must be enclosed in quotes. It is recommended to use the `:` or `=` style to avoid misinterpretation or separation of a value from its option.
- Boolean options can take the values `true` and `false` (or any case-insensitive version of those words). For example, the value of `--no-verify` is by default `false` (that is, do verification). 
It can be explicitly set to true (no verification) using `--no-verify`, `--no-verify:true`, `--no-verify=true`, `--noverify true`; 
it can be explicitly set false (do verification) using `--no-verify:false` or `--no-verify=false` or `--no-verify false`.
- There is a potential ambiguity when the form `--option value` is used if the value is optional (such as for boolean values). In such a case an argument after an option (that does not have an argument given with `:` or `=`) is interpreted as the value if it is indeed a valid value for that option. However, better style advises always using a ':' or '=' to set option values.
No valid option values in dafny look like filenames or begin with `--`.

#### 13.6.1.1. Options that are not associated with a command

A few options are not part of a command. In these cases any single-hyphen spelling also permits a spelling beginning with '/'.
- `dafny --help` or `dafny -h` lists all the available commands
- `dafny -?` or `dafny -help` list all legacy options
- `dafny --version` (or `-version`) prints out the number of the version this build of dafny implements


#### 13.6.1.2. `dafny resolve` {#sec-dafny-resolve}

The `dafny resolve` command checks the command-line and then parses and typechecks the given files and any included files.

The set of files considered by `dafny` are those listed on the command-line,
including those named in a `--library` option, and all files that are
named, recursively, in `include` directives in files in the set being considered by the tool.

The set of files presented to an invocation of the `dafny` tool must 
contain all the declarations needed to resolve all names and types, 
else name or type resolution errors will be emitted.

`dafny` can parse and verify sets of files that do not form a 
complete program because they are missing the implementations of 
some constructs such as functions, lemmas, and loop bodies.[^incomplete]
However, `dafny` will need all implementations in order to compile a working executable.

[^incomplete]: Unlike some languages, Dafny does not allow separation of 
declaration and implementation of methods, functions and types in separate files, nor, for that matter,
separation of specification and declaration. Implementations can be 
omitted simply by leaving them out of the declaration (or a lemma, for example).
However, a combination of [`traits`](#sec-trait-types) and
[`classes`](#sec-class-types) can achieve a separation of interface
and specification from
implementation.

The options relevant to this command are
- those relevant to the command-line itself
   - `--allow-warnings` --- return a success [exit code](#sec-exit-codes), even when there are warnings 

- those that affect dafny` as a whole, such as
   - `--cores` --- set the number of cores dafny should use
   - `--show-snippets` --- emit a line or so of source code along with an error message
   - `--library` --- include this file in the program, but do not verify or compile it (multiple such library files can be listed using multiple instances of the `--library` option)
   - `--stdin` -- read from standard input
- those that affect the syntax of Dafny, such as
   - `--prelude`
   - `--unicode-char`
   - `--function-syntax` <version>
   - `--quantifier-syntax` <version>
   - `--track-print-effects`
   - `--warn-shadowing`
   - `--warn-missing-constructor-parentheses`


#### 13.6.1.3. `dafny verify` {#sec-dafny-verify}

The `dafny verify` command performs the [`dafny resolve`](#sec-dafny-resolve) checks and then attempts to verify each declaration in the program.

A guide to controlling and aiding the verification process is given in [a later section](#sec-verification).

To be considered _verified_ all the methods in all the files in a program must be verified, with consistent sets of options,
and with no unproven assumptions (see [`dafny audit`](#sec-dafny-audit) for a tool to help identify such assumptions).

Dafny works _modularly_, meaning that each method is considered by itself, using only the specifications of other methods.
So, when using the dafny tool, you can verify the program all at once or one file at a time or groups of files at a time.
On a large program, verifying all files at once can take quite a while, with little feedback as to progress, though it does
save a small amount of work by parsing all files just once. But, one way or another, to have a complete verification, all 
implementations of all methods and functions must eventually be verified.

- By default, only those files listed on the command-line are verified in a given invocation of the `dafny` tool.
- The option `--verify-included-files` (`-verifyAllModules` in legacy mode) forces the contents of all non-library files to be verified, whether they are listed on the command-line or recursively included by files on the command-line.
- The `--library` option marks files that are excluded from `--verify-included-files`. Such a file may also, but need not, be the target of an `include` directive in some file of the program; in any case, such files are included in the program but not in the set of files verified (or compiled). The intent of this option is to mark files that
should be considered as libraries that are independently verified prior to being released for shared use.
- Verifying files individually is equivalent to verifying them in groups, presuming no other changes.
It is also permitted to verify completely disjoint files or
programs together in a single run of `dafny`.

Various options control the verification process, in addition to all those described for [`dafny resolve`](#sec-dafny-resolve).

- `--release-cache-recordings` is a hidden, default-off memory option for
  `--verification-cache`. It releases a completed task context's references to recording transports after
  response and report extraction, the final checker handshake and cache publication.
  Execution identity, replay status and mismatch quarantine remain available.
  It changes no cache key, stored exchange, obligation or resource count, and
  has no effect without a verification cache.

- `--verification-cache DIR` opts into a persistent cache for individual prepared
  verification tasks. It requires `--type-system-refresh`; selecting the legacy
  type system is an option error (exit 2). It uses a fresh solver history and deterministic numeric
  declaration hashes for each task. The enabled session supersedes a legacy
  `/deterministicLiteralHashes:0` override; disabling the cache preserves that setting. Unchanged complete solver inputs, execution options, ordered type
  inputs, and solver/runtime dependency bytes can reuse a completed result.
  The resource limit is not part of the key. Each result keeps the resource use
  `u` the solver reported and the limit `L` it was produced under, and a run with
  limit `L'` reuses it only where a fresh run would give the same verdict and
  resource count: a valid
  result when there is no limit or `L' >= u`; errors when `L' >= u` (or, if the
  solver stopped at its limit while searching for them, only when `L' = L`); and
  resource exhaustion at `L` only when `L' = L`. Errors and resource exhaustion
  require a positive resource limit; under an elapsed-time limit only valid
  results are reused, and the time limit is part of the key. Replayed JSON
  timing fields carry `timingReplayed: true`; CSV adds `TimingReplayed`. Durations
  describe the current invocation, not a new solver measurement. Unsupported
  execution profiles run normally. The initial native profile supports macOS
  and Linux; custom loading environments and solver launcher scripts bypass.
  Results are stored and replayed only for an audited solver binary: one of the
  Z3 5.1.0 release binaries, identified by the SHA-256 digest of their bytes, or
  one declared by `--verification-cache-solver-digest SHA256`
  ([#574](https://github.com/erniecohen/dafny/issues/574)). The option is
  repeatable, and `verification-cache-solver-digest = ["..."]` in `dfyconfig.toml`
  declares digests too; declare only a build you have audited, such as a
  reproducible source build of the same Z3 release. A declaration adds to the
  built-in list and replaces no check: the binary is still hashed, its digest must
  be built in or declared, and the digest stays in every key, so results from
  different binaries never mix. When digests are declared and the binary matches
  none of them, the run verifies without the cache and prints a warning.
  Both a framework-dependent build, whose .NET host is identified by the
  installation's `host/fxr`, and a self-contained build, whose bundled
  `libhostfxr` and `libhostpolicy` identify its host, are supported. Each request of
  `--filter-position-batch` reads and writes the cache as a separate
  `--filter-position` run would.
  Paths under Dafny's own installation, the .NET runtime and the solver's
  directory enter the key as placeholders, so the same build in another directory
  or on another machine reuses the cache; the bytes of every image are still
  hashed into the key. Each image's digest is remembered in `DIR` under its
  absolute path, size, modification and status-change times, device and inode,
  and is recomputed when any of these differ or the entry is unreadable. This is
  weaker than hashing the bytes on every run: a rewrite that kept all of these
  would be missed. An ordinary process cannot set the status-change time, and the
  images are read-only system files and build outputs, so the cache relies on it.
  Only trusted local writers may share a cache. Verification results are small
  and are not evicted automatically; remove `DIR/v1` to evict everything. This
  option is off by default and can also be set in `dfyconfig.toml`.
- **The shared cache store.** `DIR` is one store for every persistent cache:
  verification results, and, in its large tier `DIR/v1/artifacts`, module
  resolutions and other intermediate results. `--cache-dir DIR` is another name
  for `--verification-cache DIR`. The root is taken from the command line, then
  from `verification-cache` in `dfyconfig.toml`, then from the environment
  variable `DAFNY_CACHE_DIR`; with none of them nothing is cached. A root from
  the environment is ignored without `--type-system-refresh`. Under it, each
  module whose source, options, Dafny release and prerequisites are unchanged
  is not resolved again, and an edit re-resolves only the modules it affects.
  Entries are named by a digest of their content and never by a path, so
  several checkouts of a project share them, and several processes may use one
  store at the same time.
  The large tier is bounded. Each run accounts to a *partition*, set by
  `--cache-partition NAME` (or `cache-partition` in `dfyconfig.toml`, or
  `DAFNY_CACHE_PARTITION`), by default one per project directory. A partition
  holds the entries it wrote or read and is charged their full size; when it
  exceeds `--cache-partition-budget MB` (default 10240) it drops its least
  recently used ones. An entry is deleted only when no partition holds it. A
  partition unused for `--cache-orphan-days N` days (default 30) is dropped,
  and when the whole store exceeds `--cache-size-cap MB` (default 102400) its
  least recently used entries are deleted, and Dafny reports which partitions
  lost entries. The partition does not affect what is reused.
  `dafny cache keep --tag T` keeps the current partition's entries under tag T
  until `dafny cache release --tag T`; the cap deletes tagged entries last.
  `dafny cache status` lists the store's holders and sizes, and `dafny cache gc`
  enforces the limits now. These commands take the same root and partition
  options.
- `--resolution-threads N` uses N workers for dependency-ready module resolution.
  It requires `--type-system-refresh`; an incompatible configuration is rejected
  before parsing with exit code 2. The effective CLI or project-file options apply.
  Scheduling is opt-in and N must be positive when specified. Sequential and
  parallel resolution use the same module-scoped names, dependency heights and
  builtin inventories; changing N does not select a different translation scheme.

- `--translation-cache` requires `--type-system-refresh`; a legacy-type-system
  request is rejected during option validation with exit code 2. It reuses module
  translations within one process, for
  example across batch verification requests. It uses the same names and
  translation scheme as the default translator and does not select a resolution
  worker count. It stores no files or verification results. The table is bounded
  to 256 entries and 512 MiB of retained text; graph memory is additional.
  Modular termination, counterexample extraction and unsupported graph metadata
  recompute through the default materialization path.

- `--translation-global-inputs` requires `--type-system-refresh` and is off by
  default. With `--translation-cache` or `--persistent-translation`, it allows
  eligible translations with active modular termination to be reused. Before
  lookup, it freezes the current dispatch, argument-only and dispatch-reachability
  classifications for the resolved members and caller views in the module's
  dependency closure. Both positive and negative answers enter the translation
  identity; the translator consumes those same frozen answers. An unlisted read
  uses the native analysis and prevents snapshot publication. External plugins,
  generated test runners and ambiguous declaration views remain ineligible.
  Current global admission and diagnostics still run, and
  `--persistent-translation-audit` compares stored translations and results with
  independently verified current output. Local resolution keys remain unchanged.

- `--persistent-translation` ([#261](https://github.com/erniecohen/dafny/issues/261))
  keeps two more tables in the `--verification-cache` directory, across processes,
  and requires both `--verification-cache` and `--type-system-refresh`. The
  translation table maps a module's translation key (the persistent form of the
  `--translation-cache` key: the resolution identities of the module and of its
  dependency closure, the prelude, the effective options, and the Dafny and Boogie
  builds) to the hash of its printed Boogie program and the structural fingerprint
  of its Boogie graph. Neither records where the source is: a resolution identity
  leaves out its file and position, and the fingerprint records files by content
  and positions relative to their declarations, so another checkout, or lines
  inserted above a module, reuse its translation and results.
  The module-result table maps a fingerprint, under one verification
  environment (the options, the audited solver and its environment, and the Dafny
  and Boogie builds), to the results of the module's tasks. A module's results are
  recorded only when its translation reported nothing and every task it schedules
  completed valid, or ran out of resources under a positive resource limit and no
  time limit, through the task-result cache. Resource-exhausted results retain their
  outcome and current-source diagnostic; the module identity and environment must
  still match, including the effective limits. Counterexample errors retain the normal task path unless
  `--persistent-counterexamples` is also enabled (see below). Timed failures
  and unsupported outcomes retain the normal task path. When a module's translation key is
  unchanged, the module is neither translated, prepared nor solved again; when a
  dependency changed but the module's regenerated Boogie graph is unchanged, it is
  neither prepared nor solved again (early cutoff). Replayed results are reported
  exactly as the result cache reports them. CSV, TRX and ordinary JSON/text verification logs
  also support module replay: names, verdicts, resource counts and seeds are preserved,
  while durations are marked as replayed (`TimingReplayed` in CSV and `timingReplayed`
  in JSON). Text prints `Timing replayed: true` for a batch whose timing is reused,
  and for a scope containing any such batch; TRX includes the same marker in each
  reused test result's `Output/StdOut`. JSON and text preserve every assertion's
  current filename, line, column and success description. These loggers may be
  combined or repeated. A module lacking complete, portable assertion metadata falls
  back for JSON or text; CSV and TRX need only the stored task facts. Dependency-aware
  JSON/text, verification coverage and contradictory/redundant-assumption warnings also
  support replay when the complete dependency inventory, covered membership and current
  source ranges are available. Missing or unsupported sidecars use fresh preparation.
  Stored Boogie text is a record, never
  an input. Options that need a fresh translation or preparation (counterexample
  extraction, printing Boogie, proof-refactoring analysis, and the like) and graphs
  the snapshot copier does not support run normally. The hidden option
  `--persistent-translation-audit` replays nothing: it translates, prepares and
  verifies every module afresh, and reports an error when a stored translation or
  module result differs from the fresh one. It also bypasses persistent task-response
  replay and publication, leaving the stored evidence unchanged.

  By default, the language server requires native assertion and split graphs for its reports.
  It therefore translates and prepares current native tasks even when a whole-module
  result is stored. Eligible solver responses can still be reused by the shared
  task cache; the CLI's whole-module fast path is unaffected. The CLI and language
  server share task results when their complete solver inputs and execution
  settings agree; front-end cancellation bindings and inactive legacy-cache
  sentinels do not prevent reuse. Repeated identical solver-path defaults also
  do not prevent reuse after edits or document close/reopen. Differing path
  settings and all other ordered prover options remain distinct. Persistent
  results follow the current manual-selection and save-verification settings;
  a cache entry does not schedule an unrequested symbol.

  With `--persistent-ide-reports` and `--persistent-translation`, the language server
  can instead reuse a whole module with complete IDE assertion reports. These reports
  retain current-source ranges, per-assertion outcomes, descriptions, hover details,
  batch membership and resource counts without executable split or assertion graphs.
  With `--persistent-counterexamples`, eligible resource-bounded failed and mixed-outcome
  modules also retain diagnostics, counterexample models and code actions. Models restore
  current-source state descriptions; code-action syntax is applied to the current parsed
  source. Native runs with persistent translation record the reports for later use; the
  option enables their IDE consumption. Incomplete or stale metadata and unsupported
  shapes use native preparation and the task cache. Explicit reseeding also prepares
  native tasks. Audit mode independently regenerates the reports and compares every
  stored field except elapsed time. The option does not change which symbols are scheduled.

  The cache directory is named by `--verification-cache`, then by the
  `verification-cache` value of the project file, then by the `DAFNY_CACHE_DIR`
  environment variable; with none of them, nothing is cached. One directory can be
  shared by every project and checkout on a machine: keys depend only on content,
  options, the Dafny and Boogie builds and the solver, and concurrent runs publish
  each item by an atomic rename. Its small tier (verdicts, resource counts and
  module results) is kept indefinitely. The translation records and the Boogie
  texts they name are entries of the large tier's translation table, which can be
  regenerated and is bounded by partition, budget and cap like the resolution
  table (see "The shared cache store" above). A partition is never part of a key: a
  run finds what any partition stored, and an evicted entry is only a miss. A
  module whose translation was evicted is translated again and, when its Boogie
  graph is unchanged, replays its stored results (early cutoff).

- `--persistent-counterexamples` requires `--persistent-translation` and additionally
  allows whole-module reuse of resource-bounded failed results with complete terminal
  diagnostics. It preserves the error count, main and related messages and current-source
  ranges. Missing or unbindable metadata falls back for the whole module. Failed tasks
  require a positive resource limit and no time limit. With `--extract-counterexample`,
  failed modules may also replay complete native model payloads, preserving values,
  function interpretations, aliases and captured-state order. State descriptions use
  current source ranges. Unsupported native model shapes or unbindable state locations retain the
  ordinary task path. `--persistent-translation-audit` also checks
  every stored failure-report field. This option is off by default.

- `--boogie /cacheBackground` is an opt-in Boogie option
  ([#241](https://github.com/erniecohen/dafny/issues/241)). When a split has the
  same pruned declarations, in the same order, and the same random seed, type
  encoding types and SMT options as the context its prover holds, the prover
  restarts that context instead of setting it up again: it resends the commands
  that set it up, without translating, erasing and printing the declarations
  again. Each solver gets the same commands, in the same order, as without the
  option, so verdicts and resource counts do not change. The separate opt-in
  `--boogie /scheduleByImplementation` lets an implementation's splits run one
  after the other on one prover, so that more contexts are restarted; it changes
  which solver process verifies which split, and after which others, so resource
  counts can differ from a run without it. Pass both with
  `--boogie "/cacheBackground /scheduleByImplementation"`. A program that uses
  `--standard-libraries` cannot pass them yet, because the library refuses
  `--boogie` options other than its own.

- `--boogie "/typeEncoding:m /monomorphicSharedLiterals:1"` opts into preserving
  Boogie's shared Boolean constants during monomorphization
  ([#281](https://github.com/erniecohen/dafny/issues/281)). This lets joins recognize
  equal definite-assignment tracker values and avoids redundant proof contexts.
  The policy defaults to 0; it adds no axiom or assumption, but proof costs can
  move in either direction. The arguments encoding (Dafny's default) and the
  predicates encoding ignore this policy. Use `/monomorphicSharedLiterals:0` to
  select the existing cloning behavior explicitly. As with other checked
  `--boogie` arguments, a precompiled library must have matching build options;
  use library sources when comparing different type encodings.

- What is verified
   - `--verify-included-files` (when enabled, all included files are verified, except library files, otherwise just those files on the command-line)
   - `--relax-definite-assignment`
   - `--track-print-effects`
   - `--disable-nonlinear-arithmetic`
   - `--filter-symbol`
   - `--filter-position`
   - `--filter-position-batch`

The opt-in `--filter-position-batch` option accepts one position filter per occurrence:

```sh
dafny verify dfyconfig.toml --filter-position-batch first.dfy --filter-position-batch second.dfy:5-7
```

Dafny parses and resolves the whole program once, then verifies these requests in
order. Each filter uses the syntax of `--filter-position` and is also restricted
by `--filter-symbol`, if supplied. `--filter-position-batch` cannot be combined
with `--filter-position`. Duplicate or overlapping filters run their selected
proofs again; they do not reuse a previous verification result, unless
`--verification-cache` is given, under which each request reads and writes the
persistent cache as a separate `--filter-position` run would. Each request has
a separate summary, and `--log-format` collects all requests into one log, including repeated rows for repeated proofs. The exit code is
unsuccessful if any request fails, even if later requests succeed. Parsing or
resolution errors prevent every request from running.

All requests use the sources, project configuration, libraries, plugins and
proof options loaded for this invocation. The prelude is captured before the first
request; later edits or deletion do not change the batch. Proof dependencies and
warnings are isolated per request, and combined coverage includes every request.
Cancellation or a solver exception aborts the batch before a later request starts.
Files edited after they have been read
are not reloaded between requests. To use changed inputs or options, start a new
invocation; every invocation parses and resolves again. Apart from
`--verification-cache`, no cache is persisted.
As with a single position filter, a successful batch verifies only its selected
proofs and does not establish that the whole project is verified.

- Control of the proof engine
   - `--manual-lemma-induction`
   - `--verification-time-limit`
   - `--boogie`
   - `--solver-path`
   - `--arithmetic-solver`

- Scheduling
   - `--verification-module-window`
   - `--verification-module-window-memory`
   - `--release-verified-modules`
   - `--translation-workers`

The hidden, default-off `--batch-gc` option runs `dafny verify` with background
garbage collection disabled from process startup. This can improve throughput on
allocation-heavy projects, at the cost of responsiveness during collections. The
command-line executable starts a child with the same arguments and runtime,
forwards its standard streams and exit code, and waits for it to finish. The
parent stops its child on cancellation or process exit. The option requires the
command-line executable; in-process verification APIs reject it. It changes no
generated obligations or solver settings. `--pipeline-profile` records the active
mode as `gcLatencyMode` in its manifest. It can also be set as `batch-gc = true` in
a project's `[options]` table.

The hidden, default-off `--server-gc-memory M` option, together with `--batch-gc`,
uses server garbage collection with at most two collector heaps and a managed-heap
limit of M MiB. Zero leaves the collector unchanged; a positive limit must be at
least 256 MiB. The limit includes GC bookkeeping and excludes other process memory
and native solver memory. It can also be set as `server-gc-memory = M` in a
project's `[options]` table. The command checks the effective startup configuration
before verification and rejects a restarted child that could not apply it.

With a module window greater than one, `--server-gc-memory` also requires an
explicit `--verification-module-window-memory` budget. Otherwise the automatic
admission threshold would become half the GC limit and could reduce preparation
throughput. The admission budget controls when more modules are started; the GC
limit controls managed-heap commitment. Choose the two budgets separately.
The option changes no generated obligations, solver settings or scheduling
policy. Ordinary verification and the language server retain their GC policy.

By default `dafny verify` verifies one module at a time: it starts every symbol of a
module, waits until all of them have finished, and only then translates and starts
the next module, so cores can sit idle while the last proofs of a module finish.
The opt-in `--verification-module-window K`, for K greater than 1, keeps up to K
modules in verification at once: a later module is translated and its proofs are
started while earlier modules are still being verified, and another module is
admitted whenever one finishes. The number of proofs that run at once is still set
by `--cores`. Modules are translated and their proofs are started in the same order
as with K = 1, and results, diagnostics (including those raised while translating a
module), the "Verified n/m symbols" status lines, logs and the exit code are reported
in the same order, as K = 1 reports them: a module's results wait until every earlier
module's results have been reported. The per-batch lines of `--progress Batch` are
printed as batches finish, so with K > 1 they can interleave across modules. At most
2K modules are admitted but not yet reported, at most K of them still in verification.

Memory is the cost: a module's translation and results are kept until it has been
reported. `--verification-module-window-memory N` admits another module only while
the managed heap, including garbage not yet collected, is below N MiB (by default,
half of the memory available to the process), or when no other module is waiting
to be reported. If verification stops early, because of a solver failure, an
internal error or cancellation, the proofs of modules admitted ahead of their turn
are cancelled and their results and diagnostics are not reported, as with K = 1,
which never starts them.

A proof's verdict and resource count do not depend on K: each proof sends the solver
the same commands. A proof limited by `--verification-time-limit`, though, can
finish just before or just after its limit depending on how busy the machine is, as
it can with a different `--cores`.

A one-shot `dafny verify` keeps, after each module is reported, neither that module's
translation nor the solver state set up for it. The opt-in `--release-verified-modules`
also drops the bodies of the module's methods, lemmas, constructors and iterators once
the module is reported, so that a large program's memory does not grow with every
module verified. The translation of a later module reads only the signatures and
specifications of earlier modules' members, so the output is the same as without the
option; any later read of a dropped body stops the run with an internal error rather
than see a body that is gone. A body that holds an `{:only}` assertion is kept. The
option cannot be combined with `--filter-position-batch`, which verifies the program
again for each request, or with `--verification-coverage-report`, which reads the
program after every module is reported. With `--cores` and
`--verification-module-window`, one such process can verify a program that would
otherwise be split across several processes to bound their memory.

The opt-in `--translation-workers N` ([#241](https://github.com/erniecohen/dafny/issues/241)),
for N greater than 1, translates to Boogie and prepares for verification up to N of
the modules that the window admits at once, instead of one at a time. It requires
`--type-system-refresh`: with the legacy type system, N greater than 1 is an error
(exit code 2). It has an effect only with `--verification-module-window` greater than 1.
Each module's translation uses names private to that module, and translations
commit in the window's order. So generated names, the Boogie text that `--bprint`
writes, diagnostics, status lines, logs, resource counts and the exit code are the
same as with N = 1. A translation starts only when no other is running, or while
the managed heap plus the mean allocation of a translation, for each translation in
progress, is below `--verification-module-window-memory` (by default, half of the
memory available to the process). Each translation in progress holds its own Boogie
program, so memory grows with N. The option falls back to one worker, with the same
output, when a plugin is loaded, the log level is verbose, or a Boogie option
prints, traces, emits debug information, verifies snapshots or selects a type
encoding other than the default. It composes with `--resolution-threads` and
`--translation-cache`.

The opt-in `--optimize-translation-copy` generates field-copy routines for the
Boogie module graphs that `dafny verify` materializes before preparation. It
reduces reflection work even with one translation worker, and works with both
type systems, `--translation-cache`, and persistent translation recording.
It preserves field traversal order, graph aliases, fresh node identities and
expression hashes, so Boogie text, diagnostics, solver input, verdicts and
resource counts are unchanged. The routines retain type metadata only. Runtimes
without dynamic code support use the existing reflection copier. The default
is false.

The opt-in `--in-place-translation` ([#709](https://github.com/erniecohen/dafny/issues/709))
removes that copy where nothing else holds the translation: when `dafny verify`,
`dafny translate`, `dafny build`, `dafny run` or `dafny test` translates a module
without `--translation-cache` or `--persistent-translation`. Instead of copying
the module's Boogie program, Dafny gives the program itself the state the copy
would have: the same traversal, with the same lookups, fresh node identities,
expression hashes and rebuilt collections, in the same order. Where the copier
would fail, the program is restored and used as it is, as without the option. So
the Boogie text that `--bprint` writes, diagnostics, solver input, verdicts and
resource counts are unchanged, and the program and its copy are never in memory
together. A module's Boogie program holds the declarations of every module it
imports, so this matters most for a small module that imports a large one. The
default is false.

The opt-in `--prune-unreachable-declarations` ([#709](https://github.com/erniecohen/dafny/issues/709))
translates, from the modules a module imports, only the declarations that the
module can reach, instead of every declaration in scope. Reaching starts from
the module's own declarations and follows every resolved reference of a reached
declaration (signature, specification, body, attributes, types, parent traits
and datatype constructors), and also reaches each override of a reached member,
because the axiom that relates an override to the member it overrides is
triggered on the overridden member. Fields, datatype destructors and
discriminators come with their declaration; functions, methods and constants
only through a reference. A dropped declaration only drops assumptions, so the
option can lose a proof but cannot make a false claim verify. The module's own
declarations are always translated. Boogie text, solver input and resource
counts change, and the module's Boogie program no longer grows with the parts
of its imports it does not use. The option has no effect when the checks of
modular termination or member invariants apply. The default is false.


The experimental hidden `--ready-module-verification` removes the dependency on earlier
modules at translation commit and proof-task submission. Each ready module can prepare
and submit its proofs while an earlier module is still translating or preparing. It is
off by default and requires `--translation-workers` and `--verification-module-window`
greater than one, together with `--boogie /restartProver`. The fresh solver requirement
keeps each proof's solver history independent of submission order. Solver concurrency
remains bounded by `--cores`, and module admission keeps the same memory budget.
Captures remain mutually exclusive and precede their own module's preparation; Boogie
files keep the same names and contents. Results and diagnostics retain module order.
Completed verification results, including JSON logs, retain preparation order
within each symbol, independently of solver completion order.


#### 13.6.1.4. `dafny translate <language>` {#sec-dafny-translate}

The `dafny translate` command translates Dafny source code to source code for another target programming language.
The command always performs the actions of `dafny resolve` and, unless the `--no-verify` option is specified, does the actions of `dafny verify`.
The language is designated by a subcommand argument, rather than an option, and is required.
The current set of supported target languages is 
- cs (C#)
- java (Java)
- js (JavaScript)
- py (Python)
- go (Go)
- cpp (C++ -- but only limited support)

In addition to generating the target source code, `dafny` may generate build artifacts to assist in compiling the generated code.
The specific files generated depend on the target programming language.
More detail is given in [the section on compilation](#sec-compilation).

The `dafny` tool intends that the compiled program in the target language be a semantically faithful rendering of the 
(verified) Dafny program. However, resource and language limitations make this not always possible. 
For example, though Dafny can express and reason about arrays of unbounded size, 
not all target programming languages can represent arrays larger than the maximum signed 32-bit integer.

Various options control the translation process, in addition to all those described for [`dafny resolve`](#sec-dafny-resolve) and [`dafny verify`](#sec-dafny-verify).

- General options:
   - `--no-verify` --- turns off all attempts to verify the program
   - `--verbose` --- print information about generated files

- The translation results
   - `--output` (or `-o`) --- location of the generated file(s) (this specifies a file path and name; a folder location for artifacts is derived from this name)
   - `--include-runtime` --- include the Dafny runtime for the target language in the generated artifacts
   - `--optimize-erasable-datatype-wrapper`
   - `--enforce-determinism`
   - `--test-assumptions` --- (experimental) inserts runtime checks for unverified assumptions when they are compilable

#### 13.6.1.5. `dafny build` {#sec-dafny-build}

The `dafny build` command runs `dafny translate` and then compiles the result into an executable artifact for the target platform,
such as a `.exe` or `.dll` or executable `.jar`, or just the source code for an interpreted language.
If the Dafny program does not have a Main entry point, then the build command creates a library, such as a `.dll` or `.jar`.
As with `dafny translate`, all the previous phases are also executed, including verification (unless `--no-verify` is a command-line option).
By default, the generated file is in the same directory and has the same name with a different extension as the first
.dfy file on the command line. This location and name can be set by the `--output` option.

The location of the `Main` entry point is described [here](#sec-user-guide-main}.

There are no additional options for `dafny build` beyond those for `dafny translate` and the previous compiler phases.

Note that `dafny build` may do optimizations that `dafny run` does not.

Details for specific target platforms are described [in Section 25.7](#sec-compilation).

#### 13.6.1.6. `dafny run` {#sec-dafny-run}

The `dafny run` command compiles the Dafny program and then runs the resulting executable.
Note that `dafny run` is engineered to quickly compile and launch the program; 
`dafny build` may take more time to do optimizations of the build artifacts.

The form of the `dafny run` command-line is slightly different than for other commands.
- It permits just one `.dfy` file, which must be the file containing the `Main` entry point;
the location of the `Main` entry point is described [here](#sec-user-guide-main}.
- Other files are included in the program either by `include` directives within that one file or by 
the `--input` option on the command-line. 
- Anything that is not an option and is not that one dfy file
is an argument to the program being run (and not to dafny itself).
- If the `--` option is used, then anything after that option is a command-line argument to the program being run.

The `--output` (or `-o`) option sets the output filename and location, as for `dafny build`.
To use `[options] output` from a project file when running, enable `--project-output`
or set `project-output = true` in the project file. This option defaults to false;
without it, `run` retains its usual filename derived from the source file.
Command-line `--output` takes precedence over the project setting.
`output = "bin/result"` names files using `result` inside `bin`; `output = "bin"`
names files using `bin` in the project directory. It does not select an output directory.
`--project-output` also rejects compiler output paths without a filename stem,
such as empty values, `.`, `..`, `bin/` and `.cs`, in `build`, `run` and `test`.

During development, users must use `dafny run --allow-warnings` if they want to run their Dafny code when it contains warnings.

Here are some examples:
  - `dafny run A.dfy` -- builds and runs the Main program in `A.dfy` with no command-line arguments
  - `dafny run A.dfy --no-verify` -- builds the Main program in `A.dfy` using the `--no-verify` option, and then runs the program with no command-line arguments
  - `dafny run A.dfy -- --no-verify` -- builds the Main program in `A.dfy` (_not_ using the `--no-verify` option), and then runs the program with one command-line argument, namely `--no-verify`
  - `dafny run A.dfy 1 2 3 B.dfy` -- builds the Main program in `A.dfy` and
then runs it with the four command-line arguments `1 2 3 B.dfy`
  - `dafny run A.dfy 1 2 3 --input B.dfy` -- builds the Main program in `A.dfy` and `B.dfy`, and
then runs it with the three command-line arguments `1 2 3`
  - `dafny run A.dfy 1 2 -- 3 -quiet` -- builds the Main program in `A.dfy` and then runs it with the four command-line arguments `1 2 3 -quiet`

Each time `dafny run` is invoked, the input Dafny program is compiled before it is executed.
If a Dafny program should be run more than once, it can be faster to use `dafny build`,
which enables compiling a Dafny program once and then running it multiple times.

**Note:** `dafny run` will typically produce the same results as the executables produced by `dafny build`.  The only expected differences are these:
- performance --- `dafny run` may not optimize as much as `dafny build`
- target-language-specific configuration issues ---  e.g. encoding issues: `dafny run` sets language-specific flags to request UTF-8 output for the [`print`](#print-encoding) statement in all languages, whereas `dafny build` leaves language-specific runtime configuration to the user.

#### 13.6.1.7. `dafny server` {#sec-dafny-server}

The `dafny server` command starts the Dafny Language Server, which is an [LSP-compliant](https://microsoft.github.io/language-server-protocol/) implementation of Dafny.
The [Dafny VSCode extension]() uses this LSP implementation, which in turn uses the same core Dafny implementation as the command-line tool.

The Dafny Language Server is described in more detail [here](#sec-dafny-language-server-vscode).

#### 13.6.1.8. `dafny audit` {#sec-dafny-audit}

The `dafny audit` command reports issues in the Dafny code that might limit the soundness claims of verification.

_This command is under development._

The command executes the `dafny resolve` phase (accepting its options) and has the following additional options:

- `--report-file:<report-file>` --- specifies the path where the audit
   report file will be stored. Without this option, the report
    will be issued as standard warnings, written to standard-out.
- `--report-format:<format>` --- specifies the file format to use for
   the audit report. Supported options include: 
   - 'txt, 'text': plain text in the format of warnings
   - 'html': standalone HTML ('html')
   - 'md', 'markdown', 'md-table', 'markdown-table': a Markdown table
   - 'md-ietf', 'markdown-ietf': an IETF-language document in Markdown format
   - The default is to infer the format from the filename extension
- `--compare-report` --- compare the report that would have
   been generated with the existing file given by --report-file, and fail if
   they differ.

The command emits exit codes of
- 1 for command-line errors
- 2 for parsing, type-checking or serious errors in running the auditor (e.g. failure to write a report or when report comparison fails)
- 0 for normal operation, including operation that identifies audit findings

It also takes the `--verbose` option, which then gives information about the files being formatted.

The `dafny audit` command currently reports the following:

* Any declaration marked with the `{:axiom}` attribute.
This is typically used to mark that a lemma with no body (and is therefore assumed to always be true) is intended as an axiom.
The key purpose of the `audit` command is to ensure that all assumptions are intentional and acknowledged.
To improve assurance, however, try to provide a proof.

* Under `--inherited-trait-axioms`, any [trait axiom](#sec-trait-axioms), and any class, datatype or newtype that inherits one without overriding it.
The axiom is assumed of every such type, and nothing checks that it holds there.
Overriding it with a proof, or giving the trait member a body, will improve assurance.

* Any declaration marked with the `{:verify false}` attribute, which tells the verifier to skip verifying this declaration.
Removing the attribute and providing a proof will improve assurance.

* Any declaration marked with the `{:extern}` attribute that has at least one `requires` or `ensures` clause.
If code implemented externally, and called from Dafny, has an `ensures` clause, Dafny assumes that it satisfies that clause.
Since Dafny cannot prove properties about code written in other languages,
adding tests to provide evidence that any `ensures` clauses do hold can improve assurance.
The same considerations apply to `requires` clauses on Dafny code intended to be called from external code.

* Any definition with an `assume` statement, or an assign-such-that statement with `assume` (`x :| assume P(x)`), in its body
or in any expression of it, such as a specification clause, the constraint or witness of a type, the value of a constant, or a default value.
To improve assurance, attempt to convert it to an `assert` statement and prove that it holds.
Such a definition will not be compilable unless the statement is also marked with `{:axiom}`.
Alternatively, converting it to an `expect` statement will cause it to be checked at runtime.

* Any method marked with `decreases *`.
Such a method may not terminate.
Although this cannot cause an unsound proof, in the logic of Dafny,
it's generally important that any non-termination be intentional.

* Any `forall` statement without a body.
This is equivalent to an assumption of its conclusion.
To improve assurance, provide a body that proves the conclusion.

* Any loop without a body.
This is equivalent to an assumption of any loop invariants in the code after the loop.
To improve assurance, provide a body that establishes any stated invariants.

* Any declaration with no body and at least one `ensures` clause, except instance members of traits and declarations in abstract modules.
A bodyless instance member of a trait specifies a contract that implementations must satisfy; it does not introduce a missing-body assumption.
Static trait members remain subject to this check. Explicit `{:axiom}` and `{:extern}` attributes are still audited.
Any code that calls this declaration will assume that all `ensures` clauses are true after it returns.
To improve assurance, provide a body that proves that any `ensures` clauses hold.

#### 13.6.1.9. `dafny format` {#sec-dafny-format}

Dafny supports a formatter, which for now only changes the indentation of lines in a Dafny file, so that it conforms
to the idiomatic Dafny code formatting style.
For the formatter to work, the file should be parsed correctly by Dafny.

There are four ways to use the formatter:

* `dafny format <one or more .dfy files or folders>` formats the given Dafny files and the Dafny files in the folders, recursively, altering the files in place. For example, `dafny format .` formats all the Dafny files recursively in the current folder.
* `dafny format --print <files and/or folders>` formats each file but instead of altering the files, output the formatted content to stdout
* `dafny format --check <files and/or folders>` does not alter files. It will print a message concerning which files need formatting and return a non-zero exit code if any files would be changed by formatting.

You can also use `--stdin` instead of providing a file, to format a full Dafny file from the standard input.
Input files can be named along with `--stdin`, in which case both the files and the content of the stdin are formatted.

Each version of `dafny format` returns a non-zero return code if there are any command-line or parsing
errors or if --check is stipulated and at least one file is not the same as its formatted version.  
`dafny format` does not necessarily report name or type resolution errors and does not attempt verification.

#### 13.6.1.10. `dafny test` {#sec-dafny-test}
 
This command (verifies and compiles the program and) runs every method in the program that is annotated with the [`{:test}` attribute](#sec-test-attribute).
Verification can be disabled using the `--no-verify` option. `dafny test` also accepts all other options of the `dafny build` command. 
In particular, it accepts the `--target` option that specifies the programming language used in the build and execution phases.

`dafny test` also accepts these options:

- `-spill-translation` - (default disabled) when enabled the compilation artifacts are retained
- `--output` - gives the folder and filename root for compilation artifacts
- `--methods-to-test` - the value is a (.NET) regular expression that is matched against the fully
  qualified name of the method; only those methods that match are tested
- `--coverage-report` - the value is a directory in which Dafny will save an html coverage report highlighting parts of
  the program that execution of the tests covered.

The order in which the tests are run is not specified.

For example, this code (as the file `t.dfy`)
<!-- %no-check -->
```dafny
method {:test} m() {
  mm();
  print "Hi!\n";
}

method mm() {
  print "mm\n";
}

module M {
  method {:test} q() {
    print 42, "\n";
  }
}

class A {
  static method {:test} t() { print "T\n"; }
}
```
and this command-line
```bash
dafny test --no-verify t.dfy
```
produce this output text:
```text
M.q: 42
PASSED
A.t: T
PASSED
m: mm
Hi!
PASSED
```

and this command-line
```bash
dafny test --no-verify --methods-to-test='m' t.dfy
```
produces this output text:
```text
m: mm
Hi!
PASSED
```

#### 13.6.1.11. `dafny doc` [Experimental] {#sec-dafny-doc}

The `dafny doc` command generates HTML documentation pages describing the contents of each
module in a set of files, using the documentation comments in the source files.
This command is experimental; user feedback and contributor PRs on the layout of information and the navigation are welcome.

* The format of the documentation comments is described [here](#sec-documentation-comments).
* The `dafny doc` command accepts either files or folders as command-line arguments. A folder
represents all the `.dfy` files contained recursively in that folder. A file that is a `.toml`
[project file](#sec-project-files) represents all the files and options listed in the project file.
* The command first parses and resolves the given files; it only proceeds to produce documentation
if type resolution is successful (on all files). All the command-line options relevant to 
`dafny resolve` are available for `dafny doc`.
* The value of the `--output` option is a folder in which all the generated files will be placed.
The default location is `./docs`. The folder is created if it does not already exist.
Any existing content of the folder is overwritten.
* If `--verbose` is enabled, a list of the generated files is emitted to stdout.
* The output files contain information stating the source .dfy file in which the module is
declared. The `--file-name` option controls the form of the filename in that information:
   * --file-name:none -- no source file information is emitted
   * --file-name:name -- (default) just the file name is emitted (e.g., `Test.dfy`)
   * --file-name:absolute -- an absolute full path is emitted
   * --file-name:relative=<prefix> -- a file name relative to the given prefix is emitted
* If `--modify-time` is enabled, then the generated files contain information stating the
last modified time of the source of the module being documented.
* The `--program-name` option states text that will be included in the heading of the TOC and index pages

The output files are HTML files, all contained in the given folder, one per module plus an 
`index.html` file giving an overall table of contents and a `nameindex.html` file containing
an alphabetical by name list of all the declarations in all the modules.
The documentation for the root module is in `_.html`.

#### 13.6.1.12. `dafny generate-tests` {#sec-dafny-generate-tests}

This _experimental_ command allows generating tests from Dafny programs.
The tests provide complete coverage of the implementation and one can execute them using the [`dafny test`](#sec-dafny-test) command.
Dafny can target different notions of coverage while generating tests, with basic-block coverage being the recommended setting.
Basic blocks are extracted from the Boogie representation of the Dafny program, with one basic block corresponding
to a statement or a non-short-circuiting subexpression in the Dafny code. The underlying implementation uses the 
verifier to reason about the reachability of different basic blocks in the program and infers necessary test inputs 
from counterexamples.

For example, this code (as the file `program.dfy`)
<!-- %no-check -->
```dafny
module M {
  function {:testEntry} Min(a: int, b: int): int {
    if a < b then a else b
  }
}
```
and this command-line
```bash
dafny generate-tests Block program.dfy
```
produce two tests:
<!-- %no-check -->
```dafny
include "program.dfy"
module UnitTests {
  import M
  method {:test} Test0() {
    var r0 := M.Min(0, 0);
  }
  method {:test} Test1() {
    var r0 := M.Min(0, 1);
  }
}
```

The two tests together cover every basic block within the `Min` function in the input program. 
Note that the `Min` function is annotated with the `{:testEntry}` attribute. This attribute marks `Min` as 
the entry point for all generated tests, and there must always be at least one method or function so annotated.
Another requirement is that any top-level declaration that is not itself a module (such as class, method, function, 
etc.) must be a member of an explicitly named module, which is called `M` in the example above.

_This command is under development and not yet fully functional._

#### 13.6.1.13. `Inlining` {#sec-dafny-generate-tests-inlining}

By default, when asked to generate tests, Dafny will produce _unit tests_, which guarantee coverage of basic blocks
within the method they call but not within any of its callees. By contrast, system-level tests can
guarantee coverage of a large part of the program while at the same time using a single method as an entry point. 
In order to prompt Dafny to generate system-level tests, one must use the `{:testInline}` attribute. 

For example, this code (as the file `program.dfy`)
<!-- %no-check -->
```dafny
module M {
  function {:testInline} Min(a: int, b: int): int {
    if a < b then a else b
  }
  method {:testEntry} Max(a: int, b: int) returns (c: int)
    // the tests convert the postcondition below into runtime check:
    ensures c == if a > b then a else b
  {
    return -Min(-a, -b);
  }
}
```
and this command-line
```bash
dafny generate-tests Block program.dfy
```
produce two tests:
<!-- %no-check -->
```dafny
include "program.dfy"
module UnitTests {
  import M
  method {:test} Test0() {
    var r0 := M.Max(7719, 7720);
    expect r0 == if 7719 > 7720 then 7719 else 7720;
  }
  method {:test} Test1() {
    var r0 := M.Max(1, 0);
    expect r0 == if 1 > 0 then 1 else 0;
  }
}
```

Without the use of the `{:testInline}` attribute in the example above, Dafny will only generate a single test 
because there is only one basic-block within the `Max` method itself -- all the branching occurs within the `Min` function.
Note also that Dafny automatically converts all non-ghost postconditions on the method under tests into `expect` statements,
which the compiler translates to runtime checks in the target language of choice.

When the inlined method or function is recursive, it might be necessary to unroll the recursion several times to 
get adequate code coverage. The depth of recursion unrolling should be provided as an integer argument to the `{:testInline}`
attribute. For example, in the program below, the function `Mod3` is annotated with `{:testInline 2}` and 
will, therefore, be unrolled twice during test generation. The function naively implements division by repeatedly and
recursively subtracting `3` from its argument, and it returns the remainder of the division, which is one of 
the three base cases. Because the `TestEntry` method calls `Mod3` with an argument that is guaranteed to be at least `3`,
the base case will never occur on first iteration, and the function must be unrolled at least twice for Dafny to generate
tests covering any of the base cases:

<!-- %no-check -->
```dafny
module M {
  function {:testInline 2} Mod3 (n: nat): nat
    decreases n
  {
    if n == 0 then 0 else
    if n == 1 then 1 else
    if n == 2 then 2 else
    Mod3(n-3)
  }
  method {:testEntry} TestEntry(n: nat) returns (r: nat)
    requires n >= 3
  {
    r := Mod3(n);
  }
}
```

#### 13.6.1.14. `Command Line Options` {#sec-dafny-generate-tests-clo}

Test generation supports a number of command-line options that control its behavior.

The first argument to appear after the `generate-test` command specifies the coverage criteria Dafny will attempt to satisfy. 
Of these, we recommend basic-block coverage (specified with keyword `Block`), which is also the coverage criteria used
throughout the relevant parts of this reference manual. The alternatives are path coverage (`Path`) and block coverage 
after inlining (`InlinedBlock`). Path coverage provides the most diverse set of tests but it is also the most expensive 
in terms of time it takes to produce these tests. Block coverage after inlining is a call-graph sensitive version of 
block coverage - it takes into account every block in a given method for every path through the call-graph to that method.

The following is a list of command-line-options supported by Dafny during test generation:

- `--verification-time-limit` - the value is an integer that sets a timeout for generating a single test. 
  The default is 20 seconds.
- `--length-limit` - the value is an integer that is used to limit the lengths or all sequences and sizes of all 
  maps and sets that test generation will consider as valid test inputs. This can sometimes be necessary to 
  prevent test generation from creating unwieldy tests with excessively long strings or large maps. This option is
  disabled by default
- `--coverage-report` - the value is a directory in which Dafny will save an html coverage report highlighting parts of
  the program that the generated tests are expected to cover.
- `--print-bpl` - the value is the name of the file to which Dafny will save the Boogie code used for generating tests.
  This options is mostly useful for debugging test generation functionality itself.
- `--force-prune` - this flag enables axiom pruning, a feature which might significantly speed up test generation but 
  can also reduce coverage or cause Dafny to produce tests that do not satisfy the preconditions.

Dafny will also automatically enforce the following options during test generation: `--enforce-determinism`, 
`/typeEncoding:p` (an option passed on to Boogie).

#### 13.6.1.15. `dafny find-dead-code` {#sec-dafny-find-dead-code}

This _experimental_ command finds dead code in a program, that is, basic-blocks within a method that are not reachable 
by any inputs that satisfy the method's preconditions. The underlying implementation is identical to that of
[`dafny generate-tests`](#sec-dafny-test) command and can be controlled by the same command line options and method 
attributes.

For example, this code (as the file `program.dfy`)
<!-- %no-check -->
```dafny
module M {
  function {:testEntry} DescribeProduct(a: int): string {
    if a * a < 0 
    then "Product is negative"
    else "Product is nonnegative"
  }
}
```
and this command-line
```bash
dafny find-dead-code program.dfy
```
produce this output:
```text
program.dfy(5,9) is reachable.
program.dfy(3,4):initialstate is reachable.
program.dfy.dfy(5,9)#elseBranch is reachable.
program.dfy.dfy(4,9)#thenBranch is potentially unreachable.
Out of 4 basic blocks, 3 are reachable.
```

Dafny reports that the then branch of the condition is potentially unreachable because the verifier proves that no
input can reach it. In this case, this is to be expected, since the product of two numbers can never be negative. In
practice, `find-dead-code` command can produce both false positives (if the reachability query times out) and false
negatives (if the verifier cannot prove true unreachability), so the results of such a report should always be
reviewed.

_This command is under development and not yet fully functional._

#### 13.6.1.16. `dafny measure-complexity` {#sec-dafny-measure-complexity}

This _experimental_ command reports complexity metrics of a program.

_This command is under development and not yet functional._

#### 13.6.1.17. Plugins

This execution mode is not a command, per se, but rather a command-line option that enables executing plugins to the dafny tool.
Plugins may be either standalone tools or be additions to existing commands.

The form of the command-line is `dafny --plugin:<path-to-one-assembly[,argument]*>` or `dafny <command> --plugin:<path-to-one-assembly[,argument]*>`
where the argument to `--plugin` gives the path to the compiled assembly of the plugin and the arguments to be provided to the plugin.

More on writing and building plugins can be found [in this section](#sec-plugins).

#### 13.6.1.18. Legacy operation

Prior to implementing the command-based CLI, the `dafny` command-line simply took files and options and the arguments to options.
That legacy mode of operation is still supported, though discouraged. The command `dafny -?` produces the list of legacy options.
In particular, the common commands like `dafny verify` and `dafny build` are accomplished with combinations of 
options like `-compile`, `-compileTarget` and `-spillTargetCode`.
 
Users are encouraged to migrate to the command-based style of command-lines and the double-hyphen options.

#### Experimental B3 verification

`dafny verify --verification-backend b3` selects the experimental B3 backend
and uses the worker in a [B3-enabled release zip](../dev/b3/installation.md).
Use `--b3-worker <path>` to select a worker explicitly, for example in a source
build. `dafny build`, `run`, `test` and `translate` accept the
same selection: they verify with B3, and compile only a program that B3 verified.
A project file can select it with `verification-backend = "b3"` and
`b3-worker = "<path>"` under `[options]`.
Explicit CLI scalar settings take precedence over project settings.
The language server (`dafny server`, which the IDE runs) verifies the files of such a
project with B3 in the same way. The line verification status, verification details on
hover and counterexamples describe native verification, so they are not available for
a B3 project, and a warning on its project file says so.

B3 applies the time and resource limits to each verification obligation and
limits concurrent workers using `--cores`. The
[B3 option inventory](../dev/b3/options.md) describes supported options and
unsupported combinations. Commands and options that require native verification
produce an error when the effective backend is B3.

### 13.6.2. In-tool help

As is typical for command-line tools, `dafny` provides in-tool help through the `-h` and `--help` options:
- `dafny -h`, `dafny --help` list the commands available in the `dafny` tool
- `dafny -?` lists all the (legacy) options implemented in `dafny`
- `dafny <command> -h`, `dafny <command> --help`, `dafny <command> -?` list the options available for that command

### 13.6.3. dafny exit codes {#sec-exit-codes}

The basic resolve, verify, translate, build, run and commands of dafny terminate with these exit codes.

* 0 -- success
* 1 -- invalid command-line arguments
* 2 -- syntax, parse, or name or type resolution errors
* 3 -- compilation errors
* 4 -- verification errors

Errors in earlier phases of processing typically hide later errors.
For example, if a program has parsing errors, verification or compilation will
not be attempted.

Other dafny commands may have their own conventions for exit codes. 
However in all cases, an exit code of 0 indicates successful completion of the command's
task and small positive integer values indicate errors of some sort.

### 13.6.4. dafny output

Most output from `dafny` is directed to the standard output of the shell invoking the tool, though some goes to standard error.
- Command-line errors: these are produced by the dotnet CommandLineOptions package are directed to **standard-error**
- Other errors: parsing, typechecking, verification and compilation errors are directed to **standard-out**
- Non-error progress information also is output to **standard-out**
- Dafny `print` statements, when executed, send output to **standard-out**
- Dafny `expect` statements (when they fail) send a message to **standard-out**.
- Dafny I/O libraries send output explicitly to either **standard-out or standard-error**

### 13.6.5. Project files {#sec-project-files}

Commands on the Dafny CLI that can be passed a Dafny file can also be passed a Dafny project file. Such a project file may define which Dafny files the project contains and which Dafny options it uses. The project file must be a [TOML](https://toml.io/en/) file named `dfyconfig.toml` for it to work on both the CLI and in the Dafny IDE, although the CLI will accept any `.toml` file. 
Here's an example of a Dafny project file:

```toml
includes = ["src/**/*.dfy"]
excludes = ["**/ignore.dfy"]

base = ["../commonOptions.dfyconfig.toml"]

[options]
enforce-determinism = true
warn-shadowing = true
```

- At most one `.toml` file may be named on the command-line; when using the command-line no `.toml` file is used by default.
- In the `includes` and `excludes` lists, the file paths may have wildcards, including `**` to mean any number of directory levels; filepaths are relative to the location of the `.toml` file in which they are named.
- Dafny will process the union of (a) the files on the command-line and (b) the files designated in the `.toml` file, which are those specified by the `includes`, omitting those specified by the `excludes`.
The `excludes` does not remove any files that are listed explicitly on the command-line.
- Under the section `[options]`, any options from the Dafny CLI can be specified using the option's name without the `--` prefix. 
- When executing a `dafny` command using a project file, any options specified in the file that can be applied to the command, will be. Options that can't be applied are ignored; options that are invalid for any dafny command trigger warnings.
- Options specified on the command-line take precedence over any specified in the project file, no matter the order of items on the command-line.
- When using a Dafny IDE based on the `dafny server` command, the IDE will search for project files by traversing up the file tree looking for the closest `dfyconfig.toml` file to the dfy being parsed that it can find. Options from the project file will override options passed to `dafny server`.

- The field 'base' can be used to let one project file inherit options from another. If an option is specified in both, then the value specified in the inheriting project is used. Includes from the inheritor override excludes from the base.

It's not possible to use Dafny project files in combination with the legacy CLI UI.

## 13.7. Verification {#sec-verification}

In this section, we suggest a methodology to figure out [why a single assertion might not hold](#sec-verification-debugging), we propose techniques to deal with [assertions that slow a proof down](#sec-verification-debugging-slow), we explain how to [verify assertions in parallel or in a focused way](#sec-assertion-batches), and we also give some more examples of [useful options and attributes to control verification](#sec-command-line-options-and-attributes-for-verification).

### 13.7.1. Verification debugging when verification fails {#sec-verification-debugging}

Let's assume one assertion is failing ("assertion might not hold" or "postcondition might not hold"). What should you do next?

The following section is textual description of the animation below, which illustrates the principle of debugging an assertion by computing the weakest precondition:  
![weakestpreconditionDemo](https://user-images.githubusercontent.com/3601079/157976402-83fe4d37-8042-40fc-940f-bcfc235c7d2b.gif)

#### 13.7.1.1. Failing postconditions {#sec-failing-postconditions}
Let's look at an example of a failing postcondition.
<!-- %check-verify UserGuide.1.expect -->
```dafny
method FailingPostcondition(b: bool) returns (i: int)
  ensures 2 <= i
{
  var j := if !b then 3 else 1;
  if b {
    return j;
  }//^^^^^^^ a postcondition might not hold on this return path.
  i := 2;
}
```
One first thing you can do is replace the statement `return j;` by two statements `i := j; return;` to better understand what is wrong:
<!-- %check-verify UserGuide.2.expect -->
```dafny
method FailingPostcondition(b: bool) returns (i: int)
  ensures 2 <= i
{
  var j := if !b then 3 else 1;
  if b {
    i := j;
    return;
  }//^^^^^^^ a postcondition might not hold on this return path.
  i := 2;
}
```
Now, you can assert the postcondition just before the return:
<!-- %check-verify UserGuide.3.expect -->
```dafny
method FailingPostcondition(b: bool) returns (i: int)
  ensures 2 <= i
{
  var j := if !b then 3 else 1;
  if b {
    i := j;
    assert 2 <= i; // This assertion might not hold
    return;
  }
  i := 2;
}
```
That's it! Now the postcondition is not failing anymore, but the `assert` contains the error!
you can now move to the next section to find out how to debug this `assert`.

#### 13.7.1.2. Failing asserts {#sec-failing-asserts}
In the [previous section](#sec-failing-postconditions), we arrived at the point where we have a failing assertion:
<!-- %check-verify UserGuide.4.expect -->
```dafny
method FailingPostcondition(b: bool) returns (i: int)
  ensures 2 <= i
{
  var j := if !b then 3 else 1;
  if b {
    i := j;
    assert 2 <= i; // This assertion might not hold
    return;
  }
  i := 2;
}
```
To debug why this assert might not hold, we need to _move this assert up_, which is similar to [_computing the weakest precondition_](https://en.wikipedia.org/wiki/Predicate_transformer_semantics#Weakest_preconditions).
For example, if we have `x := Y; assert F;` and the `assert F;` might not hold, the weakest precondition for it to hold before `x := Y;` can be written as the assertion `assert F[x:= Y];`, where we replace every occurrence of `x` in `F` into `Y`.
Let's do it in our example:
<!-- %check-verify UserGuide.5.expect -->
```dafny
method FailingPostcondition(b: bool) returns (i: int)
  ensures 2 <= i
{
  var j := if !b then 3 else 1;
  if b {
    assert 2 <= j; // This assertion might not hold
    i := j;
    assert 2 <= i;
    return;
  }
  i := 2;
}
```
Yay! The assertion `assert 2 <= i;` is not proven wrong, which means that if we manage to prove `assert 2 <= j;`, it will work.
Now, this assert should hold only if we are in this branch, so to _move the assert up_, we need to guard it.
Just before the `if`, we can add the weakest precondition `assert b ==> (2 <= j)`:
<!-- %check-verify UserGuide.6.expect -->
```dafny
method FailingPostcondition(b: bool) returns (i: int)
  ensures 2 <= i
{
  var j := if !b then 3 else 1;
  assert b  ==>  2 <= j;  // This assertion might not hold
  if b {
    assert 2 <= j;
    i := j;
    assert 2 <= i;
    return;
  }
  i := 2;
}
```
Again, now the error is only on the topmost assert, which means that we are making progress.
Now, either the error is obvious, or we can one more time replace `j` by its value and create the assert `assert b ==> ((if !b then 3 else 1) >= 2);`
<!-- %check-verify UserGuide.7.expect -->
```dafny
method FailingPostcondition(b: bool) returns (i: int)
  ensures 2 <= i
{
  assert b  ==>  2 <= (if !b then 3 else 1);  // This assertion might not hold
  var j := if !b then 3 else 1;
  assert b  ==>  2 <= j;
  if b {
    assert 2 <= j;
    i := j;
    assert 2 <= i;
    return;
  }
  i := 2;
}
```
At this point, this is pure logic. We can simplify the assumption:
<!-- %no-check -->
```dafny
b ==>  2 <= (if !b then 3 else 1)
!b ||  (if !b then 2 <= 3 else 2 <= 1)
!b ||  (if !b then true else false)
!b || !b;
!b;
```
Now we can understand what went wrong: When b is true, all of these formulas above are false, this is why the `dafny` verifier was not able to prove them.
In the next section, we will explain how to "move asserts up" in certain useful patterns.

#### 13.7.1.3. Failing asserts cases {#sec-failing-asserts-special-cases}

This list is not exhaustive but can definitely be useful to provide the next step to figure out why Dafny could not prove an assertion.

 Failing assert           | Suggested rewriting
--------------------------|---------------------------------------
 <br>`x := Y;`<br>`assert P;` | `assert P[x := Y];`<br>`x := Y;`<br>`assert P;`
 <br>`if B {`<br>&nbsp;&nbsp;`  assert P;`<br>&nbsp;&nbsp;`  ...`<br>`}` | `assert B ==> P;`<br>`if B {`<br>&nbsp;&nbsp;`  assert P;`<br>&nbsp;&nbsp;`  ...`<br>`}`
 <br>`if B {`<br>&nbsp;&nbsp;`  ...`<br>`} else {`<br>&nbsp;&nbsp;`  assert P;`<br>&nbsp;&nbsp;`  ...`<br>`}` | `assert !B ==> P;`<br>`if B {`<br>&nbsp;&nbsp;`  ...`<br>`} else {`<br>&nbsp;&nbsp;`  assert P;`<br>&nbsp;&nbsp;`  ...`<br>`}`
 <br><br>`if X {`<br>&nbsp;&nbsp;`  ...`<br>`} else {`<br>&nbsp;&nbsp;`  ...`<br>`}`<br>`assert A;` | `if X {`<br>&nbsp;&nbsp;`  ...`<br>&nbsp;&nbsp;`  assert A;`<br>`} else {`<br>&nbsp;&nbsp;`  ...`<br>&nbsp;&nbsp;`  assert A;`<br>`}`<br>`assert A;`
 <br><br><br><br><br>`assert forall x :: Q(x);` | [`forall x`](#sec-forall-statement)<br>&nbsp;&nbsp;`  ensures Q(x)`<br>`{`<br>&nbsp;&nbsp;`  assert Q(x);`<br>`};`<br>` assert forall x :: Q(x);`
 <br><br><br><br><br>`assert forall x :: P(x) ==> Q(x);` | [`forall x | P(x)`](#sec-forall-statement)<br>&nbsp;&nbsp;`  ensures Q(x)`<br>`{`<br>&nbsp;&nbsp;`  assert Q(x);`<br>`};`<br>` assert forall x :: P(x) ==> Q(x);`
 <br>`assert exists x | P(x) :: Q(x);`<br>`assert exists x | P(x) :: Q'(x);` | `if x :| P(x) {`<br>&nbsp;&nbsp;`  assert Q(x);`<br>&nbsp;&nbsp;`  assert Q'(x);`<br>`} else {`<br>&nbsp;&nbsp;`  assert false;`<br>`}`
 <br>`assert exists x :: P(x);`<br> | `assert P(x0);`<br>`assert exists x :: P(x);`<br>for a given expression `x0`.
 <br>`ensures exists i :: P(i);`<br> | `returns (j: int)`<br>`ensures P(j) ensures exists i :: P(i)`<br>in a lemma, so that the `j` can be computed explicitly.
 <br><br>`assert A == B;`<br>`callLemma(x);`<br>`assert B == C;`<br> | [`calc == {`](#sec-calc-statement)<br>&nbsp;&nbsp;`  A;`<br>&nbsp;&nbsp;`  B;`<br>&nbsp;&nbsp;`  { callLemma(x); }`<br>&nbsp;&nbsp;`  C;`<br>`};`<br>`assert A == B;`<br>where the [`calc`](#sec-calc-statement) statement can be used to make intermediate computation steps explicit. Works with `<`, `>`, `<=`, `>=`, `==>`, `<==` and `<==>` for example.
 <br><br><br>`assert A ==> B;` | `if A {`<br>&nbsp;&nbsp;`  assert B;`<br>`};`<br>`assert A ==> B;`
 <br><br>`assert A && B;` | `assert A;`<br>`assert B;`<br>`assert A && B;`
 `ensures P ==> Q` on a lemma<br> | `requires P ensures Q` to avoid accidentally calling the lemma on inputs that do not satisfy `P`
 `seq(size, i => P)` | `seq(size, i requires 0 <= i < size => P);`
  <br><br>`assert forall x :: G(i) ==> R(i);` |  `assert G(i0);`<br>`assert R(i0);`<br>`assert forall i :: G(i) ==> R(i);` with a guess of the `i0` that makes the second assert to fail.
  <br><br>`assert forall i | 0 < i <= m :: P(i);` |  `assert forall i | 0 < i < m :: P(i);`<br>`assert forall i | i == m :: P(i);`<br>`assert forall i | 0 < i <= m :: P(i);`<br><br>
  <br><br>`assert forall i | i == m :: P(m);` |  `assert P(m);`<br>`assert forall i | i == m :: P(i);`
  `method m(i) returns (j: T)`<br>&nbsp;&nbsp;`  requires A(i)`<br>&nbsp;&nbsp;`  ensures B(i, j)`<br>`{`<br>&nbsp;&nbsp;`  ...`<br>`}`<br><br>`method n() {`<br>&nbsp;&nbsp;`  ...`<br><br><br>&nbsp;&nbsp;`  var x := m(a);`<br>&nbsp;&nbsp;`  assert P(x);` | `method m(i) returns (j: T)`<br>&nbsp;&nbsp;`  requires A(i)`<br>&nbsp;&nbsp;`  ensures B(i, j)`<br>`{`<br>&nbsp;&nbsp;`  ...`<br>`}`<br><br>`method n() {`<br>&nbsp;&nbsp;`  ...`<br>&nbsp;&nbsp;`  assert A(k);`<br>&nbsp;&nbsp;`  assert forall x :: B(k, x) ==> P(x);`<br>&nbsp;&nbsp;`  var x := m(k);`<br>&nbsp;&nbsp;`  assert P(x);`
  `method m_mod(i) returns (j: T)`<br>&nbsp;&nbsp;`  requires A(i)`<br>&nbsp;&nbsp;`  modifies this, i`<br>&nbsp;&nbsp;`  ensures B(i, j)`<br>`{`<br>&nbsp;&nbsp;`  ...`<br>`}`<br><br>`method n_mod() {`<br>&nbsp;&nbsp;`  ...`<br><br><br><br><br>&nbsp;&nbsp;`  var x := m_mod(a);`<br>&nbsp;&nbsp;`  assert P(x);` | `method m_mod(i) returns (j: T)`<br>&nbsp;&nbsp;`  requires A(i)`<br>&nbsp;&nbsp;`  modifies this, i`<br>&nbsp;&nbsp;`  ensures B(i, j)`<br>`{`<br>&nbsp;&nbsp;`  ...`<br>`}`<br><br>`method n_mod() {`<br>&nbsp;&nbsp;`  ...`<br>&nbsp;&nbsp;`  assert A(k);`<br>&nbsp;&nbsp;`  modify this, i; // Temporarily`<br>&nbsp;&nbsp;`  var x: T;     // Temporarily`<br>&nbsp;&nbsp;`  assume B(k, x);`<br>&nbsp;&nbsp;`//  var x := m_mod(k);`<br>&nbsp;&nbsp;`  assert P(x);`
  <br>`modify x, y;`<br>`assert P(x, y, z);` | `assert x != z && y != z;`<br>`modify x, y;`<br>`assert P(x, y, z);`

#### 13.7.1.4. Counterexamples {#sec-counterexamples}

When verification fails, we can rerun Dafny with `--extract-counterexample` flag to get a counterexample that can potentially explain the proof failure.
Note that Danfy cannot guarantee that the counterexample it reports provably violates the assertion it was generated for (see [^smt-encoding])
The counterexample takes the form of assumptions that can be inserted into the code to describe the potential conditions under which the given assertion is violated. 
This output should be inspected manually and treated as a hint.

### 13.7.2. Verification debugging when verification is slow {#sec-verification-debugging-slow}

In this section, we describe techniques to apply in the case when verification is slower than expected, does not terminate, or times out.

Additional detail is available in the [verification optimization guide](../VerificationOptimization/VerificationOptimization).

#### 13.7.2.1. `assume false;` {#sec-assume-false}

Assuming `false` is an empirical way to short-circuit the verifier and usually stop verification at a given point,[^explainer-assume-false] and since the final compilation steps do not accept this command, it is safe to use it during development.
Another similar command, `assert false;`, would also short-circuit the verifier, but it would still make the verifier try to prove `false`, which can also lead to timeouts.

[^explainer-assume-false]: `assume false` tells the `dafny` verifier "Assume everything is true from this point of the program". The reason is that, 'false' proves anything. For example, `false ==> A` is always true because it is equivalent to `!false || A`, which reduces to `true || A`, which reduces to `true`.

Thus, let us say a program of this shape takes forever to verify.

<!-- %no-check -->
```dafny
method NotTerminating(b: bool) {
   assert X;
   if b {
     assert Y;
   } else {
     assert Z;
     assert P;
   }
}
```

What we can first do is add an `assume false` at the beginning of the method:

<!-- %no-check -->
```dafny
method NotTerminating() {
   assume false; // Will never compile, but everything verifies instantly
   assert X;
   if b {
     assert Y;
   } else {
     assert Z;
     assert P;
   }
   assert W;
}
```

This verifies instantly. This gives us a strategy to bisect, or do binary search to find the assertion that slows everything down.
Now, we move the `assume false;` below the next assertion:

<!-- %no-check -->
```dafny
method NotTerminating() {
   assert X;
   assume false;
   if b {
     assert Y;
   } else {
     assert Z;
     assert P;
   }
   assert W;
}
```

If verification is slow again, we can use [techniques seen before](#sec-verification-debugging) to decompose the assertion and find which component is slow to prove.

If verification is fast, that's the sign that `X` is probably not the problem,. We now move the `assume false;` after the if/then block:

<!-- %no-check -->
```dafny
method NotTerminating() {
   assert X;
   if b {
     assert Y;
   } else {
     assert Z;
     assert P;
   }
   assume false;
   assert W;
}
```

Now, if verification is fast, we know that `assert W;` is the problem. If it is slow, we know that one of the two branches of the `if` is the problem.
The next step is to put an `assume false;` at the end of the `then` branch, and an `assume false` at the beginning of the else branch:

<!-- %no-check -->
```dafny
method NotTerminating() {
   assert X;
   if b {
     assert Y;
     assume false;
   } else {
     assume false;
     assert Z;
     assert P;
   }
   assert W;
}
```

Now, if verification is slow, it means that `assert Y;` is the problem.
If verification is fast, it means that the problem lies in the `else` branch.
One trick to ensure we measure the verification time of the `else` branch and not the then branch is to move the first `assume false;` to the top of the then branch, along with a comment indicating that we are short-circuiting it for now.
Then, we can move the second `assume false;` down and identify which of the two assertions makes the verifier slow.


<!-- %no-check -->
```dafny
method NotTerminating() {
   assert X;
   if b {
     assume false; // Short-circuit because this branch is verified anyway
     assert Y;
   } else {
     assert Z;
     assume false;
     assert P;
   }
   assert W;
}
```

If verification is fast, which of the two assertions `assert Z;` or `assert P;` causes the slowdown?[^answer-slowdown]

[^answer-slowdown]: `assert P;`.

We now hope you know enough of `assume false;` to locate assertions that make verification slow.
Next, we will describe some other strategies at the assertion level to figure out what happens and perhaps fix it.

#### 13.7.2.2. `assert ... by {}` {#sec-verification-debugging-assert-by}

If an assertion `assert X;` is slow, it is possible that calling a lemma or invoking other assertions can help to prove it: The postcondition of this lemma, or the added assertions, could help the `dafny` verifier figure out faster how to prove the result.

<!-- %no-check -->
```dafny
  assert SOMETHING_HELPING_TO_PROVE_LEMMA_PRECONDITION;
  LEMMA();
  assert X;
...
lemma () 
  requires LEMMA_PRECONDITION
  ensures X { ... }
```

However, this approach has the problem that it exposes the asserted expressions and lemma postconditions not only for the assertion we want to prove faster,
but also for every assertion that appears afterwards. This can result in slowdowns[^verifier-lost].
A good practice consists of wrapping the intermediate verification steps in an `assert ... by {}`, like this:


<!-- %no-check -->
```dafny
  assert X by {
    assert SOMETHING_HELPING_TO_PROVE_LEMMA_PRECONDITION;
    LEMMA();
  }
```

Now, only `X` is available for the `dafny` verifier to prove the rest of the method.

[^verifier-lost]: By default, the expression of an assertion or a precondition is added to the knowledge base of the `dafny` verifier for further assertions or postconditions. However, this is not always desirable, because if the verifier has too much knowledge, it might get lost trying to prove something in the wrong direction.

#### 13.7.2.3. Labeling and revealing assertions {#sec-labeling-revealing-assertions}

Another way to prevent assertions or preconditions from cluttering the verifier[^verifier-lost] is to label and reveal them.
Labeling an assertion has the effect of "hiding" its result, until there is a "reveal" calling that label.

The example of the [previous section](#sec-verification-debugging-assert-by) could be written like this.

<!-- %no-check -->
```dafny
  assert p: SOMETHING_HELPING_TO_PROVE_LEMMA_PRECONDITION;
  // p is not available here.
  assert X by {
    reveal p;
    LEMMA();
  }
```

Similarly, if a precondition is only needed to prove a specific result in a method, one can label and reveal the precondition, like this:

<!-- %check-verify -->
```dafny
method Slow(i: int, j: int)
  requires greater: i > j {
  
  assert i >= j by {
    reveal greater;
  }
}
```

Labelled assert statements are available both in expressions and statements.
Assertion labels are not accessible outside of the block which the assert statement is in.
If you need to access an assertion label outside of the enclosing expression or statement,
you need to lift the labelled statement at the right place manually, e.g. rewrite

<!-- %no-check -->
```dafny
ghost predicate P(i: int)

method TestMethod(x: bool)
  requires r: x <==> P(1)
{
  if x {
    assert a: P(1) by { reveal r; }
  }
  assert x ==> P(1) by { reveal a; } // Error, a is not accessible
}
```
to

<!-- %check-verify -->
```dafny
ghost predicate P(i: int)

method TestMethod(x: bool)
  requires r: x <==> P(1)
{
  assert a: x ==> P(1) by {
    if x {
      assert P(1) by { reveal r; } // Proved without revealing the precondition
    }
  }
  assert x ==> P(1) by { reveal a; } // Now a is accessible
}
```

To lift assertions, please refer to the techniques described in [Verification Debugging](#sec-verification-debugging).

#### 13.7.2.4. Non-opaque `function method` {#sec-non-opaque-function-method}

Functions are normally used for specifications, but their functional syntax is sometimes also desirable to write application code.
However, doing so naively results in the body of a `function method Fun()` be available for every caller, which can cause the verifier to time out or get extremely slow[^verifier-lost].
A solution for that is to add the attribute [`{:opaque}`](#sec-opaque) right between `function method` and `Fun()`, and use [`reveal Fun();`](#sec-reveal-statement) in the calling functions or methods when needed.

#### 13.7.2.5. Conversion to and from bitvectors {#sec-conversion-to-and-from-bitvectors}

Bitvectors and natural integers are very similar, but they are not treated the same by the `dafny` verifier. As such, conversion from `bv8` to an `int` and vice-versa is not straightforward, and can result in slowdowns.

There are two solutions to this for now. First, one can define a [subset type](#sec-subset-types) instead of using the built-in type `bv8`:

<!-- %check-resolve -->
```dafny
type byte = x | 0 <= x < 256
```

One of the problems of this approach is that additions, subtractions and multiplications do not enforce the result to be in the same bounds, so it would have to be checked, and possibly truncated with modulos. For example:

<!-- %check-resolve -->
```dafny
type byte = x | 0 <= x < 256
method m() {
  var a: byte := 250;
  var b: byte := 200;
  var c := b - a;               // inferred to be an 'int', its value will be 50.
  var d := a + b;               // inferred to be an 'int', its value will be 450.
  var e := (a + b) % 256;       // still inferred to be an 'int'...
  var f: byte := (a + b) % 256; // OK
}
```

A better solution consists of creating a [newtype](#sec-newtypes) that will have the ability to check bounds of arithmetic expressions, and can actually be compiled to bitvectors as well.

<!-- %check-verify UserGuide.8.expect -->
```dafny
newtype {:nativeType "short"} byte = x | 0 <= x < 256
method m() {
  var a: byte := 250;
  var b: byte := 200;
  var c := b - a; // OK, inferred to be a byte
  var d := a + b; // Error: cannot prove that the result of a + b is of type `byte`.
  var f := ((a as int + b as int) % 256) as byte; // OK
}
```

One might consider refactoring this code into separate functions if used over and over.

#### 13.7.2.6. Nested loops {#sec-nested-loops}

In the case of nested loops, the verifier might timeout sometimes because of inadequate or too much available information[^verifier-lost].
One way to mitigate this problem, when it happens, is to isolate the inner loop by refactoring it into a separate method, with suitable pre and postconditions that will usually assume and prove the invariant again.
For example,

<!-- %no-check -->
```dafny
while X
   invariant Y
 {
   while X'
     invariant Y'
   {
 
   }
 }
```

could be refactored as this:

<!-- %no-check -->
```dafny
`while X
   invariant Y
 {
   innerLoop();
 }
...
method innerLoop()
  require Y'
  ensures Y'
```

In the next section, when everything can be proven in a timely manner, we explain another strategy to decrease proof time by parallelizing it if needed, and making the verifier focus on certain parts.

### 13.7.3. Assertion batches, well-formedness, correctness {#sec-assertion-batches}

To understand how to control verification,
it is first useful to understand how `dafny` verifies functions and methods.

For every method (or function, constructor, etc.), `dafny` extracts _assertions_.
Assertions can roughly be sorted into two kinds: Well-formedness and correctness.

- _Well-formedness_ assertions: All the implicit requirements
  of native operation calls (such as indexing and asserting that divisiors are nonzero),
  [`requires` clauses](#sec-requires-clause) of function calls, explicit
  [assertion expressions](#sec-statement-in-an-expression) and
  [`decreases` clauses](#sec-decreases-clause) at function call sites
  generate well-formedness assertions.  
  An expression is said to be _well-formed_ in a context if
  all well-formedness assertions can be proven in that context.

- _Correctness_ assertions: All remaining assertions and clauses

For example, given the following statements:

<!-- %no-check -->
```dafny
if b {
  assert a*a != 0;
}
c := (assert b ==> a != 0; if b then 3/a else f(a));
assert c != 5/a;
```

Dafny performs the following checks:

<!-- %no-check -->
```dafny
var c: int;
if b {
  assert a*a != 0;   // Correctness
}
assert b ==> a != 0; // Well-formedness
if b {
  assert a != 0;     // Well-formedness
} else {
  assert f.requires(a); // Well-formedness
}
c := if b then 3/a else f(a);
assert a != 0;       // Well-formedness
assert c != 5/a;     // Correctness
```

Well-formedness is proved at the same time as correctness, except for
[well-formedness of requires and ensures clauses](#sec-well-formedness-specifications)
which is proved separately from the well-formedness and correctness of the rest of the method/function.
For the rest of this section, we don't differentiate between well-formedness assertions and correctness assertions.

We can also classify the assertions extracted by Dafny in a few categories:

**Integer assertions:**

* Every [division](#sec-numeric-types) yields an _assertion_ that the divisor is never zero.
* Every [bounded number operation](#sec-numeric-types) yields an _assertion_ that the result will be within the same bounds (no overflow, no underflows).
* Every [conversion](#sec-as-is-expression) yields an _assertion_ that conversion is compatible.
* Every [bitvector shift](#sec-bit-vector-types) yields an _assertion_ that the shift amount is never negative, and that the shift amount is within the width of the value.

**Object assertions:**

* Every [object property access](#sec-class-types) yields an _assertion_ that the object is not null.
* Every assignment `o.f := E;` yields an _assertion_ that `o` is among the set of objects of the `modifies` clause of the enclosing [loop](#sec-loop-framing) or [method](#sec-modifies-clause).
* Every read `o.f` yields an _assertion_ that `o` is among the set of objects of the [`reads`](#sec-reads-clause) clause of the enclosing function or predicate.
* Every [array access](#sec-array-type) `a[x]` yields the assertion that `0 <= x < a.Length`.
* Every [sequence access](#sec-sequences) `a[x]` yields an _assertion_, that `0 <= x < |a|`, because sequences are never null.
* Every [datatype update expression](#sec-datatype-update-suffix) and [datatype destruction](#sec-algebraic-datatype) yields an _assertion_ that the object has the given property.
* Every method overriding a [`trait`](#sec-trait-types) yields an _assertion_ that any postcondition it provides implies the postcondition of its parent trait, and an _assertion_ that any precondition it provides is implied by the precondition of its parent trait.

**Other assertions:**

* Every value whose type is assigned to a [subset type](#sec-subset-types) yields an _assertion_ that it satisfies the subset type constraint.
* Every non-empty [subset type](#sec-subset-types) yields an _assertion_ that its witness satisfies the constraint.
* Every [Assign-such-that operator](#sec-update-and-call-statement) `x :| P(x)` yields an _assertion_ that `exists x :: P(x)`. In case `x :| P(x); Body(x)` appears in an expression and `x` is non-ghost, it also yields `forall x, y | P(x) && P(y) :: Body(x) == Body(y)`.
* Every recursive function yields an _assertion_ that [it terminates](#sec-loop-termination).
* Every [match expression](#sec-match-expression) or [alternative if statement](#sec-if-statement) yields an _assertion_ that all cases are covered.
* Every call to a function or method with a [`requires`](#sec-requires-clause) clause yields _one assertion per requires clause_[^precision-requires-clause]
  (special cases such as sequence indexing come with a special `requires` clause that the index is within bounds).

**Specification assertions:**

* Any explicit [`assert`](#sec-assert-statement) statement is _an assertion_[^precision-requires-clause].
* A consecutive pair of lines in a [`calc`](#sec-calc-statement) statement forms _an assertion_ that the expressions are related according to the common operator.
* Every [`ensures`](#sec-ensures-clause) clause yields an _assertion_ at the end of the method and on every return, and on [`forall`](#sec-forall-statement) statements.
* Every [`invariant`](#sec-invariant-clause) clause yields an _assertion_ that it holds before the loop and an _assertion_ that it holds at the end of the loop.
* Every [`decreases`](#sec-decreases-clause) clause yields an _assertion_ at either a call site or at the end of a while loop.
* Every [`yield ensures`](#sec-iterator-specification) clause on an [iterator](#sec-iterator-types) yields _assertions_ that the clause holds at every yielding point.
* Every [`yield requires`](#sec-iterator-specification) clause on an [iterator](#sec-iterator-types) yields _assertions_ that the clause holds at every point when the iterator is called.


[^precision-requires-clause]: `dafny` actually breaks things down further. For example, a precondition `requires A && B` or an assert statement `assert A && B;` turns into two assertions, more or less like `requires A requires B` and `assert A; assert B;`.

It is useful to mentally visualize all these assertions as a list that roughly follows the order in the code,
except for `ensures` or `decreases` that generate assertions that seem earlier in the code but, for verification purposes, would be placed later.
In this list, each assertion depends on other assertions, statements and expressions that appear earlier in the control flow[^complexity-path-encoding].

[^complexity-path-encoding]: All the complexities of the execution paths (if-then-else, loops, goto, break....) are, down the road and for verification purposes, cleverly encoded with variables recording the paths and guarding assumptions made on each path. In practice, a second clever encoding of variables enables grouping many assertions together, and recovers which assertion is failing based on the value of variables that the SMT solver returns.

The fundamental unit of verification in `dafny` is an _assertion batch_, which consists of one or more assertions from this "list", along with all the remaining assertions turned into assumptions. To reduce overhead, by default `dafny` collects all the assertions in the body of a given method into a single assertion batch that it sends to the verifier, which tries to prove it correct.

* If the verifier says it is correct,[^smt-encoding] it means that all the assertions hold.
* If the verifier returns a counterexample, this counterexample is used to determine both the failing assertion and the failing path.
  In order to retrieve additional failing assertions, `dafny` will again query the verifier after turning previously failed assertions into assumptions.[^example-assertion-turned-into-assumption] [^caveat-about-assertion-and-assumption]
* If the verifier returns `unknown` or times out, or even preemptively for difficult assertions or to reduce the chance that the verifier will ‘be confused’ by the many assertions in a large batch, `dafny` may partition the assertions into smaller batches[^smaller-batches]. An extreme case is the use of the `/vcsSplitOnEveryAssert` command-line option or the [`{:isolate_assertions}` attribute](#sec-isolate_assertions), which causes `dafny` to make one batch for each assertion.

[^smt-encoding]: The formula sent to the underlying SMT solver is the negation of the formula that the verifier wants to prove - also called a VC or verification condition. Hence, if the SMT solver returns "unsat", it means that the SMT formula is always false, meaning the verifier's formula is always true. On the other side, if the SMT solver returns "sat", it means that the SMT formula can be made true with a special variable assignment, which means that the verifier's formula is false under that same variable assignment, meaning it's a counter-example for the verifier. In practice and because of quantifiers, the SMT solver will usually return "unknown" instead of "sat", but will still provide a variable assignment that it couldn't prove that it does not make the formula true. `dafny` reports it as a "counter-example" but it might not be a real counter-example, only provide hints about what `dafny` knows.

[^example-assertion-turned-into-assumption]: This [post](https://github.com/dafny-lang/dafny/discussions/1898) gives an overview of how assertions are turned into assumptions for verification purposes.

[^caveat-about-assertion-and-assumption]: Caveat about assertion and assumption: One big difference between an "assertion transformed in an assumption" and the original "assertion" is that the original "assertion" can unroll functions twice, whereas the "assumed assertion" can unroll them only once. Hence, `dafny` can still continue to analyze assertions after a failing assertion without automatically proving "false" (which would make all further assertions vacuous).

[^smaller-batches]: To create a smaller batch, `dafny` duplicates the assertion batch, and arbitrarily transforms the clones of an assertion into assumptions except in exactly one batch, so that each assertion is verified only in one batch. This results in "easier" formulas for the verifier because it has less to prove, but it takes more overhead because every verification instance have a common set of axioms and there is no knowledge sharing between instances because they run independently.

#### 13.7.3.1. Controlling assertion batches {#sec-assertion-batches-control}

When Dafny verifies a symbol, such as a method, a function or a constant with a subset type, that verification may contain multiple assertions. A symbol is generally verified the fastest when all assertions it in are verified together, in what we call a single 'assertion batch'. However, is it possible to split verification of a symbol into multiple batches, and doing so makes the individual batches simpler, which can lead to less brittle verification behavior. Dafny contains several attributes that allow you to customize how verification is split into batches.

Firstly, you can instruct Dafny to verify individual assertions in separate batches. You can place the `{:isolate}` attribute on a single assertion to place it in a separate batch, or you can place `{:isolate_assertions}` on a symbol, such as a function or method declaration, to place all assertions in it into separate batches. The CLI option `--isolate-assertions` will place all assertions into separate batches for all symbols. `{:isolate}` can be used on `assert`, `return` and `continue` statements. When placed on a `return` statement, it will verify the postconditions for all paths leading to that `return` in a separate batch. When placed on a `continue`, it will verify the loop invariants for all paths leading to that `continue` in a separate batch. 

Given an assertion that is placed into a separate batch, you can then further simplify the verification of this assertion by placing each control flow path that leads to this assertion into a separate batch. You can do this using the attribute `{:isolate "paths"}`.

### 13.7.4. Command-line options and other attributes to control verification {#sec-command-line-options-and-attributes-for-verification}

There are many great options that control various aspects of verifying dafny programs. Here we mention only a few:

- Control of output: [`/dprint`](#sec-controlling-output), [`/rprint`](#sec-controlling-output), `/stats`, [`/compileVerbose`](#sec-controlling-compilation)
- Whether to print warnings: `/proverWarnings`
- Control of time: `/timeLimit`
- Control of resources: `/rLimit` and [`{:rlimit}`](#sec-rlimit)
- Control of the prover used: `/prover`
- Control of how many times to _unroll_ functions: [`{:fuel}`](#sec-fuel)

You can search for them in [this file](https://dafny-lang.github.io/dafny/DafnyRef/DafnyRef) as some of them are still documented in raw text format.

### 13.7.5. Analyzing proof dependencies {#sec-proof-dependencies}

When Dafny successfully verifies a particular definition, it can ask the
solver for information about what parts of the program were actually
used in completing the proof. The program components that can
potentially form part of  a proof include:

* `assert` statements (and the implicit assumption that they hold in subsequent code),
* implicit assertions (such as array or sequence bounds checks),
* `assume` statements,
* `ensures` clauses,
* `requires` clauses,
* function definitions,
* method calls, and
* assignment statements.

Understanding what portions of the program the proof depended on can
help identify mistakes, and to better understand the structure of your
proof (which can help when optimizing it, among other things). In
particular, there are two key dependency structures that tend to
indicate mistakes, both focused on what parts of the program were _not_
included in the proof.

* Redundant assumptions. In some cases, a proof can be completed without
  the need of certain `assume` statements or `requires` clauses. This
  situation might represent a mistake, and when the mistake is corrected
  those program elements may become required. However, they may also
  simply be redundant, and the program will become simpler if they're
  removed. Dafny will report assumptions of this form when verifying
  with the flag `--warn-redundant-assumptions`. Note that `assert`
  statements may be warned about, as well, indicating that the fact
  proved by the assertion wasn't needed to prove anything else in the
  program.

* Contradictory assumptions. If the combination of all assumptions in
  scope at a particular program point is contradictory, anything can be
  proved at that point. This indicates the serious situation that,
  unless done on purpose in a proof by contradiction, your proof may be
  entirely vacuous. It therefore may not say what you intended, giving
  you a false sense of confidence. The
  `--warn-contradictory-assumptions` flag instructs Dafny to warn about
  any assertion that was proved through the use of contradictions
  between assumptions. If a particular `assert` statement is part of an
  intentional proof by contradiction, annotating it with the
  `{:contradiction}` attribute will silence this warning.

These options can be specified in `dfyconfig.toml`, and this is typically the most convenient way to use them with the IDE.

More detailed information is available using either the `--log-format
text` or `--verification-coverage-report` option to `dafny verify`. The former will
include a list of proof dependencies (including source location and
description) alongside every assertion batch in the generated log
whenever one of the two warning options above is also included. The
latter will produce a highlighted HTML version of your source code, in
the same format used by `dafny test --coverage-report`
and `dafny generate-tests --verification-coverage-report`,
indicating which parts of the program were used, not used, or partly
used in the verification of the entire program.

### 13.7.6. Debugging brittle verification {#sec-brittle-verification}

When evolving a Dafny codebase, it can sometimes occur that a proof
obligation succeeds at first only for the prover to time out or report a
potential error after minor, valid changes. We refer to such a proof
obligation as _brittle_. This is ultimately due to decidability
limitations in the form of automated reasoning that Dafny uses. The Z3
SMT solver that Dafny depends on attempts to efficiently search for
proofs, but does so using both incomplete heuristics and a degree of
randomness, with the result that it can sometimes fail to find a proof
even when one exists (or continue searching forever).

Dafny provides some features to mitigate this issue, primarily focused
on early detection. The philosophy is that, if Dafny programmers are
alerted to proofs that show early signs of brittleness, before they are
obviously so, they can refactor the proofs to make them less brittle
before further development becomes difficult.

The mechanism for early detection focuses on measuring the resources
used to discharge a proof obligation (either using duration or a more
deterministic "resource count" metric available from Z3). Dafny can
re-run a given proof attempt multiple times after automatically making
minor changes to the structure of the input or to the random choices
made by the solver.  If the resources used during these attempts (or the
ability to find a proof at all) vary widely, we use this as a proxy
metric indicating that the proof may be brittle.

#### 13.7.6.1. Measuring proof brittleness

To measure the brittleness of your proofs, start by using the `dafny
measure-complexity` command with the `--iterations N` flag to instruct
Dafny to attempt each proof goal `N` times, using a different random
seed each time. The random seed used for each attempt is derived from
the global random seed `S` specified with `-randomSeed:S`, which
defaults to `0`. The random seed affects the structure of the SMT
queries sent to the solver, changing the ordering of SMT commands, the
variable names used, and the random seed the solver itself uses when
making decisions that can be arbitrary.

For most use cases, it also makes sense to specify the
`--log-format csv` flag, to log verification cost statistics to a
CSV file. By default, the resulting CSV files will be created in the
`TestResults` folder of the current directory.

Once Dafny has completed, the
[`dafny-reportgenerator`](https://github.com/dafny-lang/dafny-reportgenerator/)
tool is a convenient way to process the output. It allows you to specify
several limits on statistics computed from the elapsed time or solver
resource use of each proof goal, returning an error code when it detects
violations of these limits. You can find documentation on the full set
of options for `dafny-reportgenerator` in its
[`README.md`](https://github.com/dafny-lang/dafny-reportgenerator/blob/main/README.md)
file.

In general, we recommend something like the following:

<!-- %no-check -->
```bash
dafny-reportgenerator --max-resource-cv-pct 10 TestResults/*.csv
```

This bounds the [coefficient of
variation](https://en.wikipedia.org/wiki/Coefficient_of_variation) of
the solver resource count at 10% (0.10). We recommend a limit of less
than 20%, perhaps even as low as 5%. However, when beginning to analyze
a new project, it may be necessary to set limits as high as a few
hundred percent and incrementally ratchet down the limit over time.

When first analyzing proof brittleness, you may also find that certain proof
goals succeed on some iterations and fail on others. If your aim is
first to ensure that brittleness doesn't worsen and then to start
reducing it, integrating `dafny-reportgenerator` into CI and using the
`--allow-different-outcomes` flag may be appropriate. Then, once you've
improved brittleness sufficiently, you can likely remove that flag (and
likely have significantly lower limits on other metrics).

#### 13.7.6.2. Improving proof brittleness

Reducing proof brittleness is typically closely related to improving
performance overall. As such, [techniques for debugging slow
verification](#sec-verification-debugging-slow) are typically useful for
debugging brittle proofs, as well. See also the
[verification optimization
guide](../VerificationOptimization/VerificationOptimization).

## 13.8. Compilation {#sec-compilation}

The `dafny` tool can compile a Dafny program to one of several target languages. Details and idiosyncrasies of each
of these are described in the following subsections. In general note the following:

- The compiled code originating from `dafny` can be combined with other source and binary code, but only the `dafny`-originated code is verified.
- Output file or folder names can be set using `--output`.
- Code generated by `dafny` requires a Dafny-specific runtime library.  By default the runtime is included in the generated code. However for `dafny translate` it is not
included by default and must be explicitly requested using `--include-runtime`.  All runtime libraries are part of the Binary (`./DafnyRuntime.*`) and Source (`./Source/DafnyRuntime/DafnyRuntime.*`) releases.
- Names in Dafny are written out as names in the target language. In some cases this can result in naming conflicts. Thus if a Dafny program is intended to be compiled to a target language X, you should avoid using Dafny identifiers that are not legal identifiers in X or that conflict with reserved words in X.

To be compilable to an executable program, a Dafny program must contain a `Main` entry point, as described [here](#sec-user-guide-main).


The experimental hidden target `dfy-source` emits proof-preserving Dafny source:
`dafny translate dfy-source --type-system-refresh --member-invariants --recursive-modules input.dfy --output printed`.
The output is `printed-DafnySource/printed.dfy`. Re-verify that file with the same
language/verification options, then execute it using an executable target, for example
`dafny run --target cs --type-system-refresh --member-invariants --recursive-modules printed-DafnySource/printed.dfy`.
It retains contracts, ghost proofs, module/export/refinement structure and all parsed
modules, including library modules and modules marked `{:compile false}`. It uses source
serialization before resolution rather than compiled code lowering; it neither resolves
proofs away nor carries a library verification certificate. The emitted file must be
checked afresh. Supply the same feature options and external dependencies when loading it;
when standard-library source was included, disable automatic standard-library loading to
avoid duplicate modules. Compilation ownership options (`--outer-module` and translation
records) and direct execution of this source-only target are rejected.
The existing internal `dfy` target remains a separate compiled-DAST target.

### 13.8.1.1 Built-in declarations {#sec-compilation-built-ins}

Dafny includes several built-in types such as tuples, arrays, arrows (functions), and the `nat` subset type.
The supporting target language code for these declarations could be emitted on-demand,
but these could then become multiple definitions of the same symbols when compiling multiple components separately. 
Instead, all such built-ins up to a pre-configured maximum size are included in most of the runtime libraries.
This means that when compiling to certain target languages, the use of such built-ins above these maximum sizes,
such as tuples with more than 20 elements, is not supported.
See the [Supported features by target language](#sec-supported-features-by-target-language) table
for the details on these limits.

### 13.8.2. `extern` declarations {#sec-extern-decls}

A Dafny declaration can be marked with the [`{:extern}`](#sec-extern) attribute to
indicate that it refers to an external definition that is already
present in the language that the Dafny code will be compiled to (or will
be present by the time the final target-language program is compiled or
run).

Because the [`{:extern}`](#sec-extern) attribute controls interaction with code written
in one of many languages, it has some language-specific behavior,
documented in the following sections. However, some aspects are
target-language independent and documented here.

The attribute can also take several forms, each defining a different
relationship between a Dafny name and a target language name. In the
form [`{:extern}`](#sec-extern), the name of the external definition is
assumed to be the name of the Dafny declaration after some
target-specific name mangling. However, because naming conventions (and
the set of allowed identifiers) vary between languages, Dafny allows
additional forms for the `{:extern}` attribute.

The form `{:extern <s1>}` instructs `dafny` to compile references to most
declarations using the name `s1` instead of the Dafny name. For [abstract
types](#sec-abstract-types), however, `s1` is sometimes used as a hint as
to how to declare that type when compiling. This hint is interpreted
differently by each compiler.

Finally, the form `{:extern <s1>, <s2>}` instructs `dafny` to use `s2` as
the direct name of the declaration. `dafny` will typically use a
combination of `s1` and `s2`, such as `s1.s2`, to reference the
declaration. It may also be the case that one of the arguments is simply
ignored, depending on the target language.

The recommended style is to prefer `{:extern}` when possible, and use
similar names across languages. This is usually feasible because
existing external code is expected to have the same interface as the
code that `dafny` would generate for a declaration of that form. Because
many Dafny types compile down to custom types defined in the Dafny
runtime library, it's typically necessary to write wrappers by hand that
encapsulate existing external code using a compatible interface, and
those wrappers can have names chosen for compatibility. For example,
retrieving the list of command line arguments when compiling to C\#
requires a wrapper such as the following:

```cs
using icharseq = Dafny.ISequence<char>;
using charseq = Dafny.Sequence<char>;

namespace Externs_Compile {
  public partial class __default {
    public static Dafny.ISequence<icharseq> GetCommandLineArgs() {
      var dafnyArgs = Environment
                      .GetCommandLineArgs()
                      .Select(charseq.FromString);
      return Dafny.Sequence<icharseq>.FromArray(dafnyArgs.ToArray());
    }
}
```

This serves as an example of implementing an extern,
but was only necessary to retrieve command line arguments historically,
as `dafny` now supports capturing these arguments via a main method
that accepts a `seq<string>` (see the section on the [Main method](#sec-user-guide-main)).

Note that `dafny` does not check the arguments to `{:extern}`, so it is
the user's responsibility to ensure that the provided names result in
code that is well-formed in the target language.

Also note that the interface the external code needs to implement
may be affected by compilation flags. In this case, if `--unicode-char:true`
is provided, `dafny` will compile its `char` type to the `Dafny.Rune`
C# type instead, so the references to the C# type `char` above
would need to be changed accordingly. The reference to `charseq.FromString`
would in turn need to be changed to `charseq.UnicodeFromString` to
return the correct type.

Most declarations, including those for modules, classes, traits, member
variables, constructors, methods, function methods, and abstract types,
can be marked with `{:extern}`.

Marking a module with `{:extern}` indicates that the declarations
contained within can be found within the given module, namespace, package, or
similar construct within the target language. Some members of the Dafny
module may contain definitions, in which case code for those definitions
will be generated. Whether this results in valid target code may depend
on some target language support for something resembling "partial"
modules, where different subsets of the contents are defined in
different places.

The story for classes is similar. Code for a class will be generated
if any of its members are not `{:extern}`. Depending on the target
language, making either all or none of the members `{:extern}` may be
the only options that result in valid target code. Traits with
`{:extern}` can refer to existing traits or interfaces in the target
language, or can refer to the interfaces of existing classes.

Member variables marked with `{:extern}` refer to fields or properties
in existing target-language code. Constructors, methods, and functions
refer to the equivalent concepts in the target language. They
can have contracts, which are then assumed to hold for the existing
target-language code. They can also have bodies, but the bodies will not
be compiled in the presence of the `{:extern}` attribute. Bodies can
still be used for reasoning, however, so may be valuable in some cases,
especially for function methods.

Types marked with `{:extern}` must be opaque. The name argument, if any,
usually refers to the type name in the target language, but some
compilers treat it differently.

Detailed description of the `dafny build` and `dafny run` commands and 
the `--input` option (needed when `dafny run` has more than one input file)
is contained [in the section on command-line structure](#command-line).

### 13.8.3. Replaceable modules
To enable easily customising runtime behavior across an entire Dafny program, Dafny has placeholder modules. Here follows an example:

<!-- %check-run -->
```dafny
replaceable module Foo {
  method Bar() returns (i: int) 
    ensures i >= 2
}

method Main() {
  var x := Foo.Bar();
  print x;
}
// At this point, the program can be verified but not run.

module ConcreteFoo replaces Foo {
  method Bar() returns (i: int) {
    return 3; // Main will print 3.
  }
}
// ConcreteFoo can be swapped out for different replacements of Foo, to customize runtime behavior.
```

When replacing a replaceable module, the same rules apply as when refining an abstract module. However, unlike an abstract module, a placeholder module can be used as if it is a concrete module. When executing code, using for example `dafny run` or `dafny translate`, any program that contains a placeholder module must also contain a replacement of this placeholder. When using `dafny verify`, placeholder modules do not have to be replaced.

In a program that contains a replacement, every use of the replaceable module is a use of its replacement. So a replacement may not use the module it replaces, other than by replacing it: it may not import that module, and it may not depend on a module that depends on that module. A module depends on the modules it imports, on the modules nested in it, on the module it refines, and on whatever those depend on; a use of a replaceable module also counts as a use of its replacement. Otherwise the replacement and a client of the replaceable module would depend on each other, which Dafny does not allow of any two modules. In the following program, `FooImpl` imports `Bar`, which imports `Foo`, so Dafny reports an error at `replaces Foo`:

<!-- %no-check -->
```dafny
replaceable module Foo { function G(n: nat): nat }
module Bar { import Foo  function F(n: nat): nat { Foo.G(n) } }
module FooImpl replaces Foo {
  import Bar // error: FooImpl -> Bar -> Foo
  function G(n: nat): nat { Bar.F(n) + 1 }
}
```

A replacement may import any module that does not depend on the module it replaces, and it may use what the replaceable module itself imports.

A client of a replaceable module is verified against that module, not against its replacement. So a replacement may promise more to the client than the module it replaces, but it may not ask more of it. This matters for a trait of the replaceable module that a type of the client extends. If a type outside the replaced module extends the trait, directly or not, then the replacement may not

* add a postcondition to a method or function of the trait that such a type implements, or replace its `decreases *` by a clause that promises termination;
* give a body to a function of the trait that such a type implements, or a value to a constant of the trait;
* add a method, function or lemma without a body to the trait, or a field or constant without a value (a ghost one is allowed if its type is known to be nonempty);
* add any other instance member to the trait whose name is that of a member of such a type.

The same holds for the members of a parent that the replacement adds to the trait. In the following program, `Use` would divide by zero:

<!-- %no-check -->
```dafny
replaceable module Shapes {
  trait Shape extends object { method Area() returns (r: int) }
  method Use(s: Shape)
}
module Client { import Shapes
  class Point extends Shapes.Shape { constructor () {} method Area() returns (r: int) { r := 0; } }
}
module ShapesImpl replaces Shapes {
  trait Shape ... { method Area() returns (r: int) ensures r > 0 } // error: Point was verified without this
  method Use(s: Shape) { var r := s.Area(); print 10 / r; }
}
```

To rely on such a contract, write it in the replaceable module. For the same reason, a replacement may not give a function a body from which `{:autoReq}` infers a precondition, and, with `--member-invariants`, it may not add an invariant to a type of the module it replaces, unless that type is an abstract type without invariants.

Replaceable modules are particularly useful for defining behavior that depends on which target language Dafny is translated to.

### 13.8.4. C\#

For a simple Dafny-only program, the translation step converts a `A.dfy` file into `A.cs`;
the build step then produces a `A.dll`, which can be used as a library or as an executable (run using `dotnet A.dll`).

It is also possible to run the dafny files as part of a `csproj` project, with these steps:
- create a dotnet project file with the command `dotnet new console`
- delete the `Program.cs` file
- build the dafny program: `dafny build A.dfy`
- run the built program `dotnet A.dll`

The last two steps can be combined:
`dafny run A.dfy`

Note that all input `.dfy` files and any needed runtime library code are combined into a single `.cs` file, 
which is then compiled by `dotnet` to a `.dll`.


When C# code refers to an abstract type of a replaceable module, the compiler uses the
type in the module that replaces it. This includes client signatures, type descriptors,
and default values. The option `--cs-replacement-types`, which used to enable this,
is still accepted but has no effect.

Examples of how to integrate C# libraries and source code with Dafny source code
are contained in [this separate document](integration-cs/IntegrationCS).

### 13.8.5. Java

The Dafny-to-Java compiler translation phase writes out the translated files of a file _A_`.dfy`
to a directory _A_`-java`. 
The build phase writes out a library or executable jar file.
The `--output` option (`-out` in the legacy CLI) can be used to choose a
different jar file path and name and correspondingly different directory for .java and .class files. 

The compiler produces a single wrapper method that then calls classes in 
relevant other `.java` files. Because Java files must be named consistent
with the class they contain, but Dafny files do not, there may be no relation
between the Java file names and the Dafny file names.
However, the wrapper class that contains the Java `main` method is named for
the first `.dfy` file on the command-line.

The step of compiling Java files (using `javac`) requires the Dafny runtime library. 
That library is automatically included if dafny is doing the compilation,
but not if dafny is only doing translation.

Examples of how to integrate Java source code and libraries with Dafny source
are contained in [this separate document](integration-java/IntegrationJava).

### 13.8.6. Javascript

The Dafny-to-Javascript compiler translates all the given `.dfy` files into a single `.js` file, 
which can then be run using `node`. (Javascript has no compilation step). 
The build and run steps are simply
- `dafny build --target:js A.dfy`
- `node A.js`

Or, in one step,
- `dafny run A.dfy`

Examples of how to integrate Javascript libraries and source code with Dafny source
are contained in [this separate document](integration-js/IntegrationJS).

### 13.8.7. Go

The Dafny-to-Go compiler translates all the given `.dfy` files into a single
`.go` file in `A-go/src/A.go`; the output folder can be specified with the 
`-out` option. For an input file `A.dfy` the default output folder is `A-go`. 
Then, Dafny compiles this program and creates an `A.exe` executable in the same folder as `A.dfy`.
Some system runtime code is also placed in `A-go/src`.
The build and run steps are
- `dafny build --target:go A.dfy`
- `./A`

The uncompiled code can be compiled and run by `go` itself using
- ``(cd A-go; GO111MODULE=auto GOPATH=`pwd` go run src/A.go)``

The one-step process is
- `dafny run --target:go A.dfy`

The `GO111MODULE` variable is used because Dafny translates to pre-module Go code.
When the implementation changes to current Go, the above command-line will
change, though the `./A` alternative will still be supported.

Examples of how to integrate Go source code and libraries with Dafny source
are contained in [this separate document](integration-go/IntegrationGo).

### 13.8.8. Python

The Dafny-to-Python compiler is still under development. However, simple
Dafny programs can be built and run as follows. The Dafny-to-Python
compiler translates the `.dfy` files into a single `.py` file along with 
supporting runtime library code, all placed in the output location 
(`A-py` for an input file A.dfy, by default).

The build and run steps are
- `dafny build --target:py A.dfy`
- `python A-py/A.py`

In one step:
- `dafny run --target:py A.dfy`

The opt-in option `--python-reorder-replacements` orders generated Python modules
by their compilation dependencies after applying module replacements. Use it when
a module consumes a replaceable module whose implementation would otherwise be
emitted later. Dependencies of the implementation are emitted first as well.
The option is disabled by default because changing module import order can change
initialization order. A cycle introduced by replacement is reported as a
compilation error when this option is enabled.

Examples of how to integrate Python libraries and source code with Dafny source
are contained in [this separate document](integration-py/IntegrationPython).

### 13.8.9. C++

The C++ backend was written assuming that it would primarily support writing
C/C++ style code in Dafny, which leads to some limitations in the current
implementation.

- The C++ compiler does not support BigIntegers, so do not use `int`, or raw instances of
  `arr.Length`, or sequence length, etc. in executable code.  You can however,
  use `arr.Length as uint64` if you can prove your array is an appropriate
  size.  The compiler will report inappropriate integer use.
- The C++ compiler does not support advanced Dafny features like traits or coinductive
  types.
- There is very limited support for higher order functions even for array initialization.  Use
  extern definitions like newArrayFill (see 
  [extern.dfy](https://github.com/dafny-lang/dafny/blob/master/Test/c++/extern.dfy)) or
  similar.  See also the example in [`functions.dfy`]
  (https://github.com/dafny-lang/dafny/blob/master/Test/c++/functions.dfy).
- The current backend also assumes the use of C++17 in order to cleanly and
  performantly implement datatypes.

### 13.8.10. Supported features by target language {#sec-supported-features-by-target-language}

Some Dafny features are not supported by every target language.
The table below shows which features are supported by each backend.
An empty cell indicates that a feature is not supported,
while an X indicates that it is.

{% include_relative Features.md %}

## 13.9. Dafny Command Line Options {#sec-command-line-options}

There are many command-line options to the `dafny` tool.
The most current documentation of the options is within the tool itself,
using the `-?` or `--help` or `-h` options.

Remember that options are typically stated with either a leading `--`.

Legacy options begin with either '-' or '/'; however they are being
migrated to the POSIX-compliant `--` form as needed.

### 13.9.1. Help and version information {#sec-controlling-help}

These options emit general information about commands, options and attributes.
When present, the dafny program will terminates after emitting the requested information
but without processing any files.

* `--help`, `-h` - shows the various commands (which have help information under them as `dafny <command> -h`

* `--version` - show the version of the build

Legacy options:

* `-?` - print out the legacy list of command-line options
  and terminate. All of these options are also described in this and
  the following sections.

* `-attrHelp` - print out the current list of supported attribute
  declarations and terminate.

* `-env:<n>` - print the command-line arguments supplied to the program.
  The value of `<n>` can be one of the following.

  * `0` - never print command-line arguments.

  * `1` (default) - print them to Boogie (`.bpl`) files and prover logs.

  * `2` - operate like with option `1` but also print to standard output.

* `-wait` - wait for the user to press `Enter` before terminating after a successful execution.

### 13.9.2. Controlling input {#sec-controlling-input}

These options control how Dafny processes its input.

* `-stdin` - read standard input and treat it as Dafny source code,
  instead of reading from a file.

* `--library:<files>` - treat the given files as _library_ code, namely, skip
these files (and any files recursively included) during verification;
the value may be a comma-separated-list of files or folders; folders are expanded into
a list of all .dfy files contained, recursively, in those folders

* `--prelude:<file>` (was `-dprelude`) - select an alternative Dafny prelude file. This
  file contains Boogie definitions (including many axioms) required by
  the translator from Dafny to Boogie. Using an alternative prelude is
  primarily useful if you're extending the Dafny language or changing
  how Dafny constructs are modeled. The default prelude is 
  [here](https://github.com/dafny-lang/dafny/blob/master/Source/DafnyCore/DafnyPrelude.bpl).

### 13.9.3. Controlling plugins {#sec-controlling-plugins}

Dafny has a plugin capability. 
A plugin has access to an AST of the dafny input files
after all parsing and resolution are performed (but not verification)
and also to the command-line options.

This facility is still _experimental_ and very much in flux, particularly 
the form of the AST. The best guides to writing a new plugin are
(a) the documentation in [the section of this manual on plugins](#sec-plugins) 
and (b) example plugins in the
`src/Tools` folder of the `dafny-lang/compiler-bootstrap` repo.

The value of the option `--plugin` is a path to a dotnet dll that contains
the compiled plugin.

### 13.9.4. Controlling output {#sec-controlling-output}

These options instruct Dafny to print various information about your
program during processing, including variations of the original source
code (which can be helpful for debugging).

* `--use-basename-for-filename` - when enabled, just the filename without the 
directory path is used in error messages; this make error message shorter and 
not tied to the local environment (which is a help in testing)

* `--output`, `-o` - location of output files [translate, build]

* `--show-snippets` - include with an error message some of the source code text
in the neighborhood of the error; the error location (file, line, column) is always given

* `--solver-log <file>` - [verification only] the file in which to place the SMT text sent to the solver

* `--pipeline-profile <file>` - [verification and resolution] (experimental) write timing
  events of the verification pipeline to `<file>`, one JSON object per line: a
  manifest of the run (version, arguments, runtime, GC mode, core count); spans for
  finding the root files, parsing, cloning the parsed program and resolution; per
  module, the wait for the translator lock, reading the prelude, translation to
  Boogie and Boogie's preparation of the module's tasks; per verification task, the
  times it was submitted, started by a solver and completed, with its outcome and
  resource count; for the command-line verifier, when each module's symbols were
  started and finished and its cache released; and a final summary. Each span also
  records the process-wide change in allocated bytes, garbage collections, GC pause
  time and process CPU time over its interval. Times are milliseconds on a
  monotonic clock. The option only adds the file: Dafny's other output, and what it
  sends to the solver, are the same with and without it. The driver
  `.github/review/pipeline-profile.py` in Dafny's repository summarizes a profile.
  `dafny resolve` accepts the option too. Both commands also write front-end
  events, each with the wall time, the CPU time and the allocated bytes of the
  thread that ran it, and the process's GC pause time: one per file parsed (or
  `.doo` file read); the module dependency graph (imports, refinement, exports and
  nesting); one per module declaration resolved, with the time of each phase of its
  resolution (registration/export, setup, member signatures, module attributes,
  bodies, and accessible members are separate; export-view resolution uses the
  distinct `exportViewSetup`, `exportSignature`, `exportModuleAttributes`,
  `exportBody` and `exportAccessibleMembers` phases); one per global resolution
  pass; and one per module translated to Boogie. Three hidden options extend it for
  measurements: `--pipeline-profile-heap`
  forces a full compacting garbage collection after parsing, after resolution and
  when each module's results are reported, and records the live heap (this changes
  timing); `--pipeline-profile-gc-events` records each collection and each pause
  from the runtime's GC events; and `--pipeline-profile-hold <directory>` waits at
  each of those heap points for a driver to take a heap dump. The driver
  `.github/review/frontend-profile.py` runs and analyzes these measurements.
  Module resolution events are measured on the worker performing the resolution
  or cache lookup, at both zero and positive `--resolution-threads`. Their `id`
  refers to canonical graph order; the events themselves arrive in worker
  completion order. `cached: true` reports reuse without replaying the original
  phases. `status` distinguishes completed lookup/resolution (including diagnostic
  errors), cancellation and failure; interrupted lookups have `cached: null`.
  Thread-local phases are cleared after every attempt. Simultaneous workers'
  wall intervals overlap, so the driver's serial global-work subtraction and
  ideal parallel bound are omitted for profiles with positive resolution threads.

* `--log-format <configuration>` - [verification only] (was `-verificationLogger:<configuration string>`)
  log verification
  results to the given test result logger. The currently supported
  loggers are `trx`, `csv`, `json`, and `text`. You can provide configuration using the same string
  format as when using the `--logger` option for dotnet test, such as:

        -verificationLogger:trx;LogFileName=<...>

  Assertion-batch resource counts and their totals are signed 64-bit integers.
  In particular, the CSV `TestResult.ResourceCount` field retains the solver's
  batch count without narrowing it to 32 bits.

  The exact mapping of verification concepts to these formats is
  experimental and subject to change!

  The `trx` and `csv` loggers automatically choose an output file name
  by default, and print the name of this file to the console. The `text`
  and `json` loggers print to the console by default and accept the
  `LogFileName` option.

  The experimental B3 backend logs each selected implementation with
  its backend, source location, outcome and elapsed time, including implementations
  verified while building project dependencies. B3 log files must be new files.
  See [B3 structured logs](../dev/b3/backend.md#structured-logs)
  for the resource-count definition and format details.

  The `text` logger also includes a more detailed breakdown of what
  assertions appear in each assertion batch. When combined with the
  `-vcsSplitOnEveryAssert` option, it will provide approximate time and
  resource use costs for each assertion, allowing identification of
  especially expensive assertions.


Legacy options:

* `-stats` - print various statistics about the Dafny files supplied on
  the command line. The statistics include the number of total
  functions, recursive functions, total methods, ghost methods, classes,
  and modules. They also include the maximum call graph width and the
  maximum module height.

* `-dprint:<file>` - print the Dafny program after parsing (use `-` for
  `<file>` to print to the console).

* `-rprint:<file>` - print the Dafny program after type resolution (use
  `-` for `<file>` to print to the console).

* `-printMode:<Everything|DllEmbed|NoIncludes|NoGhost>` - select what to
  include in the output requested by `-dprint` or `-rprint`. The
  argument can be one of the following.

  * `Everything` (default) - include everything.

  * `DllEmbed`- print the source that will be included in a compiled DLL.

  * `NoIncludes` - disable printing of methods incorporated via the
    include mechanism that have the `{:verify false}` attribute, as well
    as datatypes and fields included from other files.

  * `NoGhost` - disables printing of functions, ghost methods, and proof
    statements in implementation methods. Also disable anything
    `NoIncludes` disables.

* `-printIncludes:<None|Immediate|Transitive>` - select what information
  from included files to incorporate into the output selected by
  `-dprint` or `-rprint`. The argument can be one of the following.

  * `None` (default) - don't print anything from included files.

  * `Immediate` - print files directly included by files specified on
    the command line. Exit after printing.

  * `Transitive` - print files transitively included by files specified
    on the command line. Exit after printing.

* `-view:<view1, view2>` - this option limits what is printed by /rprint
  for a module to the names that are part of the given export set;
  the option argument is a comma-separated list of fully-qualified export
  set names.

* `-funcCallGraph` - print out the function call graph. Each line has
  the format `func,mod=callee*`, where `func` is the name of a function,
  `mod` is the name of its containing module, and `callee*` is a
  space-separated list of the functions that `func` calls.

* `--show-snippets` (was `-showSnippets:<n>` ) - show a source code snippet for each Dafny
  message. The legacy option was `-showSnippets` with values 0 and 1 for false and true.


* `-printTooltips` - dump additional positional information (displayed
  as mouse-over tooltips by LSP clients) to standard output as `Info`
  messages.

* `-pmtrace` - print debugging information from the pattern-match
  compiler.

* `-titrace` - print debugging information during the type inference
  process.

* `-diagnosticsFormat:<text|json>` - control how to report errors, warnings, and info
  messages.  `<fmt>` may be one of the following:

  * `text` (default): Report diagnostics in human-readable format.
  * `json`: Report diagnostics in JSON format, one object per diagnostic, one
    diagnostic per line.  Info-level messages are only included with
    `-printTooltips`.  End positions are only included with `-showSnippets:1`.
    Diagnostics are the following format (but without newlines):

    ```json
    {
      "location": {
        "filename": "xyz.dfy",
        "range": { // Start and (optional) end of diagnostic
          "start": {
            "pos": 83, // 0-based character offset in input
            "line": 6, // 1-based line number
            "character": 0 // 0-based column number
          },
          "end": { "pos": 86, "line": 6, "character": 3 }
        }
      },
      "severity": 2, // 1: error; 2: warning; 4: info
      "message": "module-level const declarations are always non-instance ...",
      "source": "Parser",
      "relatedInformation": [ // Additional messages, if any
        {
          "location": { ... }, // Like above
          "message": "...",
        }
      ]
    }
    ```

### 13.9.5. Controlling language features {#sec-controlling-language}

These options allow some Dafny language features to be enabled or
disabled. Some of these options exist for backward compatibility with
older versions of Dafny.

* `--default-function-opacity:<transparent|autoRevealDependencies|opaque>` - Change the default opacity of functions.
  * `transparent` (default) means functions are transparent, can be manually made opaque and then revealed.
  * `autoRevealDependencies` makes all functions not explicitly labelled as opaque to be opaque but reveals them automatically in scopes which do not have `{:autoRevealDependencies false}`.
  * `opaque` means functions are always opaque so the opaque keyword is not needed, and functions must be revealed everywhere needed for a proof.

* `--function-syntax` (value '3' or '4') - permits a choice of using the Dafny 3 syntax (`function` and `function method`)
or the Dafny 4 syntax (`ghost function` and `function`)

* `--quantifier-syntax` (value '3' or '4') - permits a choice between the Dafny 3 and Dafny 4 syntax for quantifiers

* `--unicode-char` - if false, the `char` type represents any UTF-16 code unit,
  that is, any 16-bit value, including surrogate code points and
  allows `\uXXXX` escapes in string and character literals.
  If true, `char` represents any Unicode scalar value,
  that is, any Unicode code point excluding surrogates and
  allows `\U{X..X}` escapes in string and character literals. 
  The default is false for Dafny version 3 and true for version 4.
  The legacy option was `-unicodeChar:<n>` with values 0 and 1 for
  false and true above.

* `--invariant-constructor-inference` - with the refreshed type system
  (`--type-system-refresh`), let an argument of a datatype constructor whose
  formal type uses a type parameter in a non-variant position fix that type
  argument. For example, with `datatype List<T> = Nil | Cons(hd: T, tl: List<T>)`,
  `h: int` and `ts: List<Pos>`, the constructor in `Cons(h, ts)` gets the type
  argument `Pos` from `ts`, so `h` is checked to be a `Pos`. Without it the type
  argument is widened to `int` from `h`, and `ts` must then be proved to be a
  `List<int>`, which the verifier cannot prove without induction. Every argument
  is still checked against the chosen type; a type parameter declared covariant
  (`+T`) is not affected. Disabled by default, and it has no effect on the legacy
  resolver. Use `invariant-constructor-inference = true` in a project file's
  `[options]` section.

* `--contextual-quantifier-domains` - with the refreshed type system
  (`--type-system-refresh`), infer the omitted type of a bound variable of a
  `forall` or `exists` expression from the function parameters it is passed to.
  If every use of the variable is as a direct argument of a call to a function
  without type parameters, and all those parameters are declared with the same
  type `S`, which has the variable's inferred base type, the variable gets type
  `S`, as if it were written `x: S`. For example, with
  `type T = d: D | d.s != iset{}` and `predicate Q(F: iset<T>, b: T)`,
  `exists b :: Q(F, b)` ranges over `T`. Without it the variable gets the base
  type `D`, and the call must then prove that `b` is a `T`. Any other use of the
  variable, such as `b.s`, keeps the base type. This changes what the quantifier
  ranges over, and so it can change the verdict of a program. Disabled by
  default, and it has no effect on the legacy resolver. Use
  `contextual-quantifier-domains = true` in a project file's `[options]`
  section.

* `--conservative-match-inference` - with the refreshed type system
  (`--type-system-refresh`), infer the type of the source of a `match`, and
  decide whether an identifier in a pattern is a constructor or a bound variable,
  by propagating the constraints already known before making any default type
  decision. Without it, resolving a `match` whose source type is not yet known can
  give an earlier integer literal its default type `int` before the enclosing
  context, such as a function's declared result type, is seen; for example,
  `if x == 0 then Some(0) else var d := foo(x); match d ...` in a function whose
  result type is `Option<int32>` is then rejected. Enabled by default;
  `--conservative-match-inference:false` restores the earlier inference, and
  `conservative-match-inference = false` does the same in a project file's
  `[options]` section. It has no effect on the legacy resolver. See the
  [match expression](#sec-match-expression) for what it does not fix.

* `--ancestor-qualified-module-ids` - let a `refines` clause or `import` whose
  qualified module name starts with modules that enclose it, as in
  `module A.C refines A.B`, depend on the module it names instead of on the
  enclosing module. Without it, such a name always makes a cycle, since a module
  depends on the modules nested in it, and the program is rejected. With it, the
  leading names of enclosing modules are skipped, and the next name is looked up
  among the modules declared in the enclosing module, as the name alone would be
  inside it, without consulting that module's export sets; refining or importing
  an enclosing module itself is still a cycle. Disabled by default. Use
  `ancestor-qualified-module-ids = true` in a project file's `[options]` section.
  See [module ordering](#sec-module-ordering).

* `--synonym-refines-abstract-type` - let a type synonym `type T<Xs> = U<Xs>` in a
  refining module refine an abstract type `T` that has members, where `U` is a class,
  trait, datatype, newtype or abstract type declared in the refining module. The members
  of `T` are merged into `U`, under the checks of any other refinement of `T`. Without it,
  the synonym is rejected because it cannot declare members. Disabled by default. Use
  `synonym-refines-abstract-type = true` in a project file's `[options]` section. See
  [type refinement](#sec-module-refinement).

* `--inherited-trait-axioms` - let a class, datatype or newtype inherit a bodiless ghost
  member of a trait that is marked `{:axiom}` (a lemma, a ghost method, a ghost function or
  predicate, or a two-state lemma, function or predicate, none of them extreme) without
  implementing it. The member's specification is then a declared axiom about every type
  that extends the trait; an override is still checked, and `dafny audit` lists the axiom
  and each type that inherits it. Under the option, `{:axiom}` on a bodiless compiled or
  extreme trait member is an error. Without it, every bodiless trait member must be
  implemented. Disabled by default. Use `inherited-trait-axioms = true` in a project file's
  `[options]` section. See [trait axioms](#sec-trait-axioms).

* `--refinement-extends` - let a class or trait declaration in a refining module add parent
  traits to the declaration it refines, as in `trait T ... extends S { }`. The parents of the
  refined declaration are kept, and the added ones follow them. Every check that an added
  parent calls for (members to implement, override checks, fields to assign, termination) is
  made in the refining module, also for members it inherits. A refinement cannot make a
  trait a reference type. Without the option, an `extends` clause after `...` is a parse
  error. Disabled by default. Use `refinement-extends = true` in a project file's
  `[options]` section. See [refinement of classes and traits](#sec-module-refinement).

* `--refinement-renaming` - in a refining module, let the redeclaration of a function,
  method, lemma or constructor rename its type parameters, its out-parameters, its result and
  the local names of its in-parameters, and let the redeclaration of a class, trait, datatype,
  newtype or abstract type rename its type parameters. A named argument still uses the name
  the parameter was first declared with. The inherited specification and body are renamed
  with the declaration, and a renaming that would change what a name in inherited code refers
  to is an error. The type of a parameter or result may be written differently from the
  refined declaration if it is the same type, with type synonyms expanded. Disabled by
  default. Use `refinement-renaming = true` in a project file's
  `[options]` section. See [renaming in a refinement](#sec-refinement-renaming).

* `--copy-imports` - accept the copying import `import X := Q`, which gives the importing
  module a copy of the module `Q`, named `X`. The types of the copy are different from those
  of `Q` and of every other copy of `Q`; its functions and constants have the definitions of
  `Q`. A module that refines the importing module gets copies of its own and may rebind an
  inherited copy by another copying import whose target is the previous target or refines it.
  The rebinding keeps `opened` and every explicitly named export set. Without the option,
  the syntax is a parse error. A library built with the option can be used only with the
  option. Disabled by default. Use `copy-imports = true` in a project file's `[options]`
  section. See [copying imports](#sec-copying-imports).

* `--opaque-block-contracts` - after an opaque block in compiled code, use only the
  `modifies` and `ensures` clauses of the block, even if its statements are all ghost or it
  has none. Without the option, the verifier uses that such a block cannot change the
  non-ghost fields of the objects in its `modifies` clause. Disabled by default. Use
  `opaque-block-contracts = true` in a project file's `[options]` section. See
  [opaque blocks](#sec-opaque-block).

* `--reject-hide-reveal-arguments` - report an error for arguments or type arguments in a
  hide or reveal statement, such as `reveal F(5)`. Without the option, they are ignored.
  Disabled by default. Use `reject-hide-reveal-arguments = true` in a project file's
  `[options]` section. See [hiding and revealing function bodies](#hide-statement).

* `--decreases-orders` - (experimental) accept a decreases component `e by O`, where `O`
  is a closed ghost expression of the standard library's trait type
  `Std.Termination.Orders.Wfo<T>` and `e` has type `T`. A call or loop iteration must make
  `O.gt(old e, e)` true, or leave `e` unchanged. Requires `--type-system-refresh` and
  `--general-traits=datatype` (or `full`). With `--modular-termination`, such components are
  also allowed in `{:global}` and `{:callback}` bounds, and the orders library is loaded and
  verified with the program. Disabled by default. Use `decreases-orders = true` in a project file's
  `[options]` section. See [well-founded orders](#sec-decreases-by).

* `--lemma-bindings` - (experimental) accept an expression `var y1, ..., yk := L(args); e`,
  where `L` is a lemma with `k` out-parameters. The call is checked as a lemma call
  statement is, and in `e` the variables, which are ghost, denote results that satisfy
  `L`'s postcondition. The results are a fixed function of the lemma, its arguments and, if
  the postcondition reads the heap, the heap. `L` must be an ordinary lemma whose
  out-parameter types contain no references and whose postcondition is an expression that
  a function body could contain. Requires `--type-system-refresh`. A program that uses a
  library that binds the results of a lemma must set the option, too. Disabled by default. Use
  `lemma-bindings = true` in a project file's `[options]` section. See
  [binding the results of a lemma](#sec-lemma-binding).

* `--modular-termination` - (experimental; it does not yet establish termination in every
  program) run the checks of [global bounds](#sec-global-decreases) on every program, not only
  on one that uses them, and add those that are not yet on by default: a dispatched call from
  code with a bound to an undeclared member of a `{:termination false}` trait is rejected, and
  libraries must carry a termination record. By default Dafny accepts `decreases {:global}`
  clauses, and, in a program that uses them, rejects a call dispatched to a
  bodyless member of a trait whose implementations may lie in other modules unless it
  goes to a smaller `decreases {:global}` bound, and a call to known code that can reach
  such a dispatched call unless it goes to a bound that is not larger. A helper that
  forwards a dispatched call therefore needs a bound of its own. Code without a bound that
  can reach such a dispatched call (a type's constraint, witness or component defaults, or a
  constant's initializer) counts as called wherever a member mentions the type or reads the
  constant, so a member with a bound may not do so. A call through a function value whose
  code is not known (not a lambda expression, nor a function that reaches no dispatched call)
  has no bound either; `decreases {:callback g} E` gives an in-parameter `g` the bound `E`,
  which an application of `g` must be below and the value passed for `g` must run under. A
  global or callback bound may only use code that cannot reach such a dispatched call. With `--show-hints`, it
  reports every call that needs one of the rules. The hidden `--legacy-no-modular-termination`
  restores the rules of Dafny 4.11, for migration and comparison. `--modular-termination` is disabled by default. Use
  `modular-termination = true` in a project file's `[options]` section. See
  [global bounds](#sec-global-decreases) for the rules and their limits. The option also declares the type
  `bounded<O, F>` of [bounded callables](#sec-bounded-callables).

Legacy options:

* `-noIncludes` - ignore `include` directives in the program.

* `-noExterns` - ignore `extern` attributes in the program.

<a id="sec-function-syntax"/>

* `--function-syntax:<version>` (was `-functionSyntax:<version>` ) - select what function syntax to
  recognize. The syntax for functions is changing from Dafny version 3
  to version 4. This switch gives early access to the new syntax, and
  also provides a mode to help with migration. The valid arguments
  include the following.

  * `3` (default) - compiled functions are written `function method` and
    `predicate method`. Ghost functions are written `function` and
    `predicate`.

  * `4` - compiled functions are written `function` and `predicate`.
    Ghost functions are written `ghost function` and `ghost predicate`.

  * `migration3to4` - compiled functions are written `function method`
    and `predicate method`. Ghost functions are written `ghost function`
    and `ghost predicate`. To migrate from version 3 to version 4, use
    this flag on your version 3 program to flag all occurrences of
    `function` and `predicate` as parsing errors. These are ghost
    functions, so change those into the new syntax `ghost function` and
    `ghost predicate`. Then, start using \
    `-functionSyntax:4`. This will
    flag all occurrences of `function method` and `predicate method` as
    parsing errors. So, change those to just `function` and `predicate`.
    As a result, your program will use version 4 syntax and have the
    same meaning as your previous version 3 program.

  * `experimentalDefaultGhost` - like `migration3to4`, but allow
    `function` and `predicate` as alternatives to declaring ghost
    functions and predicates, respectively

  * `experimentalDefaultCompiled` - like `migration3to4`, but allow
    `function` and `predicate` as alternatives to declaring compiled
    functions and predicates, respectively

  * `experimentalPredicateAlwaysGhost` - compiled functions are written
    `function`. Ghost functions are written `ghost function`. Predicates
    are always ghost and are written `predicate`.

  This option can also be set locally (at the module level) using the `:options`
  attribute:

<!-- %check-verify -->
  ```dafny
  module {:options "--function-syntax:4"} M {
    predicate CompiledPredicate() { true }
  }
  ```

* `--quantifier-syntax:<version>` (was `-quantifierSyntax:<version>` ) - select what quantifier syntax to recognize.
    The syntax for quantification domains is changing from Dafny version 3 to version 4,
    more specifically where quantifier ranges (`| <Range>`) are allowed.
    This switch gives early access to the new syntax.

    * `3` (default) - Ranges are only allowed after all quantified variables are declared.
        (e.g. `set x, y | 0 <= x < |s| && y in s[x] && 0 <= y :: y`)
    * `4` - Ranges are allowed after each quantified variable declaration.
        (e.g. `set x | 0 <= x < |s|, y <- s[x] | 0 <= y :: y`)

    Note that quantifier variable domains (`<- <Domain>`) are available
    in both syntax versions.

* `-disableScopes` - treat all export sets as `export reveal *` to never
    hide function bodies or type definitions during translation.

* `-allowsGlobals` - allow the implicit class `_default` to contain
  fields, instance functions, and instance methods. These class members
  are declared at the module scope, outside of explicit classes. This
  command-line option is provided to simplify a transition from the
  behavior in the language prior to version 1.9.3, from which point
  onward all functions and methods declared at the module scope are
  implicitly static and field declarations are not allowed at the
  module scope.

### 13.9.6. Controlling warnings {#sec-controlling-warnings}

These options control what warnings Dafny produces, and whether to treat
warnings as errors.

* `--warn-as-errors` (was `-warningsAsErrors`) - treat warnings as errors.

* `--warn-shadowing` (was `-warnShadowing`) - emit a warning if the name 
  of a declared variable caused another variable to be shadowed.

* `--warn-missing-constructor-parentheses` - warn if a constructor name in a pattern might be misinterpreted

* `--warn-unchecked-termination` - warn about each trait with `{:termination false}` and each
  class or trait with `@AssumeCrossModuleTermination`. Calls dispatched through such a trait are
  not checked for termination (see [global bounds](#sec-global-decreases)), so they can recurse
  forever and still verify, and a program can prove `false` through them; `dafny audit` reports
  the same declarations. The warning works as the one for an `assume` statement without
  `{:axiom}` does: like any warning, it fails the command unless `--allow-warnings` is given;
  `{:axiom}` on the declaration, as in `trait {:termination false} {:axiom} T`, acknowledges the
  assumption and suppresses the warning, and so does `--allow-axioms`. Only declarations that
  the run verifies are reported: not those of a library (`--library`, `--standard-libraries` or a
  `.doo` file) or of an included file (unless `--verify-included-files`), which the user cannot
  annotate, and a declaration that a refining module inherits is reported once, where it is
  written. Under
  `--modular-termination` the warning stays, since that option checks these calls only in the
  code verified with it. Enabled by default; `--warn-unchecked-termination=false`, or
  `warn-unchecked-termination = false` in a project file's `[options]` section, turns it off, and so
  does the hidden `--legacy-no-unchecked-termination-warning`, kept for migration and comparison.

Legacy options

* `-deprecation:<n>` - control warnings about deprecated features. The
  value of `<n>` can be any of the following.

   * `0` - don't issue any warnings.

   * `1` (default) - issue warnings.

   * `2` - issue warnings and advise about alternate syntax.

### 13.9.7. Controlling verification {#sec-controlling-verification}

These options control how Dafny verifies the input program, including
how much it verifies, what techniques it uses to perform verification,
and what information it produces about the verification process.

* `--no-verify` - turns off verification (for translate, build, run commands)

* `--verify-included-files` (was `-verifyAllModules`) - verify modules that come from include directives.

  By default, Dafny only verifies files explicitly listed on the command
  line: if `a.dfy` includes `b.dfy`, a call to `Dafny a.dfy` will detect
  and report verification errors from `a.dfy` but not from `b.dfy`.

  With this option, Dafny will instead verify everything: all input
  modules and all their transitive dependencies. This way `Dafny a.dfy`
  will verify `a.dfy` and all files that it includes (here `b.dfy`), as
  well all files that these files include, etc.

  Running Dafny with this option on the file containing your
  main result is a good way to ensure that all its dependencies verify.


* `--track-print-effects` - If true, a compiled method, constructor, or 
   iterator is allowed to have print effects only if it is marked with 
   {{:print}}. (default false)
   The legacy option was `-trackPrintEffects:<n>`) with values 0 or 1
   for false and true.

* `--relax-definite-assignment` - control the rules governing definite
  assignment, the property that every variable is eventually assigned a
  value before it is used.
  * if false (default), enforce definite-assignment for all non-yield-parameter
    variables and fields, regardless of their types
  * if false and `--enforce-determinism` is true, then also performs 
    checks in the compiler that no nondeterministic statements are used
  * if true, enforce definite-assignment rules for compiled
    variables and fields whose types do not support auto-initialization
    and for ghost variables and fields whose type is possibly empty.

* `--disable-nonlinear-arithmetic` (was `-noNLarith`) - reduce 
  Z3's knowledge of non-linear arithmetic (the
  operators `*`, `/`, and `%`). Enabling this option will typically
  require more manual work to complete proofs (by explicitly applying
  lemmas about non-linear operators), but will also result in more
  predictable behavior, since Z3 can sometimes get stuck down an
  unproductive path while attempting to prove things about those
  operators. (This option will perhaps be replaced by `-arith` in the
  future. For now, it takes precedence over `-arith`.)

  The behavior of `disable-nonlinear-arithmetic` can be turned on and off on a per-module basis 
  by placing the attribute [`{:disable-nonlinear-arithmetic}`](#sec-disable-nonlinear-arithmetic) after the module keyword.
  The attribute optionally takes the value `false` to enable nonlinear arithmetic.

* `--arithmetic-solver N` - select Z3's arithmetic solver for modules without an
  explicit [`{:z3ArithmeticSolver N}`](#sec-z3-arithmetic-solver) attribute.
  The default is 2; values from 0 through 6 are accepted. Solver 6 can help with
  some nonlinear arithmetic proofs, but changing solvers can change verification
  results and resource use. See [Z3's parameter reference](https://microsoft.github.io/z3guide/programming/Parameters/)
  for the meanings of the other values. In a project file, use
  `arithmetic-solver = 6` in the `[options]` section. A command-line value takes
  precedence over the project file; an explicit module attribute takes precedence
  over either. The selected value is emitted on each verification implementation,
  so it also takes precedence over `--solver-option O:smt.arith.solver=N` or the
  corresponding `--boogie /proverOpt:O:smt.arith.solver=N` option.

* Z3's int-blasting bit-vector solver, `smt.bv.solver=2`, is rejected. Z3 5.1.0 reports
  satisfiable queries of the shape Dafny emits for bit-vector subtraction as unsatisfiable
  with it, so Dafny would verify a false assertion
  ([issue 618](https://github.com/erniecohen/dafny/issues/618)). A solver option that selects it,
  whether given as `--solver-option`, as `--boogie /proverOpt:`, as the legacy `/proverOpt:` or
  in a project file, and in any spelling Z3 accepts (`O:SMT.BV.SOLVER=02`, `#x2`, `2.0`), is an
  error before verification starts; a value that is not a number is rejected too. The same holds for
  the arguments that a `C:` option adds to the solver's command line (`C:smt.bv.solver=2`), and for forms
  that Dafny does not read and that could select this solver: a file of solver commands
  (`C:commands.smt2`, `--boogie /proverPreamble:`), a `C:` argument with a quote or a backslash, and an
  `O:` or `LOGIC=` option whose text is more than one value. The other values,
  0 (the default) and 1, are accepted. The hidden `--legacy-allow-unsound-bv-solver`, kept for
  migration and comparison, accepts the option with a warning that the verification results
  are untrusted.

* `--integer-bitwise` - enable the compiler-owned ghost class
  `IntegerBitwiseModel` and its explicit one-step definition-unfold lemmas for
  powers, normalization, Boolean operations, shifts, rotations and population
  count. It also enables `&`, `|`, `^`, `!`, `<<` and `>>` on
  revealed integer newtypes annotated with `{:bitWidth N}`. The positive literal
  width is independent of native storage. Recognizable bounds must establish
  `0 <= value < 2^N`; every result must satisfy the entire newtype predicate.
  Binary operands have the same newtype, and shift counts satisfy `0 <= k <= N`.
  Disabled by default. These six operators compile to C# using native integer
  operators for native newtypes and BigInteger otherwise, and to Go, Java, JavaScript, Python and Rust using
  semantic-width integer operators. Go uses unsigned native intermediates or its
  arbitrary-precision Int runtime. Java uses unsigned long intermediates or
  BigInteger; Python uses arbitrary-precision integers. JavaScript uses exact BigInt
  intermediates and returns safe native Numbers or arbitrary-precision BigNumbers.
  Rust uses arbitrary-precision BigInt intermediates and requires
  `--enforce-determinism`, like its other compiled programs. Its default runtime
  supports all positive semantic widths, including unsigned 128-bit native storage;
  the optional `small-int` runtime retains its existing signed 128-bit value limit.
  C++ has the bounded support described below. The members `x.RotateLeft(k)` and `x.RotateRight(k)` return the
  same newtype after checking its entire predicate; their integer count must
  satisfy `0 <= k <= N`. Both endpoints return x. The query `x.bit(i)` returns
  bool, requires an integer index `0 <= i < N`, and does not require any
  intermediate value to satisfy the newtype predicate. These members compile
  to C#, Go, Java, JavaScript, Python and Rust at the declared semantic width, including when native storage is
  narrower. They are direct calls, not first-class function values. Their names
  are reserved on enabled width declarations; collisions with user members are
  errors. Opaque exports expose no such members. `x.PopCount()` takes no
  arguments and returns `nat`, independent of the receiver predicate. C# uses a
  native popcount intrinsic or counts 64-bit chunks of a BigInteger. Python
  counts the set binary digits without narrowing, including on Python 3.8. Java
  uses Long.bitCount or BigInteger.bitCount and returns an arbitrary-precision natural.
  Go, JavaScript and Rust repeatedly clear the lowest set digit and return an arbitrary-precision natural. Include
  the optional `IntegerBitwisePopulation.dfy` and call its checked `View(N,x as int)`
  lemma to establish the ordinary natural-result conversion and the upper bound
  N; its `AllOnes(N)` lemma proves the all-ones case. No range fact is assumed. Include
  the optional `IntegerBitwiseCompiler.dfy` companion for checked range and algebra
  contracts. `IntegerBitwiseNative.dfy` provides checked native conversion and
  Boolean bridges at widths 8, 16, 32 and 64, independently of additional axioms.
  `IntegerBitwiseNativeShifts.dfy` adds checked shift and modular-addition equations
  at those widths, including shift counts zero and the width.
  `IntegerBitwiseNativeViews.dfy` adds ghost little-endian `Bits` and `Word`
  conversions, checked inverses, equality, digit, Boolean and shift view lemmas
  at the same four widths. `Word` requires a sequence of exactly that width.

  `IntegerBitwiseNativeSignedShifts.dfy` adds checked executable arithmetic
  right shifts at those widths. `Right(x,k)` agrees with signed floor division
  by `P(k)` for `0 <= k <= N`, preserving the sign even at the width endpoint.

  `IntegerBitwiseNativeSubtraction.dfy` adds checked modular-subtraction equations
  at the same widths, including borrow and wraparound.
  `IntegerBitwiseNativeRotations.dfy` adds checked rotate-left/right bridges at
  those widths for natural counts `0 <= k <= N`, including identity at zero and N.
  These native bridges do not extend integer-newtype rotation syntax or justify
  using a carrier whose rotation width differs from the semantic width.

  C++ supports all ten operations on native integer newtypes at semantic widths
  1 through 64, including narrower native carriers. Wider widths and nonnative
  word storage are compilation errors. Counts must be integer constants or native
  integers (use `count as int` for rotation and bit-query members). Full-width
  shifts produce zero; rotations at zero or the width preserve the word, without
  undefined C++ shifts. `PopCount()` can be printed directly or explicitly converted
  to a native integer newtype; ordinary `int`/`nat` storage remains unsupported by
  the C++ backend. Use `--unicode-char:false`, as required by that backend.
  Set `integer-bitwise = true` in the project file's `[options]` section;
  an enabled `.doo` library requires enabled clients. Declarations in an off-built
  library cannot use this compiler interface merely because the client enables
  it. Ordinary declarations with the same spelling keep their own meaning,
  including local names and opened imports. This option is independent of
  `--additional-axioms`. See [the interface and model argument](../dev/integer-bitwise-references.md).

* `--additional-axioms` - enable the fork's additional verifier axioms. This
  shared option is disabled by default. It also enables the function-extensionality
  axiom described under `--function-extensionality-axiom` below; that option
  remains available independently. It currently supplies the bounded
  integer/bitvector round trip: for `0 <= a < 2^N`, `(a as bvN) as int == a`.
  It also lets the verifier unfold the functions that the constraint of a subset
  type or newtype over a number, `bool` or bitvector type calls, for a variable of
  the type, without an assertion that mentions the call.
  It does not relax conversion fit checks. Additional axioms can change proof
  costs and stability. Use `additional-axioms = true` in a project file's
  `[options]` section; `--additional-axioms=false` overrides that setting.
  This setting also applies to editor verification and is distinct from
  `--allow-axioms`, which controls warnings about assumptions in user code.
  It also exposes existing identities for concrete native integer literals used
  as function-call arguments in local verification assumptions, preserving those
  arguments and conversion checks. Shared function/type axioms are unchanged.
  The unchanged round-trip and shift-by-zero examples pass the pinned Z3 4.12.1
  and 5.1.0 gates in both resolver modes. Other proof costs remain solver-dependent.
  It also assumes that heap succession is reflexive at the previous heap of a
  two-state function used as a value, so that the value can be applied where that
  heap is the current one, and it instantiates the existing allocation axiom of a
  function that reads no heap and takes no references where the function is
  applied, so that the members of its result are known to be allocated.
  After an assign-such-that statement it also makes checked call permissions
  available for the selected values, so predicates in the constraint can unfold.
  Existing well-formedness, precondition and existence checks are preserved.
  When a function with a body overrides a trait function from another module, it
  also states the override axiom at the layer that calls use, so that a fact about
  the overriding function reaches the trait function without a cast to the trait.
  For a source lambda with a declared precondition, it also exposes the necessary
  direction of that precondition under the lambda's type, allocation and heap
  requirements. This applies to stored and returned lambda values.
  An application of a function stored in a field of type `A -> T` of an inductive
  datatype value, or of type `A --> T` where its precondition holds, is also
  strictly below that value in the termination order.
  A lambda's value is tagged with its parameter types, and two ghost functions
  marked `{:functionDomain "restrict"}` and `{:functionDomain "exactDom"}`, of
  signatures `Restrict<A1, ..., An, B>(f: (A1, ..., An) -> B): (A1, ..., An) -> B`
  and `ExactDom<A1, ..., An, B>(f: (A1, ..., An) -> B): bool`, give the restriction
  to that product domain and whether it is exactly the value's domain, including
  nullary functions. Products of `int`, `real`, `bool` and `ORDINAL` are exact.
  `Restrict` may have the checked eta-expansion body
  `(x1: A1, ..., xn: An) => f(x1, ..., xn)`. An annotated ghost predicate
  `{:functionDomain "equal"} Equal<A1, ..., An, B>(f: (A1, ..., An) -> B,
  g: (A1, ..., An) -> B)` must have the checked body `f == g`; its application
  supplies an explicit extensionality instance when both domains are exact and
  the values agree pointwise. These annotations require static declarations
  without other specifications. The opt-in source library `Std.FunctionDomains`
  supplies checked explicit-call lemmas and wrappers for arities zero through
  four; see its [usage guide](../../Source/DafnyStandardLibraries/function-domains/README.md).
  A static body-less ghost predicate annotated `{:functionDomain "pointwise"}`,
  with the same type parameters and two total-arrow arguments as `Equal`, defines
  agreement over every correctly typed argument tuple, including unallocated
  references. It takes no other specification and has no current-heap parameter.
  Unlike an ordinary `forall` over a reference-containing type, it does not
  implicitly restrict the domain to allocated values. The companion source
  `Pointwise.dfy` supplies `Std.FunctionPointwise.Arity1` through `Arity4`, with
  this predicate and checked explicit-call extensionality lemmas whose domain
  type parameters need no `(!new)` characteristic. Partial and heap-reading
  arrows are excluded.
  The source library `Partial.dfy` supplies `Std.PartialFunctionDomains.Arity0`
  through `Arity4` for `-->` values, with full-domain `Pointwise`, `ExactDom`,
  checked `Extensionality`, and precondition-preserving `Restrict` and
  `Restriction` helpers. The `partialRestrict` intrinsic requires the checked
  body `(x1: A1, ..., xn: An) requires f.requires(x1, ..., xn) => f(x1, ..., xn)`
  and matching generic partial-arrow input/result types, with no other
  specification. It gives the requested product domain, equal preconditions
  there, and equal defined results. Restriction is the identity exactly when
  the original domain was exact. All partial intrinsics remain opt-in.
  See [the soundness, trigger and solver-limit note](../dev/additional-axioms.md).

* `--function-extensionality-axiom` - give function values domain tags, as
  `--additional-axioms` does, and make two heap-independent functions (`->` or `-->`) of the same arity and
  exact domain equal when their preconditions agree everywhere on the domain
  and their results agree wherever defined, at each equality between them,
  including nullary functions. Products of `int`, `real`, `bool` and
  `ORDINAL` have exact domains; for other types the functions must have been
  built with that exact domain. `Restrict`, `ExactDom` and explicit-call
  extensionality support every arity. Also enabled by `--additional-axioms`.
  Disabled by default. It can change proof costs. See
  [the soundness note](../dev/additional-axioms.md).

* `--heap-free-lambda-facts` - check a lambda without a reads clause, whose
  body and precondition observe neither the heap nor allocation, in every heap and without
  assuming its parameters allocated, and let the calls in its body unfold
  wherever it is applied: for example when the lambda is checked against an
  arrow type whose result is a subset type, or applied to a parameter that is a
  function. Quantifiers and set/map comprehensions in the body or precondition
  may bind types that cannot contain references, including integer indices
  into a sequence of references
  and type parameters declared `(!new)`. Their ranges, bodies and attributes
  must also pass the heap/allocation check. Reference-containing
  binders and nested lambdas retain their existing treatment. Map keys are
  checked along with the range and value expression. Finite and infinite
  comprehensions keep their existing finiteness, definedness and key-collision
  obligations. Recognized bounds must preserve the original bound type or scalar kind; unknown and
  expression-only bounds keep the conservative treatment even if a generic
  instantiation uses a type without references.
  With `--additional-axioms`, a separate bounded rule also checks supported
  field-reading lambdas in an arbitrary translated heap, without assuming
  goodness, succession or argument allocation. It supports plain `int`, `real`
  and `bool` fields and unrefined positive-width bitvector fields, reads frames
  given by references, finite sets, reference sequences or finite reference multisets,
  and heap-independent static calls with reference-free
  source signatures and actual arguments. Ordinary inductive datatype
  constructors (including tuples), destructors and constructor queries may occur
  in the reads expressions, precondition and body when their children also
  qualify. Constructor arguments keep their subset checks; partial destructors
  still require the appropriate constructor. Defaulted constructors,
  codatatypes and datatypes with member invariants retain their old treatment.
  Map and imap `.Keys`, `.Values` and `.Items` projections are supported when
  their receiver expressions pass the same checks. Map keys or values containing
  references or type parameters do not require allocation premises. Finite
  reference-valued projections can also supply a reads frame; infinite and
  function-valued frames retain their existing treatment.
  Built-in array lengths (`Length` and `Length0`, `Length1`, etc.) are supported
  when their receiver expressions pass the same checks. The element type may
  contain references or type parameters; querying a dimension does not read an
  element or require allocation in that arbitrary heap. Receiver non-nullness
  and index bounds still have to be checked, including in preconditions and
  reads frames. Array element reads retain their existing treatment.
  The checked facts can establish the
  full `Std.HeapFunctionDomains.Pointwise` premise. Exact lets in a supported
  field-reading lambda's body, precondition or reads frame check their bound
  values, subset constraints, patterns and body in that same arbitrary heap.
  Every child expression and attribute must also be supported; let-such-that
  retains its existing guards. Refined fields, previous
  heaps, allocation observations, unsupported binders and higher-order
  or reference-bearing calls retain their old guards in this field-reading rule.
  Disabled by default; `heap-free-lambda-facts = true` in a project
  file's `[options]` section. It has its own option, not `--additional-axioms`,
  because it can change proof costs. See
  [the soundness note](../dev/additional-axioms.md).

  In the field-reading rule, immutable sequence, finite/infinite map and multiset
  updates are supported when their collection, index/key and replacement/count
  expressions also qualify. Existing index bounds, subset constraints and
  nonnegative multiplicity checks remain required in the same arbitrary heap.
  These operations add no support for infinite or function-valued reads frames.

* `--inlined-body-call-permissions` - when a call to a function with a body
  is checked by inlining the body conjunct by conjunct (for example a
  precondition `t.P(n)` where `P` is `a.P(n) && b.P(n)`), give each conjunct
  the call permissions of the body at its own fuel layer, so that a later
  conjunct no longer depends on unrelated terms unfolding an earlier one. It
  adds no fact beyond the function's definition axiom. Disabled by default;
  `inlined-body-call-permissions = true` in a project file's `[options]`
  section. It has its own option, not `--additional-axioms`, because it
  changes proof costs. See
  [the soundness note](../dev/additional-axioms.md#call-permissions-of-the-checked-conjuncts-of-an-inlined-body-198).

* `--detect-witness-matching-loops` - in the matching-loop detection of
  automatically selected triggers, treat a variable bound by a nested
  existential as a new term, since each instance of the enclosing quantifier
  yields a fresh witness for it. For example,
  `forall q | q in s :: exists p :: p in s && q < p` is reported as a matching
  loop: the witness `p` of the instance at `q` matches the trigger `q in s`
  again. Without the option, `p in s` counts as a harmless renaming of the
  trigger. A variable counts when its quantifier is an existential in positive
  position, or a universal in negative position, in the enclosing quantifier's
  body, or where the position is mixed. A trigger that does not loop is
  preferred where one exists. Disabled by default;
  `detect-witness-matching-loops = true` in a project file's `[options]`
  section.

* `--iterator-body-triggers` - prepare the body of an iterator for the
  verifier in the way the body of a method is prepared: split the quantifiers
  in it, select triggers for them, and describe the effect of an aggregate
  assignment such as `forall i | 0 <= i < a.Length { a[i] := i; }` by the
  location that is assigned. Without the option, an assertion about `a[2]`
  after this statement fails in an iterator, though it verifies in a method.
  The specification of an iterator is not affected: it is always prepared
  this way. With the option, Dafny also warns about a quantifier in the body
  for which it finds no trigger. Disabled by default;
  `iterator-body-triggers = true` in a project file's `[options]` section. It
  can change proof costs, and a proof in an iterator can fail that verified
  without it.

* `--statement-expression-conclusions` - in the condition of an `assert`
  statement, use the conclusion of a statement expression `S; E` (the
  condition of an `assert`, `assume` or `expect` statement, the result of a
  `calc`, the conclusion of an `assert ... by`) as a fact for `E` also when
  `S; E` occurs under quantifiers and logical connectives. Without it, only a
  statement expression at the top of the condition (or of one of its
  conjuncts) gets the fact, so that, for example,
  `assert forall n: nat :: assume false; false` fails. The statement is still
  checked as before; the fact holds wherever `E` is evaluated because the
  well-formedness check of the condition, just before, establishes it there.
  Postconditions, invariants and preconditions are not affected, and neither
  are statement expressions inside `old`, `unchanged`, `fresh`, lambdas, set
  and map comprehensions, let-such-that expressions and binding-guard
  if-then-else expressions. Disabled by default;
  `statement-expression-conclusions = true` in a project file's `[options]`
  section. It can change proof costs.

* `--quantified-check-call-facts` - when a method postcondition or the
  condition of an `assert` statement is a universal quantifier, check its body
  under the call facts (`f#canCall`) of the functions the body calls, which
  the verifier assumes, as a separate quantifier, just before the check. A
  function's definition axiom is guarded by its call fact, so without the
  option the definition can be lost where the solver simplifies the checked
  body until no trigger term of that separate quantifier remains: for
  example, `ensures forall i | 0 <= i < |l| :: abs(l[i] - l[i]) <= d` fails,
  since `l[i] - l[i]` becomes `0.0` and `abs(0.0)` stays uninterpreted. The
  quantifier assumed after the check is the original one, so the option adds
  no assumption. Loop invariants, function postconditions, quantifiers proved
  by induction and quantifiers that Dafny splits by trigger are not affected.
  Disabled by default; `quantified-check-call-facts = true` in a project
  file's `[options]` section. It can change proof costs.

* `--trait-rank-decreases` - in `decreases` clauses, order the values of a
  trait that is not a reference type (one that does not extend `object`) by
  structural rank, together with inductive datatypes and sequences. A
  datatype that extends such a trait can then call a trait member on one of
  its trait-typed fields: `decreases this` of the datatype is compared with
  `decreases this` of the trait member, and two values of the trait can be
  compared with each other. That a trait-typed field of an inductive datatype
  value is below that value is an axiom of `--additional-axioms`, so most
  programs need both options. Trait members without a `decreases` clause
  still get no inferred `decreases this`; write it. No effect with
  `--legacy-decreases-order`. Disabled by default;
  `trait-rank-decreases = true` in a project file's `[options]` section. See
  [the design note](../dev/design/317-datatype-trait-decreases.md).

* `--manual-lemma-induction` - disables automatic inducntion for lemmas

* `--isolate-assertions` - verify assertions individually
* `--datatype-subset-conversions` - allow explicit conversions to subsets of
  inductive datatypes with the legacy type system. The source must be
  assignment-compatible and the destination constraints must verify. Disabled by
  default; use `datatype-subset-conversions = true` in a project file's `[options]`.
* `--consistent-obligation-checks` - prepare and check matching implicit obligations once using the existing local assertion machinery and fuel rules (experimental, disabled by default; also a project-file option).

When a visible newtype constraint is checked on a boxed value, this lowering
checks membership in its base type before checking the constraint on the unboxed
value. The hidden `--legacy-boxed-newtype-obligations` switch restores the old
lowering, which omitted boxed base membership and could produce a type error
for trait receivers in constraints or member invariants. It is for comparison
and migration only.

With `--general-traits=full`, a value of a newtype that extends a trait keeps its
newtype when it is used as a value of the trait or of a type parameter, as in
compiled code. So `5 as MyInt as Tr` and `5 as YourInt as Tr` are different values,
and only the first one can be converted back to `MyInt`. The hidden
`--legacy-newtype-trait-boxes` switch restores the old translation, which
identified these values. It could prove `false` if the newtypes override a member
differently, and could verify a program that divides by zero after it tests
such values with `is`. It is for comparison and migration only.

Native-result map read-over-write axioms require canonical stored payloads in
the arguments type encoding. The hidden `--legacy-noncanonical-map-payloads`
switch restores the previous inconsistent axiom for comparison and migration
only, and is not suitable for trusted verification.

The character representation axioms use character membership as a guard in both
`--unicode-char` modes. The hidden `--legacy-unguarded-char` switch restores the
previous unguarded axioms and character refinement translation for comparison
and migration only. Those axioms are inconsistent under the arguments type
encoding; the switch is not suitable for trusted verification.

* `--extract-counterexample` - if verification fails, report a potential
  counterexample as a set of assumptions that can be inserted into the code.
  Note that Danfy cannot guarantee that the counterexample
  it reports provably violates the assertion or that the assumptions are not
  mutually inconsistent (see [^smt-encoding]), so this output should be inspected manually and treated as a hint.

Controlling the proof engine:

* `--cores:<n>` - sets the number or percent of the available cores to be used for verification
* `--verification-time-limit <seconds>` - imposes a time limit on each verification attempt
* `--verification-error-limit <number>` - limits the number of verification errors reported (0 is no limit)
* `--resource-limit` - states a resource limit (to be used by the backend solver)

Legacy options:

* `-dafnyVerify:<n>` [discouraged] - turn verification of the program on or off. The
  value of `<n>` can be any of the following.

  * `0` - stop after type checking.

  * `1` - continue on to verification and compilation.


* `-separateModuleOutput` - output verification results for each module
  separately, rather than aggregating them after they are all finished.

* `-mimicVerificationOf:<dafny version>` - let `dafny` attempt to mimic
  the verification behavior of a previous version of `dafny`. This can be
  useful during migration to a newer version of `dafny` when a Dafny
  program has proofs, such as methods or lemmas, that are highly variable in
  the sense that their verification may become slower or fail altogether
  after logically irrelevant changes are made in the verification input.

  Accepted versions are: `3.3`. Note that falling back on the behavior
  of version 3.3 turns off features that prevent certain classes of
  verification variability.

* `-noCheating:<n>` - control whether certain assumptions are allowed.
  The value of `<n>` can be one of the following.

  * `0` (default) - allow `assume` statements and free invariants.

  * `1` - treat all assumptions as `assert` statements, and drop free
    invariants.

* `-induction:<n>` - control the behavior of induction. The value of
  `<n>` can be one of the following.

  * `0` - never do induction, not even when attributes request it.

  * `1` - apply induction only when attributes request it.

  * `2` - apply induction as requested (by attributes) and also for
    heuristically chosen quantifiers.

  * `3` - apply induction as requested, and for heuristically chosen
    quantifiers and lemmas.

  * `4` (default) - apply induction as requested, and for all lemmas.

* `-inductionHeuristic:<n>` - control the heuristics used for induction.
  The value of `<n>` can be one of the following.

  * `0` - use the least discriminating induction heuristic (that is,
    lean toward applying induction more often).

  * `1`, `2`, `3`, `4`, `5` - use an intermediate heuristic, ordered as
    follows as far as how discriminating they are: 0 < 1 < 2 < (3,4) < 5
    < 6.

  * `6` (default) - use the most discriminating induction heuristic.

* `-allocated:<n>` - specify defaults for where Dafny should assert and
  assume `allocated(x)` for various parameters `x`, local variables `x`,
  bound variables `x`, etc. Lower `<n>` may require more manual
  `allocated(x)` annotations and thus may be more difficult to use. The
  value of `<n>` can be one of the following.

  * `0` - never assume or assert `allocated(x)` by default.

  * `1` - assume `allocated(x)` only for non-ghost variables and fields.
    (These assumptions are free, since non-ghost variables always
    contain allocated values at run-time.) This option may speed up
    verification relative to `-allocated:2`.

  * `2` - assert/assume `allocated(x)` on all variables, even bound
    variables in quantifiers. This option is the easiest to use for code
    that uses the heap heavily.

  * `3` - (default) make frugal use of heap parameters.

  * `4` - like `3` but add `allocated` antecedents when ranges don't imply
    allocatedness.

  Warning: this option should be chosen consistently across an entire
  project; it would be unsound to use different defaults for different
  files or modules within a project. Furthermore, modes `-allocated:0` and
  `-allocated:1` let functions depend on the allocation state, which is
  not sound in general.

* `-noAutoReq` - ignore `autoReq` attributes, and therefore do not
  automatically generate `requires` clauses.

* `-autoReqPrint:<file>` - print the requires clauses that were
  automatically generated by `autoReq` to the given `<file>`.

* `-arith:<n>` - control how arithmetic is modeled during verification.
  This is an experimental switch, and its options may change. The value
  of `<n>` can be one of the following.

  * `0` - use Boogie/Z3 built-ins for all arithmetic operations.

  * `1` (default) - like `0`, but introduce symbolic synonyms for `*`,
    `/`, and `%`, and allow these operators to be used in triggers.

  * `2` - like `1`, but also introduce symbolic synonyms for `+` and
    `-`.

  * `3` - turn off non-linear arithmetic in the SMT solver. Still use
    Boogie/Z3 built-in symbols for all arithmetic operations.

  * `4` - like `3`, but introduce symbolic synonyms for `*`, `/`, and `%`,
    and allow these operators to be used in triggers.

  * `5` - like `4`, but also introduce symbolic synonyms for `+` and
    `-`.

  * `6` - like `5`, and introduce axioms that distribute `+` over `*`.

  * `7` - like `6`, and introduce facts about the associativity of
    literal arguments over `*`.

  * `8` - like `7`, and introduce axioms for the connection between `*`,
    `/`, and `%`.

  * `9` - like `8`, and introduce axioms for sign of multiplication.

  * `10` - like `9`, and introduce axioms for commutativity and
    associativity of `*`.

* `-autoTriggers:<n>` - control automatic generation of `{:trigger}`
  annotations. See [triggers](#sec-trigger). The value of `<n>` can be one
  of the following.

  * `0` - do not generate `{:trigger}` annotations for user-level
    quantifiers.

  * `1` (default) - add a `{:trigger}` annotation to each user-level
    quantifier. Existing annotations are preserved.

* `-rewriteFocalPredicates:<n>` - control rewriting of predicates in the
  body of prefix lemmas. See [the section about nicer extreme proofs](#sec-nicer-proofs-of-extremes).
  The value of `<n>` can be one of the following.

  * `0` - don't rewrite predicates in the body of prefix lemmas.

  * `1` (default) - in the body of prefix lemmas, rewrite any use of a
    focal predicate `P` to `P#[_k-1]`.

### 13.9.8. Controlling compilation {#sec-controlling-compilation}

These options control what code gets compiled, what target language is
used, how compilation proceeds, and whether the compiled program is
immediately executed.

* `--target:<s>` or `-t:<s>` (was `-compileTarget:<s>`) - set the target programming language for the
  compiler. The value of `<s>` can be one of the following.

   * `cs` - C\# . Produces a .dll file that can be run using `dotnet`.
      For example, `dafny Hello.dfy` will produce `Hello.dll` and `Hello.runtimeconfig.json`.
      The dll can be run using `dotnet Hello.dll`.

   * `go` - Go. The default output of `dafny Hello.dfy -compileTarget:go` is
      in the `Hello-go` folder. It is run using
      ``GOPATH=`pwd`/Hello-go/ GO111MODULE=auto go run Hello-go/src/Hello.go``

   * `js` - Javascript. The default output of `dafny Hello.dfy -compileTarget:js` is
      the file `Hello.js`, which can be run using `node Hello.js`. (You must have 
      `bignumber.js` installed.)

   * `java` - Java. The default output of `dafny Hello.dfy -compileTarget:java` is
      in the `Hello-java` folder. The compiled program can be run using
      `java -cp Hello-java:Hello-java/DafnyRuntime.jar Hello`.

   * `py` - Python. The default output of `dafny Hello.dfy -compileTarget:py` is
      in the `Hello-py` folder. The compiled program can be run using
      `python Hello-py/Hello.py`, where `python` is Python version 3.

   * `cpp` - C++. The default output of `dafny Hello.dfy -compileTarget:cpp` is
      `Hello.exe` and other files written to the current folder. The compiled
      program can be run using `./Hello.exe`.

* `--input <file>` - designates files to be include in the compilation in addition to the main file in
  `dafny run`; these may be non-.dfy files; this option may be specified more than once

* `--output:<file>` or `-o:<file>` (was `-out:<file>`) - set the name to use for compiled code files.

By default, `dafny` reuses the name of the Dafny file being compiled.
Compilers that generate a single file use the file name as-is (e.g. the
C# backend will generate `<file>.dll` and optionally `<file>.cs` with
`-spillTargetCode`). Compilers that generate multiple files use the file
name as a directory name (e.g. the Java backend will generate files in
directory `<file>-java/`). Any file extension is ignored, so
`-out:<file>` is the same as `-out:<file>.<ext>` if `<file>` contains no
periods.

* `--include-runtime` - include the runtime library for the target language in
  the generated artifacts. This is true by default for build and run, 
  but false by default for translate. The legacy option `-useRuntimeLib` had the 
  opposite effect: when enabled, the compiled assembly referred to
  the pre-built `DafnyRuntime.dll` in the
  compiled assembly rather than including `DafnyRuntime.cs` in the build
  process. 


Legacy options:

* `-compile:<n>` -  [obsolete - use `dafny build` or `dafny run`] control whether compilation 
   happens. The value of
  `<n>` can be one of the following. Note that if the program is 
   compiled, it will be compiled to the target language determined by
   the `-compileTarget` option, which is C\# by default.

   * `0` - do not compile the program

   * `1` (default) - upon successful verification, compile the program
     to the target language.

   * `2` - always compile, regardless of verification success.

   * `3` - if verification is successful, compile the program (like
     option `1`), and then if there is a `Main` method, attempt to run the
     program.

   * `4` - always compile (like option `2`), and then if there is a
     `Main` method, attempt to run the program.

* `-spillTargetCode:<n>` - [obsolete - use `dafny translate`) control whether to write out compiled code in
  the target language (instead of just holding it in internal temporary
  memory). The value of `<n>` can be one of the following.

   * `0` (default) - don't make any extra effort to write the textual
     target program (but still compile it, if `-compile` indicates to do
     so).

   * `1` - write it out to the target language, if it is being compiled.

   * `2` - write the compiled program if it passes verification,
     regardless of the `-compile` setting.

   * `3` - write the compiled program regardless of verification success
     and the `-compile` setting.

Note that some compiler targets may (always or in some situations) write
out the textual target program as part of compilation, in which case
`-spillTargetCode:0` behaves the same way as `-spillTargetCode:1`.

* `-Main:<name>` - specify the (fully-qualified) name of the method to
  use as the executable entry point. The default is the method with the
  `{:main}` attribute, or else the method named `Main`.

* `-compileVerbose:<n>` - control whether to write out compilation
  progress information. The value of `<n>` can be one of the following.

  * `0` - do not print any information (silent mode)

  * `1` (default) - print information such as the files being created by
    the compiler

* `-coverage:<file>` - emit branch-coverage calls and outputs into
  `<file>`, including a legend that gives a description of each
  source-location identifier used in the branch-coverage calls. (Use `-`
  as `<file>` to print to the console.)

* `-optimize` - produce optimized C# code by passing the `/optimize`
  flag to the `csc` executable.

* `-optimizeResolution:<n>` - control optimization of method target
  resolution. The value of `<n>` can be one of the following.

  * `0` - resolve and translate all methods.

  * `1` - translate methods only in the call graph of the current
    verification target.

  * `2` (default) - as in `1`, but resolve only methods that are defined
    in the current verification target file, not in included files.


* `-testContracts:<mode>` - test certain function and method contracts
  at runtime. This works by generating a wrapper for each function or
  method to be tested that includes a sequence of `expect` statements
  for each requires clause, a call to the original, and sequence of
  `expect` statements for each `ensures` clause. This is particularly
  useful for code marked with the `{:extern}` attribute and implemented
  in the target language instead of Dafny. Having runtime checks of the
  contracts on such code makes it possible to gather evidence that the
  target-language code satisfies the assumptions made of it during Dafny
  verification through mechanisms ranging from manual tests through
  fuzzing to full verification. For the latter two use cases, having
  checks for `requires` clauses can be helpful, even if the Dafny
  calling code will never violate them.

  The `<mode>` parameter can currently be one of the following.

  * `Externs` - insert dynamic checks when calling any function or
    method marked with the `{:extern}` attribute, wherever the call
    occurs.

  * `TestedExterns` - insert dynamic checks when calling any function or
    method marked with the `{:extern}` attribute directly from a
    function or method marked with the `{:test}` attribute.

### 13.9.9. Controlling Boogie {#sec-controlling-boogie}

Dafny builds on top of Boogie, a general-purpose intermediate language
for verification. Options supported by Boogie on its own are also
supported by Dafny. Some of the Boogie options most relevant to Dafny
users include the following. We use the term "procedure" below to refer
to a Dafny function, lemma, method, or predicate, following Boogie
terminology.

* `--solver-path` - specifies a custom SMT solver to use

* `--solver-plugin` - specifies a plugin to use as the SMT solver, instead of an external pdafny translaterocess

* `--boogie` - arguments to send to boogie

Legacy options:

* `-proc:<name>` - verify only the procedure named `<name>`. The name
  can include `*` to indicate arbitrary sequences of characters.

* `-trace` - print extra information during verification, including
  timing, resource use, and outcome for each procedure incrementally, as
  verification finishes.

* `-randomSeed:<n>` - turn on randomization of the input that Boogie
  passes to the SMT solver and turn on randomization in the SMT solver
  itself.

  Certain Boogie inputs cause proof variability in the sense that changes to the
  input that preserve its meaning may cause the output to change. The
  `-randomSeed` option simulates meaning-preserving changes to the
  input without requiring the user to actually make those changes.

  The `-randomSeed` option is implemented by renaming variables and
  reordering declarations in the input, and by setting
  solver options that have similar effects.

* `-randomSeedIterations:<n>` - attempt to prove each VC `<n>` times
  with `<n>` random seeds. If `-randomSeed` has been provided, each
  proof attempt will use a new random seed derived from this original
  seed. If not, it will implicitly use `-randomSeed:0` to ensure a
  difference between iterations. This option can be very useful for
  identifying input programs for which verification is highly variable. If the
  verification times or solver resource counts associated with each
  proof attempt vary widely for a given procedure, small changes to that
  procedure might be more likely to cause proofs to fail in the future.

* `-vcsSplitOnEveryAssert` - prove each (explicit or implicit) assertion
  in each procedure separately. See also the attribute
  [`{:isolate_assertions}`](#sec-isolate_assertions) for
  restricting this option on specific procedures. By default, Boogie
  attempts to prove that every assertion in a given procedure holds all
  at once, in a single query to an SMT solver. This usually performs
  well, but sometimes causes the solver to take longer. If a proof that
  you believe should succeed is timing out, using this option can
  sometimes help.

* `-timeLimit:<n>` - spend at most `<n>` seconds attempting to prove any
  single SMT query. This setting can also be set per method using the
  attribute [`{:timeLimit n}`](#sec-time-limit).

* `-rlimit:<n>` - set the maximum solver resource count to use while
  proving a single SMT query. This can be a more deterministic approach
  than setting a time limit. To choose an appropriate value, please
  refer to the documentation of the attribute [`{:rlimit}`](#sec-rlimit)
  that can be applied per procedure.

* `-print:<file>` - print the translation of the Dafny file to a Boogie file.

If you have Boogie installed locally, you can run the printed Boogie file with the following script:

```bash
DOTNET=$(which dotnet)

BOOGIE_ROOT="path/to/boogie/Source"
BOOGIE="$BOOGIE_ROOT/BoogieDriver/bin/Debug/net8.0/BoogieDriver.dll"

if [[ ! -x "$DOTNET" ]]; then
    echo "Error: Dafny requires .NET Core to run on non-Windows systems."
    exit 1
fi

#Uncomment if you prefer to use the executable instead of the DLL
#BOOGIE=$(which boogie)

BOOGIE_OPTIONS="/infer:j"
PROVER_OPTIONS="\
  /proverOpt:O:auto_config=false \
  /proverOpt:O:type_check=true \
  /proverOpt:O:smt.case_split=3 \
  /proverOpt:O:smt.qi.eager_threshold=100 \
  /proverOpt:O:smt.delay_units=true \
  /proverOpt:O:smt.arith.solver=2 \
  /proverOpt:O:smt.refine_inj_axioms=false \
  "

"$DOTNET" "$BOOGIE" $BOOGIE_OPTIONS $PROVER_OPTIONS "$@"
#Uncomment if you want to use the executable instead of the DLL
#"$BOOGIE" $BOOGIE_OPTIONS $PROVER_OPTIONS "$@"
```

### 13.9.10. Controlling the prover {#sec-controlling-prover}

Much of controlling the prover is accomplished by controlling 
verification condition generation ([25.9.7](#sec-controlling-verification)) or Boogie 
([Section 13.9.9](#sec-controlling-boogie)). 
The following options are also commonly used:

* `--verification-error-limit:<n>` - limits the number of verification errors reported per procedure.
  Default is 5; 0 means as many as possible; a small positive number runs faster
  but a large positive number reports more errors per run

* `--verification-time-limit:<n>` (was `-timeLimit:<n>`) - limits 
  the number of seconds spent trying to verify each assertion batch.


### 13.9.11. Controlling test generation {#sec-controlling-test-gen}

Dafny is capable of generating unit (runtime) tests. It does so by asking the prover to solve
for values of inputs to a method that cause the program to execute specific blocks or paths.
A detailed description of how to do this is given in
[a separate document](https://github.com/dafny-lang/dafny/blob/master/Source/DafnyTestGeneration/README.md).


### Experimental source operator option

`--user-defined-operators` is disabled by default and requires
`--type-system-refresh`. It is listed by `dafny verify --help-internal` and enables the initial
[user-defined function operator milestone](#sec-user-defined-operators).
A project can select it in `dfyconfig.toml`:

```toml
[options]
user-defined-operators = true
type-system-refresh = true
```

An explicit command-line `--user-defined-operators:false` overrides that setting.
The option is not allowed in a module's `{:options}` attribute.

This milestone is source-only: feature-on `.doo` input/output, trusted
`--library` inputs, compiled standard-library reuse, precompiled modules and
explicit translation-record input/output are rejected. Supply fully checked
source normally instead. Complete-source compilation and execution remain
available and do not emit automatic `.dtr` records. With the option off, existing
library and record behavior is unchanged.
