# Install and run the experimental B3 backend

Verify the release zip against its published `SHA256SUMS` and unpack it. Keep
the `dafny/` directory together. With the installed executable, run

```sh
./dafny/dafny verify --verification-backend b3 program.dfy
```

| Release zip | B3 worker and runtime | Bundled solver | Release check |
| --- | --- | --- | --- |
| `osx-arm64` | ARM64 Mach-O apphost and self-contained .NET 10 | Z3 5.1.0 ARM64 for macOS 13.3 or later | Offline verification from an unpacked zip |
| `linux-x64` | x86-64 ELF apphost and self-contained .NET 10 | Z3 5.1.0 x86-64 for glibc 2.39 | Cross-publish and zip inspection. Execution qualification requires Linux. |

The Linux solver links to the system libc, libm, libstdc++ and libgcc_s.

The original release layout carried neither the worker nor a solver on either
platform. Selecting B3 required an explicit worker. The release now adds
`dafny/b3/` with `DafnyB3.Worker`, its managed assemblies, dependency and runtime
configuration files, a private .NET runtime, `z3`, and the B3 and Z3 licenses.
The worker and CLI come from the same release checkout. The worker compiles
the [vendored B3 snapshot](../../../ThirdParty/B3/UPSTREAM.json), and the build
checks the Z3 archive against the [platform SHA-256 pin](../../../.github/review/setup-z3.sh).
The installed product needs no source checkout, separate .NET installation,
NuGet restore, or network access to verify with the bundled tools.

## Worker and solver lookup

With B3 selected, Dafny uses `b3/DafnyB3.Worker` relative to the running
Dafny installation. `--b3-worker <path>` can select a different executable
or a worker DLL. DLL workers need a compatible `dotnet` host.

`--b3-solver` takes precedence over `--solver-path`. Without either override, the
default worker uses `b3/z3` relative to the installation. An explicitly selected
worker instead uses ordinary solver discovery (Dafny's `z3/bin` directory, then
`PATH`). A missing explicit path produces an error. A missing bundled worker
or solver produces an error that names the missing path. An unlaunchable worker
or mismatched protocol produces a B3 verification error. These failures return
nonzero and never switch the run to Boogie.

The bundle is used only with the experimental B3 selection. Default Boogie
verification continues to use its existing solver search. B3 support for source
constructs and options remains limited to the [backend](backend.md) and
[option inventory](options.md). The install check exercises a small arithmetic
proof and a failing assertion.

## Building and checking the package

The [release workflow](../../../.github/workflows/review.yml) publishes the
worker separately with deterministic C# compilation, the release revision and
mapped checkout paths. The macOS release verifier translates the B3 snapshot
for both targets. It emits relative command arguments and basename-only halt
locations so the worker assembly is independent of the checkout location.
Packaging removes debug symbols and adds the matching solver
before creating the zip. For byte comparisons fix the release revision, RID,
SDK and runtime pack versions, and restored package contents. The release SDK
selector can pick up a newer SDK patch. This can change the worker assemblies
and their dependency metadata, and changes to the runtime and apphost packs
can change the native host and runtime files. Zip entry timestamps and
compression can vary independently of the extracted worker bytes.

Run `python3 Scripts/check-b3-install.py <release.zip>` as a regular user on the
archive's target platform. The check unpacks and runs the archive under a
network-denying macOS sandbox or a Linux user and network namespace
(`unshare`, with user namespaces enabled). It uses a fresh home and empty NuGet
and .NET CLI caches, with only the test's control executables on `PATH`.

The check proves a method from an install path containing spaces and Unicode.
It verifies sources with spaces and Unicode in their own paths and repeats the
proof after making the entire install tree read-only. It also requires a clear
diagnostic and a nonzero exit for a false assertion, missing worker or solver,
an unlaunchable executable, a damaged worker, and a protocol mismatch. The
protocol control relays a real proof response through the same executable with
both the matching and mismatched version. The solver controls use a working
Z3 on `PATH` to test how explicit overrides and native solver discovery differ
from the bundled B3 lookup.

The macOS release workflow also runs this command immediately after publishing
the worker. Run it from the original release checkout using the same SDK,
revision, solver and release translator as the first publish.

```sh
python3 .github/review/check-b3-worker-repro.py osx-arm64 out/dafny \
  "$revision" "$solver" out/dafny/dafny
```

The check rebuilds from `HEAD` in a clean detached worktree. It compares the
relative file names, SHA-256 digests and permissions of the two `b3/` payloads.
It lists every added, missing or differing file and fails if any differ. ZIP
timestamps, compression and files outside `b3/` are outside this comparison.
