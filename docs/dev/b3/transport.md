# Experimental B3 transport v1

This is a transport milestone of [P2](https://github.com/erniecohen/dafny/issues/119),
stacked on [PR 539](https://github.com/erniecohen/dafny/pull/539). It supplies no B3
source, solver integration or alternative Dafny backend. Ordinary Dafny execution
does not reference these assemblies. The executable must be invoked explicitly:

```sh
dotnet build Source/DafnyB3.Worker -p:NuGetAudit=false
dotnet Source/DafnyB3.Worker/bin/Debug/net10.0/DafnyB3.Worker.dll --protocol-v1
```

The worker reads one request and stdin EOF. It emits an `Unsupported` result for
each obligation, followed by an `Unsupported` completion, and exits 1. Invalid
arguments exit 2; malformed/missing/additional input or I/O failure exits 2 with
a fixed diagnostic. There is deliberately no successful proving implementation.
Neither parsing a request nor traversing its manifest is verification.

## Envelope and limits

`DafnyB3.Protocol` has only framework dependencies; it references neither Dafny,
Boogie nor B3. It defines manifest envelopes independently of a normalized IR.
The normalization schema and checked payload remain future work with P1/P3.
Protocol version 1 is an envelope contract, not a claim to freeze that future IR.

Each frame is a UTF-8 JSON object terminated by LF, at most 16 MiB (16,777,216
bytes) excluding LF, in either direction. The limit was 65,536 bytes until
[P4](https://github.com/erniecohen/dafny/issues/121) raised it, because a lowered
Dafny obligation carries the prelude axioms relevant to it. A writer checks a
frame's size before writing any of it; a reader checks the bound before it appends
each byte, so it never buffers more than the limit. An oversize frame fails the
exchange; it is never truncated or split. Invalid encoding, partial frames, duplicate/unknown properties, missing
constructor fields, unknown enum values and numeric enum encodings are errors.
Property names and string outcomes are case sensitive. EOF is legal only between
frames and never substitutes for completion.

The request has `Version` (1), `RequestId`, `UnitId` and `Obligations`. Identities
are nonempty ASCII letters, digits, `_`, `-`, `.` or `:`, at most 128 characters.
Exactly one unit and 1–256 unique obligations are permitted. The caller must
derive the manifest from checked preparation, rather than from worker output.

Every response has `Version`, `RequestId`, `UnitId`, `Sequence`, `Kind`,
`ObligationId`, `Outcome` and `Completed`. Sequences start at zero and increase
by one across all response frames. A `result` names exactly one still-expected
obligation and has `Completed: 0`. A `complete` has `ObligationId: null` and the
exact manifest count, after every expected result. Unknown kinds, foreign or
duplicate identities, missing results and trailing frames poison the ledger.

Outcomes are `ToolError`, `Proved`, `Failed`, `Unknown`, `Unsupported`, `Cancelled`,
`Timeout` and `ResourceLimit`. Only all-`Proved` results plus a `Proved` completion
can satisfy the ledger. Non-success outcomes never become successful through a
display label, an exit code, a partial result set or an empty manifest.

## Process boundary

`WorkerClient.CheckAsync` takes an executable and argument list, without shell
interpretation, a manifest and a mandatory deadline (positive, at most one hour).
It snapshots the manifest and owns one process for that request. Failed sessions
cannot be reused. A transport receipt is returned only after the ledger succeeds,
stdout ends cleanly, request writing and stderr reading succeed, and the process
exits zero. Any startup, pipe, decoding, accounting, exit, timeout or cancellation
failure raises an error. A receipt establishes transport consistency with the
selected worker; it is not an independently checked proof or worker attestation.

Request writing and response reading run concurrently. Stderr is continuously
drained, retaining at most 8,192 bytes and recording truncation. The request
deadline includes pipe draining and process exit. Cleanup cancels pending I/O,
kills a still-live worker's entire process tree and reaps it with a separate
bounded wait; pipe-task cleanup is also bounded. Process handles are disposed.
If both the operation and process cleanup fail, an aggregate exception retains
the original operation error first and the cleanup error second.
This relies on ordinary OS process-tree ownership: a future worker must itself
own and dispose its solver, and stop both when its client is gone (see the
[worker document](worker.md#when-the-client-goes-away)). It is not containment for a malicious executable that
detaches children or exits before its descendants can be enumerated.

## Acceptance boundary and remaining P2 work

The source baseline's original B3 CLI prints an assertion failure or a type error
without a failing exit status; its process shim passes EOF to string conversion.
The diagnostic controls distinguish true, false, ill-typed input and solver EOF.
These observations explain why wrapping that CLI and trusting exit zero is
insufficient. A diagnostic compilation is not a verified B3 bootstrap.

Tests use an explicitly separate adversarial peer to exercise complete transport
success and all failure paths, including repeated cancellation with a child,
bounded stderr flooding, write/read errors and a peer that never finishes. The
shipped scaffold has a separate negative control: it cannot produce proof success.

The [worker document](worker.md) describes protocol version 2 and the worker that
now consumes the checked B3 snapshot. The milestones listed here as remaining are
in this state:

- Admitting a repaired, pinned B3 implementation with no added trusted premises:
  done in [PR 547](https://github.com/erniecohen/dafny/pull/547). Its provenance
  and patch list are in `ThirdParty/B3/UPSTREAM.json`.
- Checking the selected unit: done. The worker parses, resolves, type checks and
  checks static consistency, then verifies exactly the selected B3 procedure.
- Obligation accounting: done for B3 programs. The worker's goals and B3's
  structured report must agree one for one. Connecting this transport to P1's
  request ledger waits for the Dafny-to-B3 lowering.
- Connecting the solver shim: done. B3's process handle is a broker on the
  session in [solver-shim.md](solver-shim.md).

No semantic lowering, source/model correspondence or release acceptance is claimed.
Version 1 and its scaffold are unchanged. `WorkerClient` closes the worker's stdin
right after a version 1 request, which the scaffold reads to EOF. After a version 2
request it keeps stdin open until the worker has answered.

Run the transport controls with:

```sh
dotnet test Source/DafnyB3.Test -p:NuGetAudit=false --settings .github/review/ci.runsettings
```
