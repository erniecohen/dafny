#!/usr/bin/env python3
"""Proof-preserving source round trips for recursive module groups (issue 466)."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

exe, solver, fixture, destination = (Path(p).resolve() for p in sys.argv[1:5])
smoke = len(sys.argv) > 5 and sys.argv[5] == "--smoke"
shutil.rmtree(destination, ignore_errors=True)
destination.mkdir(parents=True)
environment = {k: v for k, v in os.environ.items() if k not in ("DAFNY_CACHE_DIR", "DAFNY_CACHE_PARTITION")}
base = ["--type-system-refresh", "--member-invariants", "--recursive-modules", "--standard-libraries:false",
        "--cores", "2", "--solver-path", str(solver), "--verify-included-files",
        "--use-basename-for-filename", "--show-snippets:false", "--verification-time-limit", "30",
        "--resource-limit", "200000", "--boogie", "/normalizeDeclarationOrder:0", "--boogie", "/restartProver"]
commands = 0
proofs = 0


def run(label, command, files, extra=(), expected=0, target=None):
    global commands
    args = ["dotnet", str(exe), command]
    if command == "translate":
        args.append(target or "dfy-source")
    # Retained library certificates deliberately reject raw Boogie options.
    retained = (command == "build" and "lib" in extra) or "--library" in extra or any(Path(p).suffix == ".doo" for p in files)
    settings = base[:-4] if retained else base
    args += list(map(str, files)) + settings + list(map(str, extra))
    result = subprocess.run(args, capture_output=True, text=True, env=environment, cwd=destination, timeout=120)
    (destination / (label + ".log")).write_text(result.stdout + result.stderr)
    assert result.returncode == expected, (label, result.returncode, result.stdout, result.stderr)
    assert not any(s in (result.stdout + result.stderr).lower() for s in
                   ("out of resource", "timed out", "inconclusive", "unhandled exception")), label
    commands += 1
    return result.stdout + result.stderr


def verify(label, source, expected=0, extra=()):
    global proofs
    report = destination / (label + ".json")
    run(label, "verify", [source], ["--log-format", "json;LogFileName=" + str(report), *extra], expected)
    results = json.loads(report.read_text())["verificationResults"]
    facts = sorted((r["name"], v["vcNum"], v["outcome"], v["resourceCount"])
                   for r in results for v in r["vcResults"])
    assert facts, label
    proofs += len(facts)
    return facts


def emit(label, files, extra=()):
    directory = destination / label
    directory.mkdir()
    run(label, "translate", files, ["--no-verify", "--output", directory / "printed", *extra])
    emitted = list(directory.rglob("*.dfy"))
    assert len(emitted) == 1, emitted
    source = emitted[0]
    text = source.read_text()
    assert all("// " + name not in text for name in (str(files[0]), Path(files[0]).name)), label
    assert "CALL GRAPH" not in text, label
    return source


def execute(label, source, target="cs"):
    text = run(label, "run", [source], ["--no-verify", "--target", target, "--output", destination / label])
    prefix = "\nDafny program verifier did not attempt verification\n"
    assert text.startswith(prefix), (label, text)
    return text[len(prefix):].strip()


help_result = subprocess.run(["dotnet", str(exe), "translate", "--help"], capture_output=True, text=True,
                             env=environment, timeout=60)
assert help_result.returncode == 0 and "dfy-source" not in help_result.stdout
commands += 1
baseline_facts = {}
matrix = fixture.parent / "Inputs" / "git-issue-466-stage7-source.dfy"
for label, source, expected in (("proofs", fixture, "4 5 3"),
                                ("matrix", matrix, "6 7 8\n10 9 8 7\n42\ntrue true true\n2\n4 3")):
    fresh = verify(label + "-fresh", source)
    baseline_facts[label] = fresh
    printed = emit(label + "-emit", [source])
    assert verify(label + "-printed", printed) == fresh, label + ": verification obligations/resources changed"
    assert execute(label + "-original-run", source) == execute(label + "-printed-run", printed) == expected
    if label == "proofs":
        text = printed.read_text()
        assert "/* _v" not in text
        for token in ("requires n != 0", "ensures q == 12 / n", "invariant r == i", "decreases n - i",
                      "module {:compile false} Facts", "lemma Zero", "export Public", "x != 0"):
            assert token in text, (label, token)
    if not smoke:
        # The emitted text must also execute through an independent native backend.
        if label == "matrix":
            assert execute(label + "-printed-go", printed, "go") == expected
        for mode in ("cold", "warm", "audit"):
            profile = destination / (label + "-" + mode + ".jsonl")
            flags = ["--cache-dir", destination / (label + "-cache"), "--persistent-translation", "--pipeline-profile", profile]
            if mode == "audit":
                flags += ["--resolution-cache-check", "--persistent-translation-audit"]
            assert verify(label + "-" + mode, printed, extra=flags) == fresh
            events = [json.loads(line) for line in profile.read_text().splitlines()]
            if mode == "warm":
                result_cache = next(e for e in events if e.get("ev") == "result-cache")
                stats = next(e for e in events if e.get("ev") == "persistent-translation")
                assert result_cache["solverStarts"] == 0 and (stats["keyHits"] > 0 or result_cache["hits"] > 0), (result_cache, stats)
                if label == "proofs":
                    assert any(e.get("stage") == "resolve.snapshot" and e.get("state") == "hit" for e in events)
            if mode == "audit":
                stats = next(e for e in events if e.get("ev") == "persistent-translation")
                assert stats["auditMismatches"] == 0, stats
                if label == "proofs":
                    assert stats["auditChecks"] > 0, stats
        # Repeated emission under a warm resolution oracle must still serialize the unmodified parse tree.
        again = emit(label + "-warm-emit", [source], ["--cache-dir", destination / (label + "-emission-cache"), "--resolution-threads", "3"])
        checked = emit(label + "-checked-emit", [source], ["--cache-dir", destination / (label + "-emission-cache"),
                                                           "--resolution-cache-check", "--resolution-threads", "3"])
        assert printed.read_bytes() == again.read_bytes() == checked.read_bytes()

# Invalid assertions must remain invalid even when printing deliberately bypasses verification.
original = fixture.read_text()
for label, changed in (("incorrect-result", original.replace("assert q == 4 && r == 5;", "assert q == 5;")),
                       ("reachable-false", original.replace("assert q == 4 && r == 5;", "assert false;"))):
    source = destination / (label + ".dfy")
    source.write_text(changed)
    fresh = verify(label + "-fresh", source, 4)
    printed = emit(label + "-emit", [source])
    assert verify(label + "-printed", printed, 4) == fresh

# This manually reconstructed contract-erased shape is not output from the unchanged dfy target.
erased = destination / "contract-erased.dfy"
erased.write_text("module A { import B method Quot(n: int) returns (q: int) { q := 12 / n; } }\n"
                  "module B { import A method Main() { var q := A.Quot(3); print q; } }\n")
assert "possible division by zero" in run("contract-erased", "verify", [erased], expected=4)

# A source emitter must never report successful execution via a no-op target runner.
assert "emits source only" in run("source-only", "run", [fixture],
                                  ["--target", "dfy-source", "--no-verify", "--output", destination / "no-run"], 3)

empty = destination / "no-main.dfy"
empty.write_text("module Empty {}\n")
assert "emits source only" in run("source-only-no-main", "run", [empty],
                                  ["--target", "dfy-source", "--no-verify", "--output", destination / "no-main"], 3)

if not smoke:
    library = destination / "group.doo"
    producer = fixture.parent / "Inputs" / "git-issue-466-stage7-library.dfy"
    client = fixture.parent / "Inputs" / "git-issue-466-stage7-client.dfy"
    run("archive-build", "build", [producer], ["--target", "lib", "--output", library])
    printed = emit("archive-emit", [client, library])
    # Re-verify all retained bodies rather than trusting the original archive's verification status.
    source_facts = verify("archive-source", matrix)
    assert verify("archive-printed", printed) == source_facts
    assert execute("archive-original-run", matrix) == execute("archive-printed-run", printed)
    # Source output also retains --library modules, including their bodies; it is not a certificate.
    dependency = emit("library-emit", [client], ["--library", library])
    assert verify("library-printed", dependency) == source_facts
    assert execute("library-printed-run", dependency) == execute("archive-printed-run-again", printed)

# Source emission is independent of diagnostic print flags, and never overwrites its input.
canonical = emit("print-mode-control", [fixture], ["--print-mode", "NoGhostOrIncludes"])
resolved_view = emit("resolved-view-control", [fixture], ["--rprint", destination / "resolved-view.dfy"])
assert canonical.read_bytes() == resolved_view.read_bytes()
assert canonical.read_bytes() == next((destination / "proofs-emit").rglob("*.dfy")).read_bytes()
build_directory = destination / "build-emission"
build_directory.mkdir()
run("build-emission", "build", [fixture], ["--target", "dfy-source", "--no-verify", "--output", build_directory / "printed"])
build_sources = list(build_directory.rglob("*.dfy"))
assert len(build_sources) == 1 and build_sources[0].read_bytes() == canonical.read_bytes()
original_bytes = fixture.read_bytes()
local = destination / "default-input.dfy"
local.write_bytes(original_bytes)
verified_report = destination / "verified-emission.json"
run("default-output", "translate", [local], ["--log-format", "json;LogFileName=" + str(verified_report)])
verified_facts = sorted((r["name"], v["vcNum"], v["outcome"], v["resourceCount"])
                        for r in json.loads(verified_report.read_text())["verificationResults"] for v in r["vcResults"])
# Translate uses the legacy verification pipeline, so compare targets within that pipeline.
legacy_report = destination / "verified-cs-baseline.json"
run("verified-cs-baseline", "translate", [local],
    ["--output", destination / "verified-cs-baseline", "--log-format", "json;LogFileName=" + str(legacy_report)], target="cs")
legacy_facts = sorted((r["name"], v["vcNum"], v["outcome"], v["resourceCount"])
                      for r in json.loads(legacy_report.read_text())["verificationResults"] for v in r["vcResults"])
assert verified_facts == legacy_facts
proofs += len(verified_facts)
assert local.read_bytes() == original_bytes
assert list(destination.rglob("default-input-DafnySource/default-input.dfy"))

record = destination / "unused.dtr"
record.write_text("")
for label, flags in (("outer-module", ["--outer-module", "Other"]),
                     ("translation-record", ["--translation-record", record]),
                     ("record-output", ["--translation-record-output", destination / "ignored.dtr"])):
    assert "preserves source identities" in run(label, "translate", [fixture],
                                               ["--no-verify", "--output", destination / label, *flags], 3)

print(f"proof-preserving Dafny source: {commands} commands, {proofs} VC records: PASS")
