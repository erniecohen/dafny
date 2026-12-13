#!/usr/bin/env python3
"""Regression and filtering controls for resolved printing without a project."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

exe, solver, fixture, destination = (Path(p).resolve() for p in sys.argv[1:5])
shutil.rmtree(destination, ignore_errors=True)
destination.mkdir(parents=True)
environment = {k: v for k, v in os.environ.items() if k not in ("DAFNY_CACHE_DIR", "DAFNY_CACHE_PARTITION")}
commands = 0
records = 0


def run(label, command, files, extra=(), expected=0, refresh=False):
    global commands
    args = ["dotnet", str(exe), command]
    if command == "translate":
        args += ["cs", "--output", str(destination / (label + "-cs"))]
    args += list(map(str, files)) + ["--standard-libraries:false", "--cores", "2", "--solver-path", str(solver),
                                    "--use-basename-for-filename", "--show-snippets:false"]
    if command != "resolve":
        args += ["--resource-limit", "200000", "--verification-time-limit", "30"]
    if refresh:
        args += ["--type-system-refresh"]
    args += list(map(str, extra))
    result = subprocess.run(args, capture_output=True, text=True, env=environment, cwd=destination, timeout=120)
    text = result.stdout + result.stderr
    (destination / (label + ".log")).write_text(text)
    assert result.returncode == expected, (label, result.returncode, text)
    assert not any(s in text.lower() for s in ("out of resource", "timed out", "inconclusive", "unhandled exception")), label
    commands += 1
    return text


def printed(label, command, files, mode, refresh=False, extra=()):
    path = destination / (label + ".dfy")
    flags = ["--print-mode", mode, "--rprint", path, *extra]
    if command == "translate":
        flags += ["--no-verify"]
    run(label, command, files, flags, refresh=refresh)
    return path.read_text()


# The exact minimal reproducer must succeed in both include-filtering modes and resolvers.
for refresh in (False, True):
    for mode in ("NoIncludes", "NoGhostOrIncludes"):
        text = printed("minimal-" + mode + str(refresh), "translate", [fixture], mode, refresh)
        assert "method Main()" in text

included = destination / "included.dfy"
included.write_text("method IncludedMember() {}\nmodule IncludedModule { method IncludedNested() {} }\n")
library = destination / "library.dfy"
library.write_text("module LibraryModule { method LibraryMember() {} }\n")
root = destination / "root.dfy"
root.write_text('''include "included.dfy"
class RootClass {
  method RootMember() {}
  ghost method HiddenMember() {}
}
module RootModule { method NestedMember() {} }
ghost method HiddenProof() { assert true; }
method Checked(n: int) returns (r: int)
  requires n >= 0
  ensures r == n + 1
{ r := n + 1; }
method Main() {
  var r := Checked(41);
  assert r == 42;
  print r, "\\n";
}
''')
archive = destination / "library.doo"
run("library-build", "build", [library], ["--target", "lib", "--output", archive])
for refresh in (False, True):
    for mode in ("NoIncludes", "NoGhostOrIncludes"):
        label = mode + str(refresh)
        text = printed(label, "translate", [root], mode, refresh, ["--library", archive])
        for name in ("RootClass", "RootMember", "RootModule", "NestedMember", "Checked", "Main"):
            assert name in text, (label, name)
        for name in ("IncludedMember", "IncludedModule", "IncludedNested", "LibraryModule", "LibraryMember"):
            assert name not in text, (label, name)
        for name in ("HiddenProof", "HiddenMember"):
            assert (name in text) == (mode == "NoIncludes"), (label, name)
        # A second explicit root must be retained even when the first root also includes it.
        explicit = printed(label + "-explicit", "translate", [root, included], mode, refresh)
        assert "IncludedMember" in explicit and "IncludedModule" in explicit and "IncludedNested" in explicit
        # The modern pipeline provides a project, whose existing filtering must still work.
        modern = printed(label + "-resolve", "resolve", [root], mode, refresh)
        assert "RootMember" in modern and "IncludedMember" not in modern

# A real project can include a file reached through an include, even when it is not an explicit CLI root.
project = destination / "dfyconfig.toml"
project.write_text('includes = ["root.dfy", "included.dfy"]\n')
for mode in ("NoIncludes", "NoGhostOrIncludes"):
    text = printed("project-" + mode, "translate", [project], mode)
    assert "IncludedMember" in text and "IncludedNested" in text and "RootMember" in text


def facts(label, source, extra=(), expected=0, refresh=False):
    global records
    report = destination / (label + ".json")
    run(label, "translate", [source], ["--log-format", "json;LogFileName=" + str(report), *extra], expected, refresh)
    result = sorted((r["name"], v["vcNum"], v["outcome"], v["resourceCount"])
                    for r in json.loads(report.read_text())["verificationResults"] for v in r["vcResults"])
    assert result, label
    records += len(result)
    return result


# Printing must preserve the actual verification request, including invalid and vacuous assertions.
for label, text, expected in (("positive", root.read_text(), 0),
                              ("negative", root.read_text().replace("assert r == 42;", "assert r == 43;"), 4),
                              ("vacuity", root.read_text().replace("assert r == 42;", "assert false;"), 4)):
    source = destination / (label + ".dfy")
    source.write_text(text)
    for refresh in (False, True):
        baseline = facts(label + str(refresh), source, expected=expected, refresh=refresh)
        for mode in ("NoIncludes", "NoGhostOrIncludes"):
            name = label + str(refresh) + mode
            result = facts(name, source, ["--print-mode", mode, "--rprint", destination / (name + ".dfy")], expected, refresh)
            assert result == baseline, name + ": printing changed verdicts or resource counts"

print(f"filtered resolved printing: {commands} commands, {records} VC records: PASS")
