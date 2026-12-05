#!/usr/bin/env python3
"""Compare packaged foreign recursive groups with independent C# execution."""
import os
from pathlib import Path
import shutil
import subprocess
import sys


def main():
    dll, solver, fixture, directory = (Path(a).resolve() for a in sys.argv[1:])
    directory.mkdir(parents=True, exist_ok=True)
    commands = 0
    flags = ["--type-system-refresh", "--member-invariants", "--recursive-modules",
             "--standard-libraries:false", "--general-traits=legacy", "--cores", "2",
             "--solver-path", str(solver)]

    def write(name, text):
        path = directory / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    def run(label, command, sources, extra=(), expected=0):
        nonlocal commands
        commands += 1
        result = subprocess.run(["dotnet", str(dll), *command, *map(str, sources),
                                 *flags, *map(str, extra)], text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
        write(label + ".log", result.stdout)
        assert result.returncode == expected, (label, result.returncode, result.stdout)
        assert not any(message in result.stdout.lower() for message in
                       ["out of resource", "timed out", "time out"]), result.stdout
        return result.stdout

    def execute(label, path, root, expected=0):
        env = os.environ.copy()
        env["PYTHONPATH"] = str(root)
        result = subprocess.run([sys.executable, str(path)], env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
        write(label + ".log", result.stdout)
        assert result.returncode == expected, (label, result.returncode, result.stdout)
        return result.stdout

    producer_text, client_text = fixture.read_text().split("// CLIENT\n")
    producer = write("producer.dfy", producer_text)
    client = write("client.dfy", client_text)
    source = write("source.dfy", 'include "producer.dfy"\ninclude "client.dfy"\n')
    cs = write("foreign.cs", """using System.Numerics;
namespace OmittedA { public static class __default {
  public static BigInteger Count(BigInteger n) { return n == 0 ? 0 : 1 + OmittedB.__default.Count(n - 1); }
} }
namespace OmittedB { public static class __default {
  public static BigInteger Count(BigInteger n) { return n == 0 ? 0 : 1 + OmittedA.__default.Count(n - 1); }
} }
""")
    native = {}
    for name, other in [("OmittedA", "OmittedB"), ("OmittedB", "OmittedA")]:
        native[name] = write(name + ".py", f"""# Module: {name}
from importlib import import_module
_prefix = __name__[:-len('{name}')]
class default__:
    @staticmethod
    def Count(n):
        return 0 if n == 0 else 1 + import_module(_prefix + '{other}').default__.Count(n - 1)
""")
    for name, delta in [("Foreign.__init__", 2), ("Foreign.Other", 3)]:
        suffix = "Foreign" if name.endswith(".__init__") else name
        native[name] = write(name + ".py", f"""# Module: {name}
from importlib import import_module
_prefix = __name__[:-len('{suffix}')]
# This callback occurs DURING foreign initialization, not on a later native call.
_peer = import_module(_prefix + 'Peer')
_captured = _peer.default__
_snapshot = _captured.Base()
assert _snapshot == 41
class default__:
    @staticmethod
    def Value():
        assert import_module(_prefix + 'Peer').default__ is _captured
        return _snapshot + {delta}
""")
    native["Foreign.Nested"] = write("Foreign.Nested.py", """# Module: Foreign.Nested
from importlib import import_module
_prefix = __name__[:-len('Foreign.Nested')]
_peer = import_module(_prefix + 'Peer')
_captured = _peer.default__
_snapshot = _captured.Base()
_lower = import_module(_prefix + 'Lower')
class Box(_lower.Root):
    def ctor__(self, seed):
        self.value = seed
    def Read(self):
        return self.value
class default__:
    @staticmethod
    def Snapshot():
        return _snapshot
    @staticmethod
    def Same(x, y):
        assert import_module(__name__).Box is Box
        assert type(x) is Box and type(y) is Box
        assert import_module(_prefix + 'Peer').default__ is _captured
        return x is y
    @staticmethod
    def Count(n):
        return 0 if n == 0 else 1 + _captured.Count(n - 1)
""")
    py_inputs = [argument for path in native.values() for argument in ["--input", path]]
    plain = ["--optimize-erasable-datatype-wrapper:false"]
    references = {}
    for label, wrapper_flags in [("plain", plain), ("erased", [])]:
        references[label] = run("source-cs-" + label, ["run"], [source],
            ["--target", "cs", "--verify-included-files", "--input", cs,
             "--output", directory / ("cs-" + label), *wrapper_flags])
        output = run("source-py-" + label, ["run"], [source],
            ["--target", "py", "--verify-included-files", *py_inputs,
             "--output", directory / ("py-" + label), *wrapper_flags])
        assert output == references[label], (label, output, references[label])
    # An ordinary acyclic owner can share the root of dotted group bindings.
    acyclic = write("acyclic-owner.dfy", (producer_text + client_text).replace(
        'module {:extern "Foreign"} Parent {\n  import Peer\n  function Value(): int { Peer.Base() + 2 }',
        'module {:extern "Foreign"} Parent {\n  function Value(): int { 43 }'))
    acyclic_owner = write("acyclic-owner.py", """# Module: Foreign.__init__
class default__:
    @staticmethod
    def Value(): return 43
""")
    acyclic_inputs = [argument for name, path in native.items() for argument in
                      ["--input", acyclic_owner if name == "Foreign.__init__" else path]]
    acyclic_reference = run("acyclic-owner-cs", ["run"], [acyclic], ["--target", "cs",
        "--input", cs, *plain, "--output", directory / "acyclic-owner-cs"])
    output = run("acyclic-owner-py", ["run"], [acyclic], ["--target", "py", *acyclic_inputs,
        *plain, "--output", directory / "acyclic-owner-py"])
    assert output == acyclic_reference, (output, acyclic_reference)
    scheduled = run("scheduled", ["run"], [source], ["--target", "py", "--verify-included-files",
        "--resolution-threads", "3", "--additional-axioms", *py_inputs, *plain,
        "--output", directory / "scheduled"])
    assert scheduled == references["plain"], scheduled
    archive = directory / "producer.doo"
    errors = run("archive-certificate", ["build"], [producer],
        ["--target", "lib", "--output", archive], 3)
    assert "whose implementation is not verified" in errors, errors
    # Keep the existing certificate boundary: archive the concrete variant, not
    # a foreign hierarchy implementing an open trait in another module.
    archive_producer = write("archive-producer.dfy", producer_text.replace("class Box extends Lower.Root", "class Box"))
    archive_client = write("archive-client.dfy", client_text.replace("var root: Lower.Root", "var root").replace(
        "objectView is Lower.Root", "Native.Same(box, box)"))
    run("archive", ["build"], [archive_producer], ["--target", "lib", "--output", archive])
    for target, inputs in [("cs", ["--input", cs]), ("py", py_inputs)]:
        output = run("archive-" + target, ["run"], [archive_client], ["--target", target,
            "--input", archive, *inputs, *plain, "--output", directory / ("archive-" + target)])
        # The archive's declarations were verified by its producer.
        assert output.split("\n")[-3:] == references["plain"].split("\n")[-3:], output

    def install(package, output, files):
        target = directory / "link" / package.replace(".", "/")
        target.parent.mkdir(parents=True, exist_ok=True)
        if target.exists():
            shutil.rmtree(target)
        shutil.move(str(output) + "-py", target)
        for name, path in files.items():
            destination = target / (name.replace(".", "/") + ".py")
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, destination)
        return target

    packaged = directory / "packaged"
    run("package", ["translate", "py"], [archive_producer], ["--no-verify", "--include-runtime",
        "--python-module-name", "Producer.Bundle", *plain, "--output", packaged])
    owner = install("Producer.Bundle", packaged, native)
    record = owner / "packaged-py.dtr"
    record_text = record.read_text()
    assert '[options_by_module.OmittedA]' in record_text and '[options_by_module.OmittedB]' in record_text
    consumer = directory / "consumer"
    run("consumer", ["translate", "py"], [archive_client], ["--no-verify", "--include-runtime",
        "--library", archive, "--translation-record", record, *plain, "--output", consumer])
    output = execute("consumer-runtime", Path(str(consumer) + "-py"), directory / "link")
    assert references["plain"].endswith(output), output
    # A second package must use the producer's recorded owner, not its own prefix.
    run("packaged-consumer", ["translate", "py"], [archive_client], ["--no-verify", "--include-runtime",
        "--python-module-name", "Consumer.Bundle", "--library", archive,
        "--translation-record", record, *plain, "--output", directory / "packaged-consumer"])
    installed_client = install("Consumer.Bundle", directory / "packaged-consumer", {})
    consumer_record = (installed_client / "packaged-consumer-py.dtr").read_text()
    assert '[options_by_module.OmittedA]' not in consumer_record
    assert '[options_by_module.OmittedB]' not in consumer_record
    output = execute("packaged-consumer-runtime", installed_client / "__main__.py", directory / "link")
    assert references["plain"].endswith(output), output

    # Qualify a producer containing nothing except the wholly omitted group.
    only = write("only.dfy", producer_text[:producer_text.index("module Lower")])
    only_client = write("only-client.dfy", 'method Main() { assert OmittedA.Count(6) == 6; print OmittedA.Count(6), "\\n"; }\n')
    only_archive = directory / "only.doo"
    run("only-archive", ["build"], [only], ["--target", "lib", "--output", only_archive])
    only_reference = run("only-reference", ["run"], [only_client], ["--target", "cs",
        "--input", only_archive, "--input", cs, "--output", directory / "only-cs"])
    run("only-package", ["translate", "py"], [only], ["--no-verify", "--include-runtime",
        "--python-module-name", "OnlyOwner", "--output", directory / "only-package"])
    assert not list(Path(str(directory / "only-package") + "-py").glob("_dafny_group_*.py"))
    only_owner = install("OnlyOwner", directory / "only-package",
                         {k: v for k, v in native.items() if k.startswith("Omitted")})
    only_record = only_owner / "only-package-py.dtr"
    run("only-consumer", ["translate", "py"], [only_client], ["--no-verify", "--include-runtime",
        "--library", only_archive, "--translation-record", only_record,
        "--output", directory / "only-consumer"])
    only_output = execute("only-runtime", Path(str(directory / "only-consumer") + "-py"), directory / "link")
    assert only_output == "6\n" and only_reference.endswith(only_output), only_output

    # Incorrect package metadata must not silently bind a different producer.
    wrong = write("wrong.dtr", record_text.replace('Producer.Bundle', 'MissingOwner'))
    run("wrong-owner", ["translate", "py"], [archive_client], ["--no-verify", "--include-runtime",
        "--library", archive, "--translation-record", wrong, *plain, "--output", directory / "wrong-owner"])
    errors = execute("wrong-owner-runtime", Path(str(directory / "wrong-owner") + "-py"), directory / "link", 1)
    assert "ModuleNotFoundError" in errors and "MissingOwner" in errors, errors

    # Foreign imports needed to define a generated class can still form an
    # initialization cycle. Such foreign code must defer its callback itself.
    early = write("early.dfy", producer_text.replace("  class Box extends",
        "  trait Marker extends object { }\n  class Box extends").replace(
        "  datatype Tree", "  class Unready extends Native.Marker { constructor () { } }\n  datatype Tree") + client_text)
    run("early-cycle", ["translate", "py"], [early],
        ["--no-verify", "--include-runtime", "--output", directory / "early"])
    early_output = Path(str(directory / "early") + "-py")
    for name, path in native.items():
        destination = early_output / (name.replace(".", "/") + ".py")
        destination.parent.mkdir(parents=True, exist_ok=True)
        text = path.read_text()
        if name == "Foreign.__init__":
            # Python's AttributeError prose varies across versions. Check the
            # actual unavailable export and initialization state in the callback.
            text = text.replace("_captured = _peer.default__", """try:
    _captured = _peer.default__
except AttributeError as error:
    assert _peer.__name__ == 'Peer' and 'default__' not in vars(_peer), error
    assert _peer.__spec__._initializing, error
    raise RuntimeError('checked early callback before Peer.default__ export') from error
""")
        if name == "Foreign.Nested":
            text = text.replace("class Box", "class Marker: pass\nclass Box")
            text = text.replace("_captured = _peer.default__", """try:
    _unready = _peer.Unready
except AttributeError as error:
    assert _peer.__name__ == 'Peer' and 'Unready' not in vars(_peer), error
    assert _peer.__spec__._initializing, error
    assert _peer.default__.Base() == 41, error
    raise RuntimeError('checked early callback before Peer.Unready export') from error
_captured = _peer.default__
""")
        destination.write_text(text)
    errors = execute("early-cycle-runtime", early_output, directory / "link", 1)
    assert "RuntimeError: checked early callback before Peer.Unready export" in errors, errors

    # A dotted binding's implicit parent reports an absent attribute normally;
    # it must not try to import a nonexistent parent or a different package.
    dotted = fixture.parent / "Inputs/git-issue-466-python-foreign-dotted.dfy"
    run("namespace", ["translate", "py"], [dotted], ["--no-verify", "--include-runtime",
        "--python-module-name", "NamespaceOwner", "--output", directory / "namespace"])
    namespace_owner = install("NamespaceOwner", directory / "namespace", {})
    namespace_check = write("namespace-check.py", f"""import sys
sys.path.insert(0, {str(namespace_owner)!r})
from NamespaceOwner import _dafny_group_B as group
try:
    group.Foreign.Missing
except AttributeError as error:
    assert error.args == ('Missing',), error
else:
    raise AssertionError('missing foreign attribute was accepted')
""")
    assert execute("namespace-runtime", namespace_check, directory / "link") == ""

    negative = write("negative.dfy", producer_text + """module Negative {
  import Peer
  import Native
  import OmittedA
  method WrongCount() { assert OmittedA.Count(3) == 4; }
  method LiveCount() { assert OmittedA.Count(3) == 3; assert false; }
  method WrongSnapshot() { assert Peer.Total == 129; }
  method LiveSnapshot() { assert Peer.Total == 128; assert false; }
  method WrongBox() { var b := new Native.Box(17); assert b.Read() == 18; }
  method LiveBox() { var b := new Native.Box(17); assert b.Read() == 17; assert false; }
}
""")
    for label, axioms in [("plain", []), ("axioms", ["--additional-axioms"])]:
        errors = run("negative-" + label, ["verify"], [negative], axioms, 4)
        assert errors.count("Error: assertion might not hold") == 6, errors
    off = run("option-off", ["verify"], [source], ["--recursive-modules:false"], 2)
    assert "cycle" in off, off
    print("Foreign group source, archive and separate-package runtime comparisons passed.")
    print("Wholly omitted producers, dotted owners and initialization callbacks checked.")
    print("12 negative/vacuity assertions and certificate, wrong-owner, early-cycle, missing-attribute and option-off controls passed.")
    print(f"Dafny commands checked: {commands}.")


if __name__ == "__main__":
    main()
