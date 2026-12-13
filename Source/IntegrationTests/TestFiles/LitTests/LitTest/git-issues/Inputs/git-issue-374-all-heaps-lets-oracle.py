"""Exact bindings must be checked in the unrestricted heap, without local allocation."""
import pathlib
import re
import runpy
import sys

runpy.run_path(str(pathlib.Path(__file__).with_name("git-issue-374-all-heaps-oracle.py")))
prefix = pathlib.Path(sys.argv[1])
program = "\n".join(path.read_text() for path in prefix.parent.glob(prefix.stem + "*.bpl"))
checks = re.findall(r"havoc \$lambdaHeap#\d+;(.*?)assume false;", program, re.S)
bindings = [check for check in checks if "havoc n#Z#" in check or "havoc d#Z#" in check]
assert len(bindings) >= 8, "missing arbitrary-heap exact bindings"
for check in bindings:
    assert not re.search(r"\$IsAlloc(?:Box)?\([^;]*#Z#", check), "binding assumes allocation of a local"
    assert "let expression binding" in check or re.search(r"#Z#\d+ == let#", check), "missing checked binding equality"
assert re.search(r"assert[^\n]*\$Is\([^\n]*Tclass\._System\.nat\(\)\)", program), "missing subset constraint on an exact binding"
