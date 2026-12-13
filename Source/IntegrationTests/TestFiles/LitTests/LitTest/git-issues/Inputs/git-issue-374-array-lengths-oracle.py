"""Array lengths must be checked in the unrestricted heap, without allocation premises."""
import pathlib
import re
import sys

prefix = pathlib.Path(sys.argv[1])
files = list(prefix.parent.glob(prefix.stem + "*.bpl"))
assert files, "missing translated programs"
program = "\n".join(file.read_text() for file in files)
checks = re.findall(r"havoc \$lambdaHeap#[^;\s]+;(.*?)assume false;", program, re.S)
assert len(checks) >= 28, "missing array-length source checks"
for check in checks:
    assert "read($Heap," not in check, "child check imports the formation heap"
    assert not re.search(r"assume \$IsGoodHeap\(\$lambdaHeap#", check), "heap must be arbitrary"
    assert not re.search(r"\$Heap(?:SameOr)?Succ\([^;]*\$lambdaHeap#", check), "no succession premise"
    allocations = re.findall(r"assume \$IsAlloc(?:Box)?\([^;]*;", check)
    assert all(re.search(r", T(?:Int|Real|Bool), \$lambdaHeap#", fact) for fact in allocations), "no reference/generic/collection allocation premise"
assert any("Step#canCall" in check for check in checks), "missing child-call permission"
for operation in ("_System.array.Length", "_System.array2.Length0", "_System.array2.Length1", "_System.array3.Length2"):
    assert any(operation in check for check in checks), "missing checked operation: " + operation
