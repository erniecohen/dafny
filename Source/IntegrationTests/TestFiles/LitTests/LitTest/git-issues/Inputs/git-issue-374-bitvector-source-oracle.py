"""These selected bitvector lambdas must be checked on the full heap domain."""
import pathlib
import re
import sys

prefix = pathlib.Path(sys.argv[1])
files = list(prefix.parent.glob(prefix.stem + "*.bpl"))
assert files, "missing translated programs"
program = "\n".join(file.read_text() for file in files)
checks = re.findall(r"havoc \$lambdaHeap#[^;\s]+;(.*?)assume false;", program, re.S)
assert len(checks) >= 14, "missing bitvector source-lambda checks"
for check in checks:
    assert "read($Heap," not in check, "result check imports the formation heap"
    assert not re.search(r"assume \$IsGoodHeap\(\$lambdaHeap#", check), "checked heap must be arbitrary"
    assert not re.search(r"\$Heap(?:SameOr)?Succ\([^;]*\$lambdaHeap#", check), "no succession premise"
    # Static calls retain allocation checks for native bitvector arguments;
    # those facts hold in every heap. References must acquire no such premise.
    allocations = re.findall(r"assume \$IsAlloc(?:Box)?\([^;]*;", check)
    assert all(re.search(r"TBitvector\([1-9][0-9]*\)", fact) for fact in allocations), "no reference allocation premise"
