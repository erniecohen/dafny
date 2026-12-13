"""The checked heap must cover the entire Pointwise quantifier domain."""
import pathlib
import re
import sys

prefix = pathlib.Path(sys.argv[1])
files = list(prefix.parent.glob(prefix.stem + "*.bpl"))
assert files, "missing translated programs"
program = "\n".join(file.read_text() for file in files)
checks = re.findall(r"havoc \$lambdaHeap#\d+;(.*?)assume false;", program, re.S)
assert len(checks) >= 10, "missing source-lambda checks"
for check in checks:
    assert "read($Heap," not in check, "result check imports the formation heap"
    assert not re.search(r"assume \$IsGoodHeap\(\$lambdaHeap#", check), "goodness narrows the checked heap domain"
    assert not re.search(r"\$Heap(?:SameOr)?Succ\([^;]*\$lambdaHeap#", check), "formation heap narrows the checked domain"
    assert not re.search(r"\$IsAlloc\(c#\d+,.*?\$lambdaHeap#", check), "formal allocation narrows the checked domain"
