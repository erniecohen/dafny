"""Datatype children must use the checked, unrestricted heap domain."""
import pathlib
import re
import sys

prefix = pathlib.Path(sys.argv[1])
files = list(prefix.parent.glob(prefix.stem + "*.bpl"))
assert files, "missing translated programs"
program = "\n".join(file.read_text() for file in files)
checks = re.findall(r"havoc \$lambdaHeap#[^;\s]+;(.*?)assume false;", program, re.S)
assert len(checks) >= 28, "missing datatype source-lambda checks"
for check in checks:
    assert "read($Heap," not in check, "child check imports the formation heap"
    assert not re.search(r"assume \$IsGoodHeap\(\$lambdaHeap#", check), "heap must be arbitrary"
    assert not re.search(r"\$Heap(?:SameOr)?Succ\([^;]*\$lambdaHeap#", check), "no succession premise"
    allocations = re.findall(r"assume \$IsAlloc(?:Box)?\([^;]*;", check)
    assert all(
        re.search(r", T(?:Int|Real|Bool), \$lambdaHeap#", fact)
        for fact in allocations
    ), "no allocation premise for references, type parameters or datatype values"
assert any("Step#canCall" in check for check in checks), "missing checked child-call permission"
assert any("#_module.Pair.Pair" in check for check in checks), "missing constructor result check"
assert any(".Choice.Value_q" in check for check in checks), "missing discriminator check"
