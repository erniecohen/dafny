"""Issue 703: keep the unrestricted checked heap, the heap-independent iset
witness, and the heap-independent function-frame characteristic map."""
import pathlib
import re
import runpy
import sys

runpy.run_path(str(pathlib.Path(__file__).with_name("git-issue-374-all-heaps-oracle.py")))
prefix = pathlib.Path(sys.argv[1])
program = "\n".join(path.read_text() for path in prefix.parent.glob(prefix.stem + "*.bpl"))
# The iset footprint is defined under allocation in some good heap, not in the selector heap.
witnesses = re.findall(
    r"\(exists \$finiteHeap#\d+: Heap ::\s*\$IsGoodHeap\(\$finiteHeap#\d+\)\s*&& \$IsAlloc\(", program)
assert len(witnesses) >= 6, "missing heap-independent iset witnesses"
# The pure function frame's characteristic map applies the callee at $OneHeap and
# has no allocation conjunct for its reference binder.
maps = re.findall(
    r"\(lambda \$y#\d+: Box ::\s*\(exists _x0#\d+: \w+, _obj#\d+: ref ::(.*?)&& \$y#\d+ == \$Box\(_obj#\d+\)\)",
    program, re.S)
assert len(maps) >= 2, "missing function-frame characteristic maps"
for body in maps:
    assert "lambda" not in body and "exists" not in body, "unexpected nesting in a function-frame map"
    assert "$IsAlloc" not in body, "function-frame map depends on allocation"
    assert "$OneHeap" in body, "function-frame callee is not applied at $OneHeap"
