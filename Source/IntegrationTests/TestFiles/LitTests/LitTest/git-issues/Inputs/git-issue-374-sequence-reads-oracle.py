"""Keep the unrestricted checked heap and native sequence footprint membership."""
import pathlib
import re
import runpy
import sys

runpy.run_path(str(pathlib.Path(__file__).with_name("git-issue-374-all-heaps-oracle.py")))
prefix = pathlib.Path(sys.argv[1])
program = "\n".join(path.read_text() for path in prefix.parent.glob(prefix.stem + "*.bpl"))
native_footprints = re.findall(
    r"\(lambda \$reads#\d+: Box ::\s*\$IsBox\(\$reads#\d+,[^\n]*\)\s*&& Seq#Contains\(",
    program,
)
assert len(native_footprints) >= 10, "missing native membership in boxed sequence footprints"
