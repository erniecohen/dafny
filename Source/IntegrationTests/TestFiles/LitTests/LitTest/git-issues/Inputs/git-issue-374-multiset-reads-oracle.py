"""Keep the unrestricted checked heap for finite multiset reads frames."""
import pathlib
import runpy
runpy.run_path(str(pathlib.Path(__file__).with_name("git-issue-374-all-heaps-oracle.py")))
