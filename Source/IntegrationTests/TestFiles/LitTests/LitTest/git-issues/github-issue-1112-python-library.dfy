// NONUNIFORM: The names of the files of a library that is translated to Python separately
// RUN: %baredafny translate py --type-system-refresh=true --no-verify --include-runtime --output "%t.dir/library" "%S/Inputs/github-issue-1112-python-library.dfy"
// RUN: %baredafny translate py --type-system-refresh=true --no-verify --allow-warnings --include-runtime --library "%S/Inputs/github-issue-1112-python-library.dfy" --translation-record "%t.dir/library-py/library-py.dtr" --output "%t.dir/client" "%s"
// RUN: env PYTHONPATH=%t.dir/library-py python3 "%t.dir/client-py/__main__.py" > "%t"
// The names that follow from the library alone are assumed if there is no translation record
// RUN: %baredafny translate py --type-system-refresh=true --no-verify --allow-warnings --include-runtime --library "%S/Inputs/github-issue-1112-python-library.dfy" --output "%t.dir/other" "%s"
// RUN: env PYTHONPATH=%t.dir/library-py python3 "%t.dir/other-py/__main__.py" >> "%t"
// In a package, the names of modules of Python need not be avoided
// RUN: %baredafny translate py --type-system-refresh=true --no-verify --include-runtime --python-module-name Producer --output "%t.dir/packages/package" "%S/Inputs/github-issue-1112-python-library.dfy"
// RUN: %exits-with -any %rm -rf "%t.dir/packages/Producer"
// RUN: %mv "%t.dir/packages/package-py" "%t.dir/packages/Producer"
// RUN: %baredafny translate py --type-system-refresh=true --no-verify --allow-warnings --include-runtime --library "%S/Inputs/github-issue-1112-python-library.dfy" --translation-record "%t.dir/packages/Producer/package-py.dtr" --output "%t.dir/user" "%s"
// RUN: env PYTHONPATH=%t.dir/packages python3 "%t.dir/user-py/__main__.py" >> "%t"
// RUN: %diff "%s.expect" "%t"

module UTIL {
  import Util
  import util
  import copy
  function F(): int { 10 * Util.F() + util.F() + copy.F() }
}

method Main() {
  print UTIL.F(), "\n";
}
