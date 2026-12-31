// See github-issue-979.dfy.  A replacement that rebinds a copying import is rejected in any case, because the two copies
// have the same name in the compiled program.
// A copy that the replacement rebinds.
module Copied {
  trait T extends object { method m() returns (r: int) }
}
module CopiedImpl refines Copied {
  trait T ... { method m() returns (r: int) ensures r > 0 } // error
}
replaceable module Copy { import N := Copied }
module CopyImpl replaces Copy { import N := CopiedImpl }
module CopyClient { import Copy
  class K extends Copy.N.T { constructor() {} method m() returns (r: int) { r := 0; } }
}
