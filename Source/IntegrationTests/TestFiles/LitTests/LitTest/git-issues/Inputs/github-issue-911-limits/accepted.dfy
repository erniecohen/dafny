method {:resource_limit "2147483647"} Largest(x: int) requires x > 0 { assert x > -1; }

method {:resource_limit "1e6"} Ordinary(x: int) requires x > 0 { assert x > -1; }

@ResourceLimit("1e6")
method AtOrdinary(x: int) requires x > 0 { assert x > -1; }

method {:rlimit 0} NoLimit(x: int) requires x > 0 { assert x > -1; }

// These are not limits either, but they are ignored, as before
method {:resource_limit -1} {:timeLimit "10"} Ignored(x: int) requires x > 0 { assert x > -1; }
method {:rlimit "5e9"} {:timeLimit -1} IgnoredToo(x: int) requires x > 0 { assert x > -1; }
method {:resource_limit "5e9", "5e9"} TwoArguments(x: int) requires x > 0 { assert x > -1; }

method {:resource_limit "1e6"} Wrong(x: int) requires x > 0 { assert x > 1; } // error
