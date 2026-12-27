// The limits decide only how long the verifier may try: Provable verifies, and Wrong does not
method Provable(x: int) requires x > 0 { assert x > -1; }
method Wrong(x: int) requires x > 0 { assert x > 1; } // error
