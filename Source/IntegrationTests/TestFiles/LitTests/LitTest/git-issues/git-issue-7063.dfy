// RUN: %testDafnyForEachCompiler "%s"

// The start of a loop that goes down may have an operator that binds less tightly than the "- 1" of the target code

method Main() {
  var a: bv8 := 3;
  var b: bv8 := 5;
  var c := true;
  for i := (a | b) as int downto 0 {
    print i, " ";
  }
  print "\n";
  for i := if c then 2 else 4 downto 0 {
    print i, " ";
  }
  print "\n";
  for i := (a | b) as int downto * invariant i <= 7 decreases i {
    if i <= 4 { break; }
    print i, " ";
  }
  print "\n";
  for i := if c then 2 else 4 to if c then 4 else 2 { // control: going up, nothing follows the start
    print i, " ";
  }
  print "\n";
}
