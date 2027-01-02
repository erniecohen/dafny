// RUN: %testDafnyForEachCompiler "%s"

// A character outside of the basic multilingual plane is one character, also in a verbatim string

const Smile := @"a""😀é"

method Main() {
  assert |@"😀"| == 1;
  assert @"😀" == "😀" == "\U{1F600}";
  assert Smile == "a\"\U{1F600}é";
  print |Smile|, " ", Smile == "a\"\U{1F600}é", " ", Smile, "\n";
  print Smile[2] as int, " ", @"""" == "\"", "\n";
}
