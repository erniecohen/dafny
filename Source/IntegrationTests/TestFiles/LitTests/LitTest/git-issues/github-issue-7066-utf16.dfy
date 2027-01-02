// RUN: %exits-with 4 %verify --unicode-char=false "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// With UTF-16 characters, the same character is two of them

method M() {
  assert |@"😀"| == 2;
  assert @"😀" == "😀";
  assert |@"😀"| == 1; // error
}
