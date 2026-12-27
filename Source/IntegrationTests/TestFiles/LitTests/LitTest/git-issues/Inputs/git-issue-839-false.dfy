// Under --legacy-unchecked-newtype-results, an empty sequence construction proves false
newtype NonEmpty = s: seq<int> | |s| > 0 witness [0]

lemma HasElement(s: NonEmpty)
  ensures |s| > 0
{
}

lemma False()
  ensures false
{
  var s: NonEmpty := seq(0, i => i);
  HasElement(s);
}
