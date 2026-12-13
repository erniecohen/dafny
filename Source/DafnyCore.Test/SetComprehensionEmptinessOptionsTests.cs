// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT

using Microsoft.Dafny;

namespace DafnyCore.Test;

[Collection("Cardinality resolution")]
public class SetComprehensionEmptinessOptionsTests {
  [Theory]
  [InlineData(false)]
  [InlineData(true)]
  public void EncodingSelectionChangesRecordedSemanticIdentity(bool additionalAxioms) {
    var options = DafnyOptions.CreateUsingOldParser(TextWriter.Null);
    options.Set(CommonOptionBag.AdditionalAxioms, additionalAxioms);
    Assert.False(options.Get(CommonOptionBag.SetComprehensionEmptiness));
    var original = ModularTerminationRecords.SemanticOptions(options);
    Assert.Equal("false", original["set-comprehension-emptiness"]);

    options.Set(CommonOptionBag.SetComprehensionEmptiness, true);
    var selected = ModularTerminationRecords.SemanticOptions(options);
    Assert.Equal("true", selected["set-comprehension-emptiness"]);
    Assert.NotEqual(ModularTerminationRecords.SemanticOptionsSha256(original),
      ModularTerminationRecords.SemanticOptionsSha256(selected));

    options.Set(CommonOptionBag.SetComprehensionEmptiness, false);
    Assert.Equal(ModularTerminationRecords.SemanticOptionsSha256(original),
      ModularTerminationRecords.SemanticOptionsSha256(ModularTerminationRecords.SemanticOptions(options)));
  }
}
