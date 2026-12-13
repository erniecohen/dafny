// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT

using Microsoft.Dafny;

namespace DafnyCore.Test;

[Collection("Cardinality resolution")]
public class FunctionCollectionResultOptionsTests {
  [Theory]
  [InlineData(false)]
  [InlineData(true)]
  public void EncodingSelectionChangesRecordedSemanticIdentity(bool additionalAxioms) {
    var options = DafnyOptions.CreateUsingOldParser(TextWriter.Null);
    options.Set(CommonOptionBag.AdditionalAxioms, additionalAxioms);
    Assert.False(options.Get(CommonOptionBag.FunctionCollectionResults));
    var original = ModularTerminationRecords.SemanticOptions(options);
    Assert.Equal("false", original["function-collection-results"]);

    options.Set(CommonOptionBag.FunctionCollectionResults, true);
    var selected = ModularTerminationRecords.SemanticOptions(options);
    Assert.Equal("true", selected["function-collection-results"]);
    Assert.NotEqual(ModularTerminationRecords.SemanticOptionsSha256(original),
      ModularTerminationRecords.SemanticOptionsSha256(selected));

    options.Set(CommonOptionBag.FunctionCollectionResults, false);
    Assert.Equal(ModularTerminationRecords.SemanticOptionsSha256(original),
      ModularTerminationRecords.SemanticOptionsSha256(ModularTerminationRecords.SemanticOptions(options)));
  }
}
