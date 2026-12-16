using System;
using Microsoft.Dafny.LanguageServer.Handlers;
using Microsoft.Dafny.LanguageServer.Workspace.Notifications;
using Newtonsoft.Json;
using OmniSharp.Extensions.LanguageServer.Protocol.Models;
using Xunit;
using Range = OmniSharp.Extensions.LanguageServer.Protocol.Models.Range;

namespace Microsoft.Dafny.LanguageServer.IntegrationTest.Unit;

public class WideResourceCountTest {
  [Theory]
  [InlineData(123L)]
  [InlineData(2_147_483_648L)]
  [InlineData(6_442_450_941L)]
  public void BatchMetricsSurviveNotificationsAndJson(long count) {
    var tree = new ImplementationVerificationTree("M", "M", "M", "resources.dfy",
      new Uri("file:///resources.dfy"), new Range(new Position(0, 0), new Position(1, 0)), new Position(0, 0));
    Assert.True(tree.Start());
    tree.AddAssertionBatchMetrics(1, 42, count, []);
    Assert.True(tree.Stop());
    var batch = tree.AssertionBatchMetrics[1];
    Assert.Equal(count, batch.ResourceCount);
    var copy = Assert.IsType<ImplementationVerificationTree>(tree.GetCopyForNotification());
    Assert.Equal(count, copy.AssertionBatchMetrics[1].ResourceCount);
    var json = JsonConvert.SerializeObject(batch);
    Assert.Equal(count, JsonConvert.DeserializeObject<AssertionBatchMetrics>(json)!.ResourceCount);
    Assert.Equal(count, System.Text.Json.JsonSerializer.Deserialize<AssertionBatchMetrics>(
      System.Text.Json.JsonSerializer.Serialize(batch))!.ResourceCount);
  }

  [Theory]
  [InlineData(2_147_483_648L, "2.15G RU")]
  [InlineData(6_442_450_941L, "6.44G RU")]
  [InlineData(long.MaxValue, "9220000T RU")]
  public void WideBatchHoverKeepsTheMagnitude(long count, string expected) {
    Assert.Equal(expected, DafnyHoverHandler.FormatResourceCount(count));
  }
}
