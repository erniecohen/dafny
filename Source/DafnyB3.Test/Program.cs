using System.Diagnostics;
using System.Text;
using DafnyB3;

// Adversarial test peer; never part of the worker executable.
if (args is ["--protocol-v2", ..] &&
    Environment.GetEnvironmentVariable(B3BackendTests.WorkerProbeVariable) is { Length: > 0 } probe) {
  if (Enum.TryParse<Outcome>(probe, out var workerOutcome) ||
      probe is "ProvedWithoutMetrics" or "Inconsistent" or "InvalidMetric") {
    var logRequest = await Protocol.ReadAsync<Request>(Console.OpenStandardInput(), CancellationToken.None);
    if (logRequest == null) { return 2; }
    long? count = probe switch {
      "Proved" => 1500000011L,
      "InvalidMetric" => -1,
      _ => null
    };
    if (probe is "ProvedWithoutMetrics" or "Inconsistent" or "InvalidMetric") { workerOutcome = Outcome.Proved; }
    var stream = Console.OpenStandardOutput();
    await Protocol.WriteAsync(stream, new Response(logRequest.Version, logRequest.RequestId, logRequest.UnitId,
      0, "result", logRequest.UnitId, workerOutcome, 0, count), CancellationToken.None);
    var final = probe == "Inconsistent" ? Outcome.ToolError : workerOutcome;
    await Protocol.WriteAsync(stream, new Response(logRequest.Version, logRequest.RequestId, logRequest.UnitId,
      1, "complete", null, final, 1), CancellationToken.None);
    return final == Outcome.Proved ? 0 : 1;
  }
  if (Directory.Exists(probe)) {
    var active = Path.Combine(probe, $"{Environment.ProcessId}.active");
    File.WriteAllText(active, "");
    // Allow the other work item to enter its worker if it has a slot.
    for (var attempt = 0; attempt < 40; attempt++) {
      if (Directory.GetFiles(probe, "*.active").Length > 1) {
        File.WriteAllText(Path.Combine(probe, $"{Environment.ProcessId}.overlap"), "");
        break;
      }
      await Task.Delay(50);
    }
    File.Move(active, Path.ChangeExtension(active, ".done"));
  } else {
    var probeRequest = await Protocol.ReadAsync<Request>(Console.OpenStandardInput(), CancellationToken.None);
    File.WriteAllLines(probe, [.. args, $"report-progress={probeRequest?.ReportProgress}"]);
  }
  return 2;
}
// As a stand-in for Dafny's own prover (--solver-path): it answers the version probe like the pinned Z3,
// and any request to prove is recorded and fails, so a run that reaches the native prover cannot succeed.
if (Environment.GetEnvironmentVariable(B3BackendTests.ProverMarkerVariable) is { Length: > 0 } marker) {
  if (args.Contains("-version")) { Console.WriteLine("Z3 version 5.1.0 - 64 bit"); return 0; }
  File.AppendAllText(marker, string.Join(' ', args) + "\n");
  return 3;
}
if (args.Length == 0) { return 2; }
var mode = args[0];
// As a stand-in for Dafny: one request through the client, to the given worker. The test kills it.
if (mode is "client" or "reuse-client") {
  var worker = new WorkerCommand(args[2], args[3..]);
  var busyRequest = new Request(Protocol.SourceVersion, "r", "P", ["P"], args[1], ReportProgress: true);
  var cap = TimeSpan.FromMinutes(10);
  await using var client = new WorkerClient(worker, reuse: mode == "reuse-client");
  if (mode == "reuse-client") {
    var first = busyRequest with { RequestId = "first", Source = "procedure P() { check true }" };
    if (!(await client.VerifyAsync(first, cap)).AllProved || client.WorkerProcessId == null) { return 3; }
  }
  await client.VerifyAsync(busyRequest, cap);
  return 0;
}
if (mode == "reuse-crash") {
  var crashInput = Console.OpenStandardInput();
  var first = await Protocol.ReadAsync<Request>(crashInput, CancellationToken.None);
  if (first == null) { return 2; }
  var crashOutput = Console.OpenStandardOutput();
  await Protocol.WriteAsync(crashOutput, new Response(first.Version, first.RequestId, first.UnitId,
    0, "result", first.UnitId, Outcome.Proved, 0), CancellationToken.None);
  await Protocol.WriteAsync(crashOutput, new Response(first.Version, first.RequestId, first.UnitId,
    1, Protocol.WorkerReady, null, Outcome.Proved, 1), CancellationToken.None);
  var interrupted = await Protocol.ReadAsync<Request>(crashInput, CancellationToken.None);
  if (interrupted == null) { return 0; }
  await Protocol.WriteAsync(crashOutput, new Response(interrupted.Version, interrupted.RequestId, interrupted.UnitId,
    0, "result", interrupted.UnitId, Outcome.Proved, 0), CancellationToken.None);
  return 3;
}
if (mode == "hang-child") { await Task.Delay(Timeout.Infinite); return 2; }
if (mode is "late-stderr-child" or "held-stderr-child") {
  // Outlives the solver that started it, holding the solver's standard error; its own input ends with the solver.
  Console.WriteLine("ready");
  await Console.In.ReadToEndAsync();
  await Task.Delay(mode == "held-stderr-child" ? TimeSpan.FromSeconds(30) : TimeSpan.FromMilliseconds(300));
  Console.Error.Write("late diagnostic");
  return 0;
}
if (mode.StartsWith("smt-")) { return await FakeSolver.RunAsync(mode[4..], args[1..]); }
if (mode == "no-read") { await Task.Delay(Timeout.Infinite); return 2; }
if (mode == "close") { return 0; }
var input = Console.OpenStandardInput();
var request = await Protocol.ReadAsync<Request>(input, CancellationToken.None);
if (request == null) { return 2; }
if (mode is "tree" or "goal-progress-then-hang") {
  if (mode == "goal-progress-then-hang") {
    await Protocol.WriteAsync(Console.OpenStandardOutput(),
      new Response(request.Version, request.RequestId, request.UnitId, 0, "goal-completed", null, Outcome.Unknown, 0),
      CancellationToken.None);
  }
  using var child = Process.Start(new ProcessStartInfo(Environment.ProcessPath!) {
    ArgumentList = { typeof(TransportTests).Assembly.Location, "hang-child" }, UseShellExecute = false
  })!;
  // Write and rename, so that a test that waits for the file never reads it empty.
  File.WriteAllText(args[1] + ".new", $"{Environment.ProcessId},{child.Id}");
  File.Move(args[1] + ".new", args[1], overwrite: true);
  await Task.Delay(Timeout.Infinite);
}
if (mode == "stderr") { await Console.OpenStandardError().WriteAsync(new byte[1024 * 1024]); }
if (mode == "hang" || mode == "stderr-hang") {
  if (mode == "stderr-hang") {
    while (true) { await Console.OpenStandardError().WriteAsync(new byte[4096]); }
  }
  await Task.Delay(Timeout.Infinite);
}
var output = Console.OpenStandardOutput();
if (mode == "malformed") { Console.WriteLine("not JSON"); return 0; }
if (mode == "truncated") { Console.Write("{\"Version\":1"); return 0; }
if (mode == "large") { Console.Write(new string('x', Protocol.MaxFrameBytes + 1)); return 0; }
if (mode == "invalid-utf8") { await output.WriteAsync(new byte[] { 255, 10 }); return 0; }
if (mode == "empty") { return 0; }
var sequence = 0;
foreach (var id in request.Obligations) {
  var response = new Response(Protocol.Version, request.RequestId, request.UnitId, sequence++, "result", id,
    mode == "unknown" ? Outcome.Unknown : Outcome.Proved, 0);
  response = mode switch {
    "version" => response with { Version = 2 },
    "stale" => response with { RequestId = "old" },
    "unit" => response with { UnitId = "other" },
    "sequence" => response with { Sequence = 42 },
    "foreign" => response with { ObligationId = "foreign" },
    _ => response
  };
  if (mode == "missing") { break; }
  await Protocol.WriteAsync(output, response, CancellationToken.None);
  if (mode == "duplicate") { await Protocol.WriteAsync(output, response, CancellationToken.None); }
}
var complete = new Response(Protocol.Version, request.RequestId, request.UnitId, sequence, "complete", null,
  mode == "unknown" ? Outcome.Unknown : Outcome.Proved, request.Obligations.Length);
complete = mode switch {
  "complete-failed" => complete with { Outcome = Outcome.Failed },
  "complete-unknown" => complete with { Outcome = Outcome.Unknown },
  "complete-tool-error" => complete with { Outcome = Outcome.ToolError },
  _ => complete
};
if (mode == "count") { complete = complete with { Completed = 0 }; }
if (mode != "no-completion") { await Protocol.WriteAsync(output, complete, CancellationToken.None); }
if (mode == "trailing") { Console.WriteLine("{}"); }
if (mode == "late-error") { Console.WriteLine("solver error"); }
if (mode == "no-exit") { await Task.Delay(Timeout.Infinite); }
return mode switch { "crash" => 3, "proved-exit-1" => 1, _ => 0 };
