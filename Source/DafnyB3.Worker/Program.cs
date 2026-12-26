using DafnyB3;
using DafnyB3.Solver;

// Explicitly invoked worker. Its client may enable a bounded sequence of v2 requests.
// The exit status is never a proof result by itself.
//
//   --protocol-v1                     the transport scaffold: every obligation is Unsupported.
//   --protocol-v2 --solver PATH [--solver-arg A]... [--rlimit N] [--goal-deadline-seconds S]
//                                     verify one B3 procedure with the checked B3 snapshot, through a
//                                     hardened session on exactly that solver executable, started with
//                                     exactly those arguments (by default Z3's "-in"). No PATH lookup.
//                                     Its input must stay open: if it ends before the answer, the client
//                                     has gone, and the worker stops the solver and exits without a result.
var v1 = args is ["--protocol-v1"];
var v2 = ParseV2(args);
if (!v1 && v2 == null) { return 2; }
using var deadline = new CancellationTokenSource(TimeSpan.FromSeconds(30));
try {
  var input = Console.OpenStandardInput();
  var request = await Protocol.ReadAsync<Request>(input, deadline.Token)
    ?? throw new ProtocolException("Missing request");
  Protocol.Validate(request);
  if (request.Version != (v1 ? Protocol.Version : Protocol.SourceVersion)) {
    throw new ProtocolException("Request version does not match the worker mode");
  }
  var output = Console.OpenStandardOutput();
  if (v1) {
    if (await Protocol.ReadAsync<Request>(input, deadline.Token) != null) {
      throw new ProtocolException("Only one request is permitted");
    }
    var sequence = 0;
    foreach (var obligation in request.Obligations) {
      await Protocol.WriteAsync(output, new Response(Protocol.Version, request.RequestId, request.UnitId,
        sequence++, "result", obligation, Outcome.Unsupported, 0), deadline.Token);
    }
    await Protocol.WriteAsync(output, new Response(Protocol.Version, request.RequestId, request.UnitId,
      sequence, "complete", null, Outcome.Unsupported, request.Obligations.Length), deadline.Token);
    return 1;
  }
  var reuse = Environment.GetEnvironmentVariable(Protocol.WorkerSessionVariable) == "1";
  var served = 0;
  do {
    var sequenceV2 = 0;
    async Task SendV2(string kind, string? obligation, Outcome outcome, int completed, long? resources = null,
      int? returnPath = null) {
      using var outputDeadline = new CancellationTokenSource(TimeSpan.FromSeconds(30));
      await Protocol.WriteAsync(output, new Response(Protocol.SourceVersion, request.RequestId, request.UnitId,
        sequenceV2++, kind, obligation, outcome, completed, resources, returnPath), outputDeadline.Token);
    }

    // Monitor the pipe while B3 works, even while it is away from the solver. A reusable worker
    // keeps this read pending after it answers, and consumes it as the next request while idle.
    using var abandoned = new CancellationTokenSource();
    Task<Request?>? next = null;
    if (reuse) {
      next = Task.Run(() => Protocol.ReadAsync<Request>(input, CancellationToken.None));
    } else {
      _ = Task.Run(async () => {
        try { await input.ReadAsync(new byte[1]); } finally { await abandoned.CancelAsync(); }
      });
    }
    var verification = B3Runner.VerifyAsync(request.Source!, request.UnitId, v2!.Value.Solver,
      v2.Value.Options, abandoned.Token, request.ReportProgress
        ? () => {
          // Stopping the solver completes its goal, too, which is not progress.
          if (abandoned.IsCancellationRequested) { return; }
          SendV2("goal-completed", null, Outcome.Unknown, 0).GetAwaiter().GetResult();
        }
        : null);
    if (next != null && await Task.WhenAny(next, verification) == next) {
      // The input ended or advanced while a request was active. Let the worker stop its solver
      // before exiting, including when the input reader itself failed.
      await abandoned.CancelAsync();
      try { await next; } finally { await verification; }
    }
    var (result, diagnostics, solverIntact) = await verification;
    abandoned.Token.ThrowIfCancellationRequested();
    var ready = reuse && ++served < Protocol.MaxWorkerRequests && solverIntact &&
                result.Outcome is Outcome.Proved or Outcome.Failed;
    if (!ready) {
      Console.Error.WriteLine($"B3 unit {request.UnitId}: {result.Outcome}: {result.Reason}");
      if (diagnostics.Length != 0) { Console.Error.Write(diagnostics); }
    }
    await SendV2("result", request.UnitId, result.Outcome, 0, result.ResourceCount, result.ReturnPath);
    await SendV2(ready ? Protocol.WorkerReady : "complete", null, result.Outcome, 1);
    if (!ready) { return result.Outcome == Outcome.Proved ? 0 : 1; }

    var nextRequest = await next!;
    if (nextRequest == null) { return 0; }
    request = nextRequest;
    Protocol.Validate(request);
    if (request.Version != Protocol.SourceVersion) {
      throw new ProtocolException("Request version does not match the worker mode");
    }
  } while (true);
} catch (Exception) {
  // Exception text can contain arbitrary peer data. Keep the executable diagnostic fixed and bounded.
  Console.Error.WriteLine("B3 transport request failed");
  return 2;
}

static (SolverCommand Solver, SolverOptions Options)? ParseV2(string[] args) {
  if (args is not ["--protocol-v2", ..]) { return null; }
  string? solver = null;
  var solverArguments = new List<string>();
  long? rlimit = null;
  TimeSpan? deadline = null;
  for (var i = 1; i < args.Length; i += 2) {
    if (i + 1 >= args.Length) { return null; }
    var value = args[i + 1];
    switch (args[i]) {
      case "--solver" when solver == null && Path.IsPathFullyQualified(value):
        solver = value;
        break;
      case "--solver-arg":
        solverArguments.Add(value);
        break;
      case "--rlimit" when rlimit == null && long.TryParse(value, out var limit) && limit > 0:
        rlimit = limit;
        break;
      case "--goal-deadline-seconds" when deadline == null && int.TryParse(value, out var seconds) && seconds is > 0 and <= 3600:
        deadline = TimeSpan.FromSeconds(seconds);
        break;
      default:
        return null;
    }
  }
  if (solver == null) { return null; }
  var goalLimit = deadline ?? TimeSpan.FromSeconds(120);
  // Give Z3 time to return its timeout and finish the scope exchange. Keep the independent
  // wall-clock cap for a solver that ignores its timeout or stalls during the exchange.
  var exchangeDeadline = TimeSpan.FromSeconds(Math.Min(goalLimit.TotalSeconds + 5, 3600));
  return (new SolverCommand(solver, solverArguments.Count == 0 ? ["-in"] : solverArguments),
    new SolverOptions(exchangeDeadline, rlimit, TimeoutMilliseconds: (int)goalLimit.TotalMilliseconds));
}
