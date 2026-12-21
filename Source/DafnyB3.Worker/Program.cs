using DafnyB3;
using DafnyB3.Solver;

// Explicitly invoked worker. One request per process; the exit status is never a proof result by itself.
//
//   --protocol-v1                     the transport scaffold: every obligation is Unsupported.
//   --protocol-v2 --solver PATH [--solver-arg A]... [--rlimit N] [--goal-deadline-seconds S]
//                                     verify one B3 procedure with the checked B3 snapshot, through a
//                                     hardened session on exactly that solver executable, started with
//                                     exactly those arguments (by default Z3's "-in"). No PATH lookup.
var v1 = args is ["--protocol-v1"];
var v2 = ParseV2(args);
if (!v1 && v2 == null) { return 2; }
using var deadline = new CancellationTokenSource(TimeSpan.FromSeconds(v1 ? 30 : 600));
try {
  var input = Console.OpenStandardInput();
  var request = await Protocol.ReadAsync<Request>(input, deadline.Token)
    ?? throw new ProtocolException("Missing request");
  Protocol.Validate(request);
  if (request.Version != (v1 ? Protocol.Version : Protocol.SourceVersion)) {
    throw new ProtocolException("Request version does not match the worker mode");
  }
  if (await Protocol.ReadAsync<Request>(input, deadline.Token) != null) {
    throw new ProtocolException("Only one request is permitted");
  }
  var output = Console.OpenStandardOutput();
  if (v1) {
    var sequence = 0;
    foreach (var obligation in request.Obligations) {
      await Protocol.WriteAsync(output, new Response(Protocol.Version, request.RequestId, request.UnitId,
        sequence++, "result", obligation, Outcome.Unsupported, 0), deadline.Token);
    }
    await Protocol.WriteAsync(output, new Response(Protocol.Version, request.RequestId, request.UnitId,
      sequence, "complete", null, Outcome.Unsupported, request.Obligations.Length), deadline.Token);
    return 1;
  }
  var (result, diagnostics) = await B3Runner.VerifyAsync(request.Source!, request.UnitId, v2!.Value.Solver,
    v2.Value.Options, deadline.Token);
  // Diagnostics go to standard error, which the client bounds. They are never parsed for a result.
  Console.Error.WriteLine($"B3 unit {request.UnitId}: {result.Outcome}: {result.Reason}");
  if (diagnostics.Length != 0) { Console.Error.Write(diagnostics); }
  await Protocol.WriteAsync(output, new Response(Protocol.SourceVersion, request.RequestId, request.UnitId,
    0, "result", request.UnitId, result.Outcome, 0, result.ResourceCount, result.ReturnPath), deadline.Token);
  await Protocol.WriteAsync(output, new Response(Protocol.SourceVersion, request.RequestId, request.UnitId,
    1, "complete", null, result.Outcome, 1), deadline.Token);
  return result.Outcome == Outcome.Proved ? 0 : 1;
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
  return (new SolverCommand(solver, solverArguments.Count == 0 ? ["-in"] : solverArguments),
    new SolverOptions(deadline ?? TimeSpan.FromSeconds(120), rlimit));
}
