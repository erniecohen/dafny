using System.Diagnostics;
using System.Globalization;
using System.Text;

namespace DafnyB3.Solver;

public sealed record SolverCommand(string Executable, IReadOnlyList<string> Arguments);

/// <summary>
/// Limits for one session. <see cref="CommandDeadline"/> is a wall-clock safety cap on each exchange,
/// including a check; <see cref="ResourceLimit"/> and <see cref="TimeoutMilliseconds"/> are passed to the
/// solver as options, so that the solver itself reports a limit as <c>unknown</c>.
/// <see cref="StartupDeadline"/> caps the startup handshake instead, which also waits for the solver process
/// to load and begin reading; when it is null, the startup handshake has the <see cref="CommandDeadline"/>.
/// </summary>
public sealed record SolverOptions(TimeSpan CommandDeadline, long? ResourceLimit = null, int? TimeoutMilliseconds = null,
  int MaxResponseBytes = SmtReader.DefaultMaxBytes, int MaxDepth = SmtReader.DefaultMaxDepth,
  TimeSpan? StartupDeadline = null);

/// <summary>
/// The verdict for one goal. <see cref="Outcome.Proved"/> means: the session was aligned, the push and the
/// assertion of exactly <see cref="SubmittedAssertion"/> were acknowledged, the check-sat that followed was
/// answered by the exact atom <c>unsat</c>, and the transcript was still aligned after the answer and the pop.
/// </summary>
public sealed record GoalResult(string GoalId, Outcome Outcome, string? SubmittedAssertion, string? Reason) {
  public bool Interrupted => Outcome is Outcome.Timeout or Outcome.ResourceLimit ||
    Outcome == Outcome.Unknown && Reason?.Contains("canceled", StringComparison.OrdinalIgnoreCase) == true;
}

/// <summary>A session failure. <see cref="ResourceLimit"/> marks one where the solver reported the resource limit the
/// session configured as exhausted, which also ends the session.</summary>
public class SolverException(string message, bool resourceLimit = false) : IOException(message) {
  public bool ResourceLimit => resourceLimit;
}

/// <summary>Z3 explicitly rejected a command because it was in a canceled state.</summary>
public sealed class SolverInterruptedException(Outcome outcome) : SolverException("Solver canceled") {
  public Outcome Outcome { get; } = outcome;
}

/// <summary>
/// A lock-step SMT-LIB session with one solver process. Every command but <c>check-sat</c>, <c>echo</c> and
/// <c>get-info</c> must be acknowledged by exactly <c>success</c> (<c>:print-success</c>); an echo of a fresh
/// nonce brackets each check so that a stale, duplicated, missing or reordered response misaligns the
/// transcript and is caught. Any failure poisons the session: it kills the solver, and every later call fails.
/// Only <see cref="CheckGoalAsync"/> can produce <see cref="Outcome.Proved"/>, and only as described on
/// <see cref="GoalResult"/>. A caller must also require <see cref="CloseAsync"/> to succeed before it
/// reports any proof from the session. A session runs one exchange at a time: a call made while another
/// is in flight sends nothing, poisons the session and fails, so overlapping goals can never share a scope.
/// </summary>
public sealed class SolverSession : IAsyncDisposable {
  public const int MaxStandardErrorBytes = 8192;
  private const int MaxGoalIdLength = 128;

  private static readonly HashSet<string> DeclarationCommands = new(StringComparer.Ordinal) {
    "declare-sort", "define-sort", "declare-const", "declare-fun", "define-fun", "define-fun-rec",
    "define-funs-rec", "declare-datatype", "declare-datatypes"
  };
  private static readonly SAtom Success = new("success");
  // Options a client may set after start: they steer the search, not the transcript or the limits.
  private static readonly HashSet<string> ConfigurableOptions = new(StringComparer.Ordinal) {
    ":produce-models", ":auto_config", ":smt.mbqi"
  };

  private readonly Process process;
  private readonly SolverOptions options;
  private readonly SmtReader reader;
  private readonly Stream input;
  private readonly Task<(string Text, bool Truncated)> drain;
  private readonly CancellationTokenSource lifetime = new();
  private readonly List<GoalResult> results = new();
  private readonly string sessionNonce = Guid.NewGuid().ToString("N");
  // Held for the whole of one exchange; taken only without waiting, so an overlapping call is detected.
  private readonly SemaphoreSlim exchangeGate = new(1, 1);
  // The persistent context is the startup commands and all client scopes, declarations and
  // assertions, in order. Goal scopes and nonce exchanges are local to a process.
  private readonly List<(string Text, byte[] Bytes, int DepthChange)> preamble = new();
  private int startupCommands;
  private int syncCounter;
  private int depth;
  private volatile bool poisoned;
  private volatile bool exhausted;
  private volatile bool closed;
  private int disposed;

  public bool Poisoned => poisoned;
  /// <summary>The number of client scopes opened by <see cref="PushAsync"/> and not yet popped.</summary>
  public int Depth => Volatile.Read(ref depth);

  private SolverSession(Process process, SolverOptions options) {
    this.process = process;
    this.options = options;
    input = process.StandardInput.BaseStream;
    reader = new SmtReader(process.StandardOutput.BaseStream, options.MaxResponseBytes, options.MaxDepth);
    drain = DrainAsync(process.StandardError.BaseStream, lifetime.Token);
  }

  public static async Task<SolverSession> StartAsync(SolverCommand command, SolverOptions options,
    CancellationToken cancellationToken = default) {
    if (options.CommandDeadline <= TimeSpan.Zero || options.CommandDeadline > TimeSpan.FromHours(1) ||
        options.StartupDeadline is { } startup && (startup <= TimeSpan.Zero || startup > TimeSpan.FromHours(1)) ||
        options.ResourceLimit is <= 0 || options.TimeoutMilliseconds is <= 0 ||
        options.MaxResponseBytes <= 0 || options.MaxDepth <= 0) {
      throw new ArgumentOutOfRangeException(nameof(options));
    }
    var process = new Process {
      StartInfo = new ProcessStartInfo(command.Executable) {
        UseShellExecute = false, CreateNoWindow = true,
        RedirectStandardInput = true, RedirectStandardOutput = true, RedirectStandardError = true
      }
    };
    foreach (var argument in command.Arguments) { process.StartInfo.ArgumentList.Add(argument); }
    try {
      if (!process.Start()) { throw new SolverException("Solver did not start"); }
    } catch {
      process.Dispose();
      throw;
    }
    var session = new SolverSession(process, options);
    try {
      await session.RunAsync(async token => {
        await session.PreambleCommandAsync("(set-option :print-success true)", token);
        if (options.ResourceLimit is { } rlimit) { await session.PreambleCommandAsync($"(set-option :rlimit {rlimit})", token); }
        if (options.TimeoutMilliseconds is { } ms) { await session.PreambleCommandAsync($"(set-option :timeout {ms})", token); }
        await session.SyncAsync(token);
        return 0;
      }, cancellationToken, options.StartupDeadline ?? options.CommandDeadline);
      session.startupCommands = session.preamble.Count;
    } catch {
      await session.DisposeAsync();
      throw;
    }
    return session;
  }

  /// <summary>Submits one declaration or definition command and requires its acknowledgement.</summary>
  public Task DeclareAsync(string command, CancellationToken cancellationToken = default) {
    var parsed = Parse(command);
    if (parsed is not SList { Items: [SAtom head, ..] } || !DeclarationCommands.Contains(head.Text)) {
      throw new ArgumentException("Not a declaration command", nameof(command));
    }
    return RunAsync(token => PreambleCommandAsync(parsed.ToString(), token), cancellationToken);
  }

  /// <summary>
  /// Submits <c>(set-logic L)</c> or <c>(set-option K V)</c> for an option that steers the search
  /// (<c>:produce-models</c>, <c>:auto_config</c>, <c>:smt.mbqi</c>) and requires its acknowledgement.
  /// The session's own options (<c>:print-success</c> and its limits) cannot be changed.
  /// </summary>
  public Task ConfigureAsync(string command, CancellationToken cancellationToken = default) {
    var parsed = Parse(command);
    var allowed = parsed switch {
      SList { Items: [SAtom { Text: "set-logic" }, SAtom] } => true,
      SList { Items: [SAtom { Text: "set-option" }, SAtom option, SAtom] } => ConfigurableOptions.Contains(option.Text),
      _ => false
    };
    if (!allowed) {
      throw new ArgumentException("Not a permitted configuration command", nameof(command));
    }
    return RunAsync(token => PreambleCommandAsync(parsed.ToString(), token), cancellationToken);
  }

  /// <summary>Opens a client scope with an acknowledged <c>(push 1)</c>.</summary>
  public Task PushAsync(CancellationToken cancellationToken = default) =>
    RunAsync(token => PreambleCommandAsync("(push 1)", token, 1), cancellationToken);

  /// <summary>Closes the innermost client scope with an acknowledged <c>(pop 1)</c>. Popping with no
  /// client scope open is a client error: it poisons the session.</summary>
  public Task PopAsync(CancellationToken cancellationToken = default) =>
    RunAsync(token => PreambleCommandAsync("(pop 1)", token, -1), cancellationToken);

  /// <summary>Asserts one background term in the current scope and requires its acknowledgement.</summary>
  public Task AssertAsync(string term, CancellationToken cancellationToken = default) {
    var parsed = Parse(term);
    return RunAsync(token => PreambleCommandAsync($"(assert {parsed})", token), cancellationToken);
  }

  /// <summary>Replays a retired session's context into this newly started session and checks the wire
  /// bytes, including the startup settings. The caller must discard this session if replay fails.</summary>
  public async Task ReplayPreambleAsync(SolverSession retired, CancellationToken cancellationToken) {
    if (preamble.Count != startupCommands || syncCounter != 1) {
      throw new SolverException("Preamble replay requires a fresh session");
    }
    for (var i = retired.startupCommands; i < retired.preamble.Count; i++) {
      var (text, _, depthChange) = retired.preamble[i];
      await RunAsync(token => PreambleCommandAsync(text, token, depthChange), cancellationToken);
    }
    if (preamble.Count != retired.preamble.Count ||
        !preamble.Zip(retired.preamble).All(pair => pair.First.Bytes.AsSpan().SequenceEqual(pair.Second.Bytes))) {
      throw new SolverException("Replayed solver preamble differs from the original");
    }
  }

  /// <summary>
  /// Checks one goal in its own scope: push, assert its negation, check-sat, pop. Solver-side failures
  /// return a non-proof outcome and poison the session; they never throw past this call.
  /// </summary>
  public async Task<GoalResult> CheckGoalAsync(string goalId, string goalTerm, CancellationToken cancellationToken = default) {
    if (goalId is not { Length: > 0 and <= MaxGoalIdLength } ||
        !goalId.All(c => char.IsAsciiLetterOrDigit(c) || c is '_' or '-' or '.' or ':')) {
      throw new ArgumentException("Invalid goal identity", nameof(goalId));
    }
    var negated = $"(assert (not {Parse(goalTerm)}))";
    if (poisoned || closed) { throw Unusable(); }
    GoalResult result;
    GoalResult? interrupted = null;
    try {
      result = await RunAsync(async token => {
        await SyncAsync(token);
        await CommandAsync("(push 1)", token);
        await CommandAsync(negated, token);
        await SyncAsync(token);
        await SendAsync("(check-sat)", token);
        var answer = await ReadAsync(token);
        var (outcome, reason) = answer switch {
          SAtom { Text: "unsat" } => (Outcome.Proved, (string?)null),
          SAtom { Text: "sat" } => (Outcome.Failed, null),
          SAtom { Text: "unknown" } => await ReasonUnknownAsync(token),
          _ => throw Error(answer, "Unexpected check-sat response")
        };
        var goal = new GoalResult(goalId, outcome, negated, reason);
        if (goal.Interrupted) { interrupted = goal; }
        await SyncAsync(token);
        await CommandAsync("(pop 1)", token);
        await SyncAsync(token);
        return goal;
      }, cancellationToken);
    } catch (OperationCanceledException) when (cancellationToken.IsCancellationRequested) {
      result = new GoalResult(goalId, Outcome.Cancelled, negated, "Cancelled");
    } catch (OperationCanceledException) {
      result = interrupted ?? new GoalResult(goalId, Outcome.Timeout, negated, "Solver exchange exceeded its deadline");
    } catch (SolverInterruptedException error) {
      result = interrupted ?? new GoalResult(goalId, error.Outcome, negated, "canceled");
    } catch (SolverException exhaustion) when (exhaustion.ResourceLimit) {
      result = interrupted ?? new GoalResult(goalId, Outcome.ResourceLimit, negated, exhaustion.Message);
    } catch (Exception) {
      result = new GoalResult(goalId, Outcome.ToolError, negated, "Solver session failed");
    }
    lock (results) { results.Add(result); }
    return result;
  }

  /// <summary>
  /// Ends the session: <c>(exit)</c> must be acknowledged, followed by end of output and exit status zero.
  /// Returns every goal result, in order. Throws, and reports no result, for a poisoned session.
  /// </summary>
  public async Task<IReadOnlyList<GoalResult>> CloseAsync(CancellationToken cancellationToken = default) {
    await RunAsync(async token => {
      await CommandAsync("(exit)", token);
      if (await reader.ReadAsync(token) is { } trailing) { throw Error(trailing, "Trailing solver output"); }
      input.Close();
      await process.WaitForExitAsync(token);
      if (process.ExitCode != 0) { throw new SolverException("Solver exited unsuccessfully"); }
      return 0;
    }, cancellationToken);
    closed = true;
    // The solver has exited, but its last diagnostics may still be on their way from the pipe. Disposal cancels
    // the drain, so wait (bounded, as a surviving descendant can hold the pipe open) for it to end first.
    await StandardErrorAsync();
    await DisposeAsync();
    lock (results) { return results.ToArray(); }
  }

  /// <summary>Samples the cumulative Z3 counter once, after all goals. A missing counter is unavailable.</summary>
  public Task<long?> GetResourceCountAsync(CancellationToken cancellationToken = default) =>
    RunAsync<long?>(async token => {
      await SyncAsync(token);
      await SendAsync("(get-info :all-statistics)", token);
      var response = await ReadAsync(token);
      await SyncAsync(token);
      if (response is SList { Items: var items }) {
        for (var i = 0; i + 1 < items.Count; i += 2) {
          if (items[i] is SAtom { Text: ":rlimit-count" } &&
              items[i + 1] is SAtom value &&
              long.TryParse(value.Text, NumberStyles.None, CultureInfo.InvariantCulture, out var count) && count > 0) {
            return count;
          }
        }
      }
      return null;
    }, cancellationToken);

  /// <summary>The retained (bounded) solver standard error, for diagnostics only.</summary>
  public async Task<(string Text, bool Truncated)> StandardErrorAsync() {
    try { return await drain.WaitAsync(TimeSpan.FromSeconds(5)); }
    catch (Exception) { return ("", true); }
  }

  public async ValueTask DisposeAsync() {
    if (Interlocked.Exchange(ref disposed, 1) != 0) { return; }
    if (!closed) { poisoned = true; }
    lifetime.Cancel();
    try {
      if (!process.HasExited) { process.Kill(entireProcessTree: true); }
    } catch (InvalidOperationException) { /* Already exited. */ }
    // An exchange still in flight fails now that the solver is killed and the lifetime is cancelled; let it
    // unwind before the process and the token source it uses are disposed. The gate is never released again.
    try { await exchangeGate.WaitAsync(TimeSpan.FromSeconds(5)); } catch (Exception) { /* Bounded. */ }
    try {
      using var reap = new CancellationTokenSource(TimeSpan.FromSeconds(5));
      await process.WaitForExitAsync(reap.Token);
    } catch (OperationCanceledException) { /* Bounded reap. */ }
    try { await drain.WaitAsync(TimeSpan.FromSeconds(5)); } catch (Exception) { /* Observed. */ }
    process.Dispose();
    lifetime.Dispose();
  }

  private static SExpr Parse(string text) {
    try { return SmtReader.ParseCommand(text); }
    catch (SmtSyntaxException) { throw new ArgumentException("Expected exactly one well-formed S-expression"); }
  }

  // Runs one exchange under the per-exchange deadline (or the given one, for the startup handshake). Any
  // exception poisons and kills the session. An overlapping call sends nothing: it poisons the session, which
  // fails the exchange in flight too.
  private async Task<T> RunAsync<T>(Func<CancellationToken, Task<T>> exchange, CancellationToken cancellationToken,
    TimeSpan? deadlineOverride = null) {
    if (poisoned || closed) { throw Unusable(); }
    if (!exchangeGate.Wait(0)) {
      Poison();
      throw new SolverException("Overlapping solver exchanges");
    }
    try {
      using var deadline = CancellationTokenSource.CreateLinkedTokenSource(cancellationToken, lifetime.Token);
      deadline.CancelAfter(deadlineOverride ?? options.CommandDeadline);
      return await exchange(deadline.Token);
    } catch {
      Poison();
      throw;
    } finally {
      exchangeGate.Release();
    }
  }

  private void Poison() {
    poisoned = true;
    try { lifetime.Cancel(); } catch (ObjectDisposedException) { /* Already disposed. */ }
    try { if (!process.HasExited) { process.Kill(entireProcessTree: true); } }
    catch (InvalidOperationException) { /* Already exited or disposed. */ }
  }

  private async Task RunAsync(Func<CancellationToken, Task> exchange, CancellationToken cancellationToken) =>
    await RunAsync(async token => { await exchange(token); return 0; }, cancellationToken);

  private static byte[] EncodeCommand(string command) => Encoding.UTF8.GetBytes(command + "\n");

  private Task SendAsync(string command, CancellationToken token) => SendAsync(EncodeCommand(command), token);

  private async Task SendAsync(byte[] bytes, CancellationToken token) {
    await input.WriteAsync(bytes, token);
    await input.FlushAsync(token);
  }

  private async Task<SExpr> ReadAsync(CancellationToken token) =>
    await reader.ReadAsync(token) ?? throw new SolverException("Solver output ended");

  private async Task PreambleCommandAsync(string command, CancellationToken token, int depthChange = 0) {
    if (depth + depthChange < 0) { throw new SolverException("Pop without an open scope"); }
    var bytes = EncodeCommand(command);
    // Include a client command that the old process rejected as canceled: the new process must
    // acknowledge it before checking a goal, just as if the interruption had never happened.
    preamble.Add((command, bytes, depthChange));
    await CommandAsync(bytes, token);
    depth += depthChange;
  }

  private Task CommandAsync(string command, CancellationToken token) => CommandAsync(EncodeCommand(command), token);

  private async Task CommandAsync(byte[] bytes, CancellationToken token) {
    await SendAsync(bytes, token);
    var response = await ReadAsync(token);
    if (!Success.Equals(response)) { throw Error(response, "Command was not acknowledged"); }
  }

  // An echo of a fresh nonce must come back exactly as the next response (Z3 prints it without quotes).
  private async Task SyncAsync(CancellationToken token) {
    var nonce = $"b3_sync_{sessionNonce}_{syncCounter++}";
    await SendAsync($"(echo \"{nonce}\")", token);
    var response = await ReadAsync(token);
    var echoed = response switch { SAtom atom => atom.Text, SString text => text.Text, _ => null };
    if (echoed != nonce) {
      throw Error(response, "Solver transcript is misaligned");
    }
  }

  private async Task<(Outcome, string?)> ReasonUnknownAsync(CancellationToken token) {
    await SendAsync("(get-info :reason-unknown)", token);
    var response = await ReadAsync(token);
    var reason = response is SList { Items: [SAtom { Text: ":reason-unknown" }, var value] }
      ? value switch { SString literal => literal.Text, SAtom atom => atom.Text, SQuoted quoted => quoted.Text, _ => null }
      : null;
    if (reason == null) { throw Error(response, "Malformed reason-unknown response"); }
    var text = reason.ToLowerInvariant();
    var outcome =
      text.Contains("timeout") ? Outcome.Timeout :
      text.Contains("memout") || text.Contains("memory") || text.Contains("resource") || text.Contains("rlimit")
        ? Outcome.ResourceLimit :
      // Z3 reports an exhausted :rlimit as "canceled"; attribute it only to a limit this session configured.
      text.Contains("canceled") ? CanceledOutcome :
      Outcome.Unknown;
    return (outcome, reason.Length > 256 ? reason[..256] : reason);
  }

  private Outcome CanceledOutcome =>
    options.ResourceLimit != null ? Outcome.ResourceLimit :
    options.TimeoutMilliseconds != null ? Outcome.Timeout : Outcome.Unknown;

  // Z3 answers a command that exhausts the :rlimit, a check-sat aside, with exactly
  // (error "<position>: max. resource limit exceeded"). A push can do so: it internalizes the pending assertions.
  private const string ResourceLimitError = ": max. resource limit exceeded";

  private SolverException Error(SExpr response, string message) {
    if (options.ResourceLimit != null &&
        response is SList { Items: [SAtom { Text: "error" }, SString { Text: var text }] } &&
        text.EndsWith(ResourceLimitError, StringComparison.Ordinal)) {
      exhausted = true;
      return new SolverException("Solver exhausted its resource limit", resourceLimit: true);
    }
    if (response is SList { Items: [SAtom { Text: "error" }, SString { Text: var diagnostic }] }) {
      // Z3 prefixes command errors with a source location (for example, "line 1330 column 7: ").
      var separator = diagnostic.IndexOf(": ", StringComparison.Ordinal);
      var detail = separator >= 0 && diagnostic.StartsWith("line ", StringComparison.Ordinal)
        ? diagnostic[(separator + 2)..] : diagnostic;
      if (detail is "canceled" or "push canceled" or "pop canceled") {
        return new SolverInterruptedException(CanceledOutcome);
      }
    }
    return new SolverException(response is SList { Items: [SAtom { Text: "error" }, ..] }
      ? "Solver reported an error" : message);
  }

  // A session that ended at its resource limit still fails every later call, and says why.
  private SolverException Unusable() => exhausted
    ? new SolverException("Solver session ended at its resource limit", resourceLimit: true)
    : new SolverException("Solver session is not usable");

  private static async Task<(string, bool)> DrainAsync(Stream stream, CancellationToken token) {
    var retained = new MemoryStream();
    var buffer = new byte[4096];
    var truncated = false;
    int count;
    while ((count = await stream.ReadAsync(buffer, token)) != 0) {
      var keep = Math.Min(count, MaxStandardErrorBytes - (int)retained.Length);
      retained.Write(buffer, 0, keep);
      truncated |= keep != count;
    }
    return (Encoding.UTF8.GetString(retained.ToArray()), truncated);
  }
}
