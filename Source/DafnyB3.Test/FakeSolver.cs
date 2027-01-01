using System.Diagnostics;
using System.Text;

/// <summary>
/// An adversarial SMT-LIB peer for the solver shim. It answers like Z3 with :print-success, except for the
/// single fault its mode names. It is a test fixture only and never part of a shipped assembly.
/// </summary>
public static class FakeSolver {
  public static async Task<int> RunAsync(string mode, string[] rest) {
    if (mode == "second-start") {
      var previous = File.ReadAllLines(rest[0]).Length;
      File.AppendAllText(rest[0], Environment.ProcessId + "\n");
      mode = previous == 1 ? rest[1] : "success";
      rest = rest[2..];
    }
    var stdout = Console.OpenStandardOutput();
    var stdin = new StreamReader(Console.OpenStandardInput(), new UTF8Encoding(false));
    StreamWriter? record = mode is "record" or "slow-record" ? new StreamWriter(rest[0]) { AutoFlush = true } : null;
    var echoes = 0;
    var checks = 0;
    string? lastNonce = null;
    string? firstNonce = null;
    var timeoutConfigured = false;

    async Task Write(string text) {
      var bytes = Encoding.UTF8.GetBytes(text);
      await stdout.WriteAsync(bytes);
      await stdout.FlushAsync();
    }
    Task Line(string text) => Write(text + "\n");

    if (mode == "stale-startup") { await Line("unsat"); }
    // A solver that takes a while to load before it reads its first command, as on a loaded host.
    if (mode is "slow-startup" or "slow-hang-check") { await Task.Delay(1500); }
    if (mode == "stderr-flood") { await Console.OpenStandardError().WriteAsync(new byte[1024 * 1024]); }
    if (mode == "tree") {
      using var child = Process.Start(new ProcessStartInfo(Environment.ProcessPath!) {
        ArgumentList = { typeof(FakeSolver).Assembly.Location, "hang-child" }, UseShellExecute = false
      })!;
      // Write and rename, so that a test that waits for the file never reads it empty.
      File.WriteAllText(rest[0] + ".new", $"{Environment.ProcessId},{child.Id}");
      File.Move(rest[0] + ".new", rest[0], overwrite: true);
    }

    if (mode is "late-stderr" or "held-stderr") {
      var child = Process.Start(new ProcessStartInfo(Environment.ProcessPath!) {
        ArgumentList = { typeof(FakeSolver).Assembly.Location, mode + "-child" }, UseShellExecute = false,
        RedirectStandardInput = true, RedirectStandardOutput = true
      })!;
      if (await child.StandardOutput.ReadLineAsync() != "ready") { return 2; }
    }

    while (await stdin.ReadLineAsync() is { } command) {
      record?.WriteLine(command);
      // Says who it is once it has answered a check: from then on, B3 may compute without it.
      if (mode == "pid-after-check" && checks == 1 && command == "(pop 1)") {
        File.WriteAllText(rest[0], $"{Environment.ProcessId}");
      }
      if (command.StartsWith("(echo \"")) {
        var nonce = command["(echo \"".Length..^2];
        echoes++;
        if (mode == "slow-record") { await Task.Delay(300); }
        if (mode == "reorder" && lastNonce == "reordered") { await Line("unsat"); lastNonce = nonce; continue; }
        firstNonce ??= nonce;
        lastNonce = nonce;
        if (mode == "stale-echo") { await Line(firstNonce); continue; }
        await Line(mode == "quoted-echo" ? $"\"{nonce}\"" : mode == "wrong-echo" ? nonce + "x" : nonce);
        continue;
      }
      if (command == "(check-sat)") {
        checks++;
        switch (mode) {
          // A check that takes the given time; paced-timeout then reports a timeout, paced-incomplete an incomplete
          // search, which leaves the session usable.
          case "paced-timeout": case "paced-incomplete":
            if (!timeoutConfigured) { return 2; }
            await Task.Delay(int.Parse(rest[0]));
            await File.AppendAllTextAsync(rest[1], "timeout\n");
            break;
          case "hang-check": case "slow-hang-check": case "tree": await Task.Delay(Timeout.Infinite); break;
          case "eof-check": return 0;
          case "truncated": await Write("(error \"abc"); return 0;
          case "truncated-atom": await Write("uns"); return 0;
          case "reorder": {
            // Answer with the next sync's nonce, then answer that sync with the check-sat result.
            var parts = lastNonce!.Split('_');
            await Line(string.Join('_', parts[..^1]) + "_" + (int.Parse(parts[^1]) + 1));
            lastNonce = "reordered";
            continue;
          }
        }
        var answer = mode switch {
          "sat" => "sat",
          "limit-then-canceled-push" or "limit-then-canceled-pop" or "incomplete-then-unsat" when checks == 1 => "unknown",
          "unknown-incomplete" or "unknown-timeout" or "paced-timeout" or "paced-incomplete" or "unknown-canceled" or
            "cancel-every-check" => "unknown",
          "unknown-memout" => "unknown", "malformed-reason" => "unknown", "unknown-error" => "unknown",
          "unsat-string" => "\"unsat\"", "unsat-quoted" => "|unsat|", "unsat-upper" => "UNSAT", "unsat-list" => "(unsat)",
          "unsat-paren" => "unsat)", "unsat-adjacent" => "unsat|x|", "control" => "\u0001",
          "duplicate-unsat" => "unsat\nunsat", "error-after-unsat" => "unsat\n(error \"late\")",
          "error-check" => "(error \"line 1: unknown constant\")", "success-check" => "success",
          "oversized" => new string('a', 2 << 20), "deep" => new string('(', 100) + new string(')', 100),
          "invalid-utf8" => "(error \"ÿ\")",
          "commented" => "; a comment with ) and \" and (error \"x\")\n  unsat ; trailing comment )",
          _ => "unsat"
        };
        if (mode == "invalid-utf8") { await stdout.WriteAsync(new byte[] { (byte)'"', 0xff, (byte)'"', 10 }); continue; }
        await Line(answer);
        continue;
      }
      if (command == "(get-info :reason-unknown)") {
        await Line(mode switch {
          "unknown-incomplete" or "paced-incomplete" => "(:reason-unknown \"(incomplete quantifiers)\")",
          "unknown-timeout" or "paced-timeout" => "(:reason-unknown \"timeout\")",
          "unknown-canceled" => "(:reason-unknown |canceled|)",
          "limit-then-canceled-push" or "cancel-every-check" => "(:reason-unknown \"canceled\")",
          "limit-then-canceled-pop" => "(:reason-unknown \"timeout\")",
          "incomplete-then-unsat" => "(:reason-unknown \"(incomplete quantifiers)\")",
          "unknown-memout" => "(:reason-unknown memout)",
          "unknown-error" => "(error \"no reason\")",
          _ => "(:reason-unknown)"
        });
        continue;
      }
      if (command == "(get-info :all-statistics)") {
        await Line(mode switch {
          "record" => "(:memory 42.0 :rlimit-count 3000000001 :num-allocs 1)",
          "no-counter" => "(:memory 42.0)",
          "bad-counter" => "(:rlimit-count -1)",
          "zero-counter" => "(:rlimit-count 0)",
          _ => "unsupported"
        });
        continue;
      }
      var response = "success";
      if (command.StartsWith("(assert (not ")) {
        if (mode == "omit-goal-ack") { continue; }
        if (mode == "error-goal") { response = "(error \"goal rejected\")"; }
        if (mode == "rlimit-goal") { response = "(error \"line 4 column 0: max. resource limit exceeded\")"; }
      } else if (command == "(push 1)") {
        if (mode == "canceled-push" || mode == "limit-then-canceled-push" && checks != 0) {
          response = "(error \"line 1330 column 7: push canceled\")";
        }
        if (mode == "error-push") { response = "(error \"push\")"; }
        if (mode == "rlimit-push") { response = "(error \"line 3 column 7: max. resource limit exceeded\")"; }
        if (mode == "rlimit-push-extra") { response = "(error \"line 3 column 7: max. resource limit exceeded\" x)"; }
        if (mode == "rlimit-push-symbol") { response = "(error |line 3 column 7: max. resource limit exceeded|)"; }
        if (mode == "rlimit-push-truncated") { await Write("(error \"line 3 column 7: max. resource limit exc"); return 0; }
        if (mode == "stale-push") { response = "success\nunsat"; }
        if (mode == "omit-push-ack") { continue; }
      } else if (command == "(pop 1)") {
        if (mode == "limit-then-canceled-pop" && checks != 0) {
          response = "(error \"line 1330 column 7: pop canceled\")";
        }
        if (mode == "error-pop") { response = "(error \"pop\")"; }
        if (mode == "omit-pop-ack") { continue; }
      } else if (command.StartsWith("(declare-")) {
        if (mode == "error-decl") { response = "(error \"declaration\")"; }
        if (mode == "duplicate-success") { response = "success\nsuccess"; }
        if (mode == "unsupported-decl") { response = "unsupported"; }
      } else if (command.StartsWith("(assert ")) {
        if (mode == "error-assert") { response = "(error \"assertion\")"; }
      } else if (command == "(set-option :print-success true)") {
        if (mode == "error-print-success") { response = "(error \"print-success\")"; }
        if (mode == "silent-startup") { continue; }
      } else if (command.StartsWith("(set-option :rlimit")) {
        if (mode == "error-rlimit") { response = "(error \"rlimit\")"; }
      } else if (mode.StartsWith("paced-") && command == $"(set-option :timeout {rest[2]})") {
        timeoutConfigured = true;
      } else if (command == "(exit)") {
        if (mode == "trailing-exit") { await Line("success\nunsat"); return 0; }
        await Line("success");
        return mode == "exit-nonzero" ? 1 : 0;
      }
      await Line(response);
    }
    return mode == "exit-nonzero" ? 1 : 0;
  }
}
