using DafnyB3;
using Rune = Dafny.Rune;
using Text = Dafny.ISequence<Dafny.Rune>;

namespace OSProcesses;

/// <summary>
/// The worker's implementation of B3's native process handle (ThirdParty/B3/src/Util/OSProcesses.dfy).
/// It replaces the snapshot's raw pipe (target/cs/src/OSProcess.cs): B3 never starts a process here. Its
/// request for "z3 -in" is served by a <see cref="SolverBroker"/> on the worker's configured, explicit
/// solver; any other request fails. Failures are returned to B3 as Failure values, never as answers.
/// </summary>
public class OSProcessHandle {
  /// <summary>Set by the worker before it calls B3: opens one broker per engine B3 creates.</summary>
  internal static Func<SolverBroker>? OpenBroker;
  internal static readonly List<SolverBroker> Opened = new();

  private readonly Text executableName;
  private readonly SolverBroker broker;

  private OSProcessHandle(Text executableName, SolverBroker broker) {
    this.executableName = executableName;
    this.broker = broker;
  }

  public static Std.Wrappers._IResult<OSProcessHandle, Text> Create(Text executable, Text arguments) {
    try {
      if (executable.ToVerbatimString(false) != "z3" || arguments.ToVerbatimString(false) != "-in") {
        return Failed<OSProcessHandle>("Only the configured Z3 solver is supported");
      }
      var open = OpenBroker ?? throw new BrokerException("No solver is configured");
      var broker = open();
      lock (Opened) { Opened.Add(broker); }
      return Std.Wrappers.Result<OSProcessHandle, Text>.create_Success(new OSProcessHandle(executable, broker));
    } catch (Exception) {
      return Failed<OSProcessHandle>("The solver could not be started");
    }
  }

  public Text ExecutableName() => executableName;

  public Std.Wrappers._IResult<_System._ITuple0, Text> Send(Text command) {
    try {
      broker.Send(command.ToVerbatimString(false));
      return Std.Wrappers.Result<_System._ITuple0, Text>.create_Success(_System.Tuple0.create());
    } catch (Exception) {
      return Failed<_System._ITuple0>("The solver broker rejected a command");
    }
  }

  public Std.Wrappers._IResult<Std.Wrappers._IOption<Text>, Text> ReadLine() {
    try {
      var line = Dafny.Sequence<Rune>.UnicodeFromString(broker.ReadLine());
      return Std.Wrappers.Result<Std.Wrappers._IOption<Text>, Text>.create_Success(
        Std.Wrappers.Option<Text>.create_Some(line));
    } catch (Exception) {
      return Failed<Std.Wrappers._IOption<Text>>("The solver broker has no answer");
    }
  }

  private static Std.Wrappers._IResult<T, Text> Failed<T>(string message) =>
    Std.Wrappers.Result<T, Text>.create_Failure(Dafny.Sequence<Rune>.UnicodeFromString(message));
}
