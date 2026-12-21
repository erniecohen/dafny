#nullable enable
using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.IO;
using System.Linq;
using System.Runtime.CompilerServices;
using Microsoft.Boogie;
using Microsoft.Boogie.GraphUtil;

namespace DafnyB3.Backend;

/// <summary>
/// Boogie's reveal state at one check. Named commands edit the exceptions to the wildcard default.
/// </summary>
internal sealed record B3Availability(bool RevealByDefault, ImmutableHashSet<Function> Exceptions) {
  public static readonly B3Availability AllRevealed = new(true, []);

  /// <summary>The start of the pinned pruner's fold over a split's assertions (<c>Pruner.GetRevealedState</c>).</summary>
  public static readonly B3Availability AllHidden = new(false, []);

  public B3Availability Apply(HideRevealCmd command) {
    var reveal = command.Mode == HideRevealCmd.Modes.Reveal;
    return command.Function is { } function
      ? this with { Exceptions = reveal == RevealByDefault ? Exceptions.Remove(function) : Exceptions.Add(function) }
      : new B3Availability(reveal, []);
  }

  public bool Reveals(Function function) =>
    function.AlwaysRevealed || RevealByDefault != Exceptions.Contains(function);

  public bool SameAs(B3Availability other) =>
    RevealByDefault == other.RevealByDefault && Exceptions.SetEquals(other.Exceptions);

  /// <summary>
  /// What both states reveal. With the default reveal, the exceptions are hidden; with the default hide, they are
  /// revealed. The pinned analysis merges differing states by a union, which is at least this (see
  /// <see cref="MeetScopes"/>).
  /// </summary>
  public B3Availability Meet(B3Availability other) => (RevealByDefault, other.RevealByDefault) switch {
    (true, true) => new B3Availability(true, Exceptions.Union(other.Exceptions)),
    (false, false) => new B3Availability(false, Exceptions.Intersect(other.Exceptions)),
    (true, false) => new B3Availability(false, other.Exceptions.Except(Exceptions)),
    (false, true) => new B3Availability(false, Exceptions.Except(other.Exceptions))
  };

  /// <summary>
  /// The pinned merge of two states (<c>RevealedAnalysis.MergeStates</c>), at a join and over the assertions of a
  /// split. With equal defaults it takes the union of what is revealed. With different defaults it keeps the state
  /// that reveals by default and drops what the other one reveals, so it is not monotone: a state that reveals more
  /// can make the result reveal less. It reveals at least <see cref="Meet"/> of its arguments.
  /// </summary>
  public B3Availability Merge(B3Availability other) => (RevealByDefault, other.RevealByDefault) switch {
    (true, true) => new B3Availability(true, Exceptions.Intersect(other.Exceptions)),
    (false, false) => new B3Availability(false, Exceptions.Union(other.Exceptions)),
    (true, false) => this,
    (false, true) => other
  };

  /// <summary>
  /// The scope stacks at a join, element by element, or null when their heights differ: the pinned analysis then
  /// reads the top of an empty stack. Equal stacks give themselves. Otherwise each element is what every incoming
  /// path reveals. The pinned analysis (RevealedAnalysis, run on the blocks of a split after the back edges are cut)
  /// merges differing states by a union, and it propagates a state only when the top of the stack changed, so what a
  /// later pop exposes can depend on the order it visits blocks in. Every state it stores still reveals at least the
  /// meet over all paths that reach that command: the start state is the same, each command is monotone, and its merge
  /// reveals at least what both of its arguments reveal. So a check never gains a definition the pinned Boogie hides
  /// there, in whatever order it runs.
  /// </summary>
  /// <summary>Whether two scope stacks have the same height and the same state at each level.</summary>
  public static bool SameScopes(ImmutableStack<B3Availability> first, ImmutableStack<B3Availability> second) {
    var left = first.ToList();
    var right = second.ToList();
    return left.Count == right.Count && left.Zip(right).All(pair => pair.First.SameAs(pair.Second));
  }

  public static ImmutableStack<B3Availability>? MeetScopes(ImmutableStack<B3Availability> first,
    ImmutableStack<B3Availability> second) {
    var left = first.Reverse().ToList();
    var right = second.Reverse().ToList();
    if (left.Count != right.Count) { return null; }
    if (left.Zip(right).All(pair => pair.First.SameAs(pair.Second))) { return first; }
    return left.Zip(right).Aggregate(ImmutableStack<B3Availability>.Empty,
      (stack, pair) => stack.Push(pair.First.Meet(pair.Second)));
  }
}

/// <summary>
/// The pinned pruner's dependencies. For a hideable axiom every function on an incoming edge must be
/// revealed, including every function in a joint trigger. Constants and keep roots need no reveal.
/// </summary>
internal sealed class B3HideableDependencies {
  private static readonly ConditionalWeakTable<Program, Lazy<B3HideableDependencies>> Cache = new();
  private readonly Dictionary<object, List<object>> edges;
  private readonly ILookup<Axiom, object> incoming;
  private readonly IReadOnlyList<Declaration> keepRoots;

  private B3HideableDependencies(Program program) {
    var options = new CommandLineOptions(TextWriter.Null, new ConsolePrinter()) { Prune = true };
    edges = Pruner.ComputeDeclarationDependencies(options, program)!;
    incoming = edges.SelectMany(edge => edge.Value.OfType<Axiom>().Where(axiom => axiom.CanHide)
        .Select(axiom => (Axiom: axiom, Parent: edge.Key)))
      .ToLookup(edge => edge.Axiom, edge => edge.Parent);
    keepRoots = program.TopLevelDeclarations.Where(declaration => declaration.Attributes.FindBoolAttribute("keep")).ToList();
  }

  public static B3HideableDependencies For(Program program) {
    // The pruner annotates expression positions during this read. Build the index once after resolution and
    // typechecking, even when implementations of the same translated program are being lowered concurrently.
    return Cache.GetValue(program, source => new Lazy<B3HideableDependencies>(() => new B3HideableDependencies(source))).Value;
  }

  public HashSet<Axiom> Reachable(IReadOnlySet<Declaration> roots, B3Availability mask) =>
    GraphAlgorithms.FindReachableNodesInGraphWithMergeNodes(edges, roots.Concat(keepRoots),
        (parent, child) => child is not Axiom { CanHide: true } || parent is not Function function ||
                           mask.Reveals(function))
      .OfType<Axiom>().ToHashSet();

  // With no visibility commands all functions are revealed. Preserve B3's existing demand-driven
  // enumeration, but require a real incoming edge into a hideable axiom.
  public bool AvailableWithoutHiding(Axiom axiom, IReadOnlySet<Declaration> used) =>
    axiom.Attributes.FindBoolAttribute("keep") || incoming[axiom].Any(parent => parent switch {
      Declaration declaration => used.Contains(declaration),
      Declaration[] tuple => tuple.All(used.Contains),
      _ => false
    });
}
