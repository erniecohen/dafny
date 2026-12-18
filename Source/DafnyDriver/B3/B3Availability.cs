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
