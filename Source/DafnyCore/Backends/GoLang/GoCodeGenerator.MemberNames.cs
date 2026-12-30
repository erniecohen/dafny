// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
#nullable enable
using System;
using System.Collections.Generic;
using System.Linq;
using DafnyCore.Options;

namespace Microsoft.Dafny.Compilers;

/// <summary>
/// The Go names of members that a type inherits from different traits. Go capitalizes the names of members to export them, so a
/// constant "c" of one trait and a function "C" of another have the same Go name. A type that extends both traits needs two names,
/// and each must be the name in the trait and in all its implementers (https://github.com/erniecohen/dafny/issues/1029). So these
/// names are chosen for the whole program, before any code is generated. Every other member keeps its name.
/// </summary>
partial class GoCodeGenerator {
  /// <summary>
  /// The entry of a module in a translation record that lists the members that were renamed here, as "Type.member". A program that
  /// uses the translated module cannot tell which names were chosen, since that depends on all types that were translated with it.
  /// </summary>
  public const string GoRenamedMembersKey = "go-renamed-members";

  private List<MemberDecl>? renamedMembers;
  private readonly HashSet<Formal> renamedFormals = [];

  /// <summary>
  /// Go does not allow to import packages whose paths differ only in case. A recursive group of modules has one package.
  /// </summary>
  protected override void ChooseModuleNames(Program program) {
    RenameModules(program,
      program.CompileModules.Where(module => module.RecursiveGroup is null || GroupMembers(module.RecursiveGroup).First() == module),
      module => [CreateImport(PublicModuleIdProtect(module), null, null).Path]);
  }

  /// <summary>
  /// The file of a package. Go leaves out files like "a_test.go", and compiles files like "a_windows.go" and "a_arm64.go" only for that
  /// system. So such a file gets another name, on every system. The name of the package stays as it is.
  /// </summary>
  private static string PackageFile(string package) {
    var end = package.LastIndexOf('_');
    return $"{package}/{package}{(end >= 0 && RestrictedFileSuffixes.Contains(package[(end + 1)..]) ? "_" : "")}.go";
  }

  private static readonly HashSet<string> RestrictedFileSuffixes = [
    "test",
    // the known values of GOOS
    "aix", "android", "darwin", "dragonfly", "freebsd", "hurd", "illumos", "ios", "js", "linux", "nacl", "netbsd", "openbsd", "plan9",
    "solaris", "wasip1", "windows", "zos",
    // the known values of GOARCH
    "386", "amd64", "amd64p32", "arm", "armbe", "arm64", "arm64be", "loong64", "mips", "mipsle", "mips64", "mips64le", "mips64p32",
    "mips64p32le", "ppc", "ppc64", "ppc64le", "riscv", "riscv64", "s390", "s390x", "sparc", "sparc64", "wasm"
  ];

  /// <summary>
  /// Go also capitalizes the names of types, so a class "c" and a class "C" have the same Go name.
  /// </summary>
  protected override void ChooseTypeNames(Program program) {
    foreach (var module in program.CompileModules) {
      RenameTypes(module, IdName);
    }
  }

  protected override void MarkCapitalizationConflicts(Program program) {
    if (renamedMembers == null) {
      base.MarkCapitalizationConflicts(program);
      renamedMembers = [];
      RenameInheritedMembers(program, renamedMembers);
      RenameDatatypeFields(program);
    }
  }

  public void RecordRenamedMembers(Program program, TranslationRecord record) {
    MarkCapitalizationConflicts(program);
    foreach (var members in renamedMembers!.GroupBy(member => member.EnclosingClass.EnclosingModuleDefinition.FullDafnyName)) {
      if (record.OptionsByModule.TryGetValue(members.Key, out var entries)) {
        entries[GoRenamedMembersKey] = members.Select(RecordedName).OrderBy(name => name, StringComparer.Ordinal).ToList();
      }
    }
  }

  private void RenameInheritedMembers(Program program, List<MemberDecl> renamed) {
    var modules = program.CompileModules.Where(module => module.CanCompile()).ToList();
    var types = TypesWithMembers(modules).ToList();

    // The traits of a replaceable module are emitted as those of the module that replaces it
    var emittedAs = ReplacedMembers(program);

    // The member whose name "member" must have
    MemberDecl Root(MemberDecl member) {
      while (true) {
        if (member.OverriddenMember is { } overridden) {
          member = overridden;
        } else if (emittedAs.TryGetValue(member, out var emitted)) {
          member = emitted;
        } else {
          return member;
        }
      }
    }

    foreach (var type in types) {
      var module = type.EnclosingModuleDefinition;
      if (!module.ShouldCompile(program.Compilation) &&
          program.Compilation.AlreadyTranslatedRecord.OptionsByModule.TryGetValue(module.FullDafnyName, out var entries) &&
          entries.TryGetValue(GoRenamedMembersKey, out var names) && names is IEnumerable<object> recordedNames) {
        foreach (var member in type.Members.Where(member => recordedNames.Contains(RecordedName(member)))) {
          Rename(member);
        }
      }
    }

    // The members of a type that share a Go name, one for each root
    IEnumerable<List<MemberDecl>> Clashes(TopLevelDeclWithMembers type) =>
      type.Members.Concat(type.InheritedMembers).Where(member => !member.IsGhost && !member.IsStatic)
        .Select(Root).Distinct().GroupBy(IdName).Select(group => group.ToList()).Where(group => group.Count > 1);

    bool IsTranslatedHere(TopLevelDecl type) => SinglePassCodeGenerator.IsTranslatedHere(program, type);

    // Other Go code may depend on the name
    bool IsFixed(MemberDecl member) => HasFixedName(program, member);

    // No Go code is generated for a type that is not compiled or that is implemented in Go
    var generatedTypes = types.Where(type => ProgramResolver.ShouldCompile(type) &&
      ProgramResolver.ShouldCompile(type.EnclosingModuleDefinition) &&
      (type is not ClassLikeDecl classLike || GetIsExternAndIncluded(classLike).Included)).ToList();
    var translatedTypes = generatedTypes.Where(IsTranslatedHere).ToList();

    void RenameAll(IEnumerable<MemberDecl> members) {
      // The choice must not depend on the order of the types, so all clashes are found before the first member is renamed
      foreach (var member in members.Distinct().ToList()) {
        Rename(member);
        renamed.Add(member);
      }
    }
    RenameAll(translatedTypes.SelectMany(Clashes).Where(clash => clash.Any(IsFixed))
      .SelectMany(clash => clash.Where(member => !IsFixed(member))));
    RenameAll(translatedTypes.SelectMany(Clashes).Where(clash => !clash.Any(IsFixed))
      .SelectMany(clash => clash.OrderBy(member => member.GetCompileName(Options), StringComparer.Ordinal)
        .OrderBy(member => member.GetCompileName(Options) == Capitalize(member.GetCompileName(Options)) ? 0 : 1).Skip(1)));

    // The names in a library are known only if its translation record has them or if there was no choice
    var unknownNames = Options.SystemModuleTranslationMode == CommonOptionBag.SystemModuleMode.OmitAllOtherModules ? [] :
      generatedTypes.Where(type => !IsTranslatedHere(type)).SelectMany(type => Clashes(type).Select(clash => (type, clash))).ToList();
    foreach (var (type, clash) in unknownNames) {
      ReportError(GeneratorErrors.ErrorId.c_Go_unknown_member_names, Reporter, Token.Cli, null,
        "the names in Go of these members of '{0}' were chosen when module '{1}' was translated; use --translation-record with the record of that translation: {2}",
        type.FullName, type.EnclosingModuleDefinition.FullDafnyName, clash.Comma(member => $"'{member.FullDafnyName}'"));
    }
    if (unknownNames.Count == 0) {
      foreach (var type in translatedTypes) {
        foreach (var clash in Clashes(type)) {
          ReportError(GeneratorErrors.ErrorId.c_Go_member_name_clash, Reporter, type.Origin, null,
            "'{0}' has members with the same name in Go, '{1}', and neither name can be changed, because each member is extern or in a module that is not translated here: {2}",
            type.FullName, IdName(clash[0]), clash.Comma(member => $"'{member.FullDafnyName}'"));
        }
      }
    }

    foreach (var member in types.SelectMany(type => type.Members).Concat(emittedAs.Keys)) {
      if (HasCapitalizationConflict(Root(member))) {
        Rename(member);
      }
    }
  }

  private static void Rename(MemberDecl member) {
    if (!HasCapitalizationConflict(member)) {
      MarkCapitalizationConflict(member);
    }
  }

  /// <summary>
  /// The parameters of a constructor become the fields of a struct, whose names are capitalized in the same way. A parameter has the
  /// same name in all constructors, since the destructor finds it by that name.
  /// </summary>
  private void RenameDatatypeFields(Program program) {
    foreach (var datatype in program.CompileModules.SelectMany(module => module.TopLevelDecls).OfType<DatatypeDecl>()) {
      var fields = datatype.Ctors.Select(ctor => ctor.Formals.Where(formal => formal.HasName && !formal.IsGhost).ToList()).ToList();
      var names = fields.SelectMany(formals => formals.GroupBy(formal => Capitalize(formal.CompileName))
        .Where(group => group.Count() > 1)
        .SelectMany(group => group.Select(formal => formal.CompileName).Where(name => name != group.Key))).ToHashSet();
      renamedFormals.UnionWith(fields.SelectMany(formals => formals).Where(formal => names.Contains(formal.CompileName)));
    }
  }
}
