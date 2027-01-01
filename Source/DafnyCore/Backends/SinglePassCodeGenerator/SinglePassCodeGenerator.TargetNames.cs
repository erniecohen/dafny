// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
#nullable enable
using System;
using System.Collections.Generic;
using System.Linq;
using DafnyCore.Options;

namespace Microsoft.Dafny.Compilers;

/// <summary>
/// Target names that depend on more than one declaration. They are chosen for the whole program, before any code is generated.
/// Every other declaration keeps its name (https://github.com/erniecohen/dafny/issues/1038).
/// </summary>
partial class SinglePassCodeGenerator {
  /// <summary>
  /// The entry of a module in a translation record that lists the members, as "Type.member", that did not get the name that follows
  /// from their declaration. A program that uses the translated module cannot tell which ones they are, since that depends on all
  /// types that were translated with it.
  /// </summary>
  public const string RenamedMembersKey = "renamed-members";

  private bool targetNamesChosen;

  protected void ChooseTargetNames(Program program) {
    if (!targetNamesChosen) {
      targetNamesChosen = true;
      foreach (var type in program.CompileModules.Concat(program.Replacements.Keys).SelectMany(module => module.TopLevelDecls)) {
        if (type is not (NonNullTypeDecl or InvariantTypeDecl)) {
          type.TargetNameSuffix = "";
        }
      }
      ChooseModuleNames(program);
      ChooseTypeNames(program);
      foreach (var (original, replacement) in program.Replacements) {
        var suffixes = replacement.TopLevelDecls.Where(type => type.TargetNameSuffix != "").ToDictionary(type => type.Name, type => type.TargetNameSuffix);
        foreach (var type in original.TopLevelDecls.Where(type => suffixes.ContainsKey(type.Name) && type is not NonNullTypeDecl)) {
          type.TargetNameSuffix = suffixes[type.Name];
        }
      }
      ChooseMemberNames(program);
    }
  }

  /// <summary>
  /// Give different names to types that would have the same name in the target. The choice depends only on the module of the types, so
  /// it is the same if the module is used as a library.
  /// </summary>
  protected virtual void ChooseTypeNames(Program program) {
  }

  /// <summary>
  /// Rename all but one of the types of "module" for which "targetName" is equal. No name without a suffix ends with an underscore and
  /// a number, since underscores in the names of types are doubled.
  /// </summary>
  protected void RenameTypes(ModuleDefinition module, Func<TopLevelDecl, string> targetName, params string[] usedNames) {
    foreach (var clash in EmittedTypes(module).GroupBy(targetName)) {
      bool IsFixed(TopLevelDecl type) => type is DefaultClassDecl || type.IsExtern(Options);
      var count = usedNames.Contains(clash.Key) || clash.Any(IsFixed) ? 1 : 0;
      foreach (var type in clash.Where(type => !IsFixed(type)).OrderBy(type => type.Name, StringComparer.Ordinal)) {
        type.TargetNameSuffix = count == 0 ? "" : $"_{count}";
        count++;
      }
    }
  }

  /// <summary>
  /// The types of "module" for which a declaration is generated
  /// </summary>
  private IEnumerable<TopLevelDecl> EmittedTypes(ModuleDefinition module) =>
    module.TopLevelDecls.Where(type => ProgramResolver.ShouldCompile(type) && type switch {
      NonNullTypeDecl or InvariantTypeDecl => false,
      SubsetTypeDecl or NewtypeDecl or DatatypeDecl or TraitDecl or IteratorDecl => true,
      DefaultClassDecl defaultClass => GetIsExternAndIncluded(defaultClass).included,
      ClassLikeDecl classLike => GetIsExternAndIncluded(classLike).Included,
      _ => false
    });

  public void RecordTargetNames(Program program, TranslationRecord record) {
    ChooseTargetNames(program);
    RecordModuleNames(program, record);
    foreach (var module in program.CompileModules) {
      var renamed = TypesWithMembers([module]).SelectMany(type => type.Members)
        .Where(member => member.IsNamedLikeTypeInTarget == !member.HasNameOfEnclosingType).ToList();
      if (renamed.Count != 0 && record.OptionsByModule.TryGetValue(module.FullDafnyName, out var entries)) {
        entries[RenamedMembersKey] = renamed.Select(RecordedName).OrderBy(name => name, StringComparer.Ordinal).ToList();
      }
    }
  }

  protected static string RecordedName(MemberDecl member) => member.EnclosingClass.Name + "." + member.Name;

  protected static IEnumerable<TopLevelDeclWithMembers> TypesWithMembers(IEnumerable<ModuleDefinition> modules) =>
    modules.SelectMany(module => module.TopLevelDecls).OfType<TopLevelDeclWithMembers>();

  /// <summary>
  /// The members in the modules that are replaced, each with the member of the replacing module that is emitted in its place.
  /// </summary>
  protected static Dictionary<MemberDecl, MemberDecl> ReplacedMembers(Program program) {
    var result = new Dictionary<MemberDecl, MemberDecl>();
    foreach (var (original, replacement) in program.Replacements) {
      var replacements = TypesWithMembers([replacement]).SelectMany(type => type.Members).ToLookup(RecordedName);
      foreach (var member in TypesWithMembers([original]).SelectMany(type => type.Members)) {
        if (replacements[RecordedName(member)].FirstOrDefault() is { } emitted) {
          result[member] = emitted;
        }
      }
    }
    return result;
  }

  protected static bool IsTranslatedHere(Program program, TopLevelDecl type) =>
    type.EnclosingModuleDefinition.ShouldCompile(program.Compilation);

  /// <summary>
  /// Whether target code that is not generated here may depend on the name of "member". A member that overrides an extern member has
  /// the same attribute, but its name follows from that of the extern member.
  /// </summary>
  protected bool HasFixedName(Program program, MemberDecl member) =>
    !IsTranslatedHere(program, member.EnclosingClass) || !ProgramResolver.ShouldCompile(member.EnclosingClass) ||
    !ProgramResolver.ShouldCompile(member.EnclosingClass.EnclosingModuleDefinition) ||
    member.IsExtern(Options) && member.OverriddenMember?.IsExtern(Options) != true || member.EnclosingClass.IsExtern(Options);

  /// <summary>
  /// Whether a type cannot have a member with the name of the type, even if the type only inherits the member
  /// </summary>
  protected virtual bool TypesCannotHaveMembersOfTheSameName => false;

  /// <summary>
  /// A member with the name of its type gets another name in the target, since a class cannot have a member with its own name in some
  /// target languages. The member that it overrides, or that overrides it, is in a type with another name, but must have the same
  /// name in the target. So the members that override each other are named alike.
  /// </summary>
  private void ChooseMemberNames(Program program) {
    var replacedMembers = ReplacedMembers(program);
    var types = TypesWithMembers(program.CompileModules.Where(module => module.CanCompile()).Concat(program.Replacements.Keys).Distinct())
      .ToList();
    var members = types.SelectMany(type => type.Members).ToList();
    foreach (var member in members) {
      NameLikeType(member, member.HasNameOfEnclosingType);
    }

    // The member whose name "member" must have
    MemberDecl Root(MemberDecl member) {
      while ((member.OverriddenMember ?? replacedMembers.GetValueOrDefault(member)) is { } next) {
        member = next;
      }
      return member;
    }

    // Types that inherit a member with their own name without overriding it
    var heirs = types.Where(type => TypesCannotHaveMembersOfTheSameName && type is not TraitDecl)
      .SelectMany(type => type.InheritedMembers.Where(member => member.Name == type.Name).Select(member => (Type: type, Member: member)))
      .Where(heir => !heir.Member.IsGhost && !heir.Member.IsStatic && !heir.Member.IsExtern(Options)).ToLookup(heir => Root(heir.Member));

    foreach (var family in members.Where(member => !member.IsGhost && !member.IsStatic).GroupBy(Root)) {
      var emitted = family.Where(member => !replacedMembers.ContainsKey(member)).ToList();
      if (!heirs.Contains(family.Key) && family.All(member => member.HasNameOfEnclosingType == family.Key.HasNameOfEnclosingType)) {
        continue;
      }

      // The names in a library are known only if there is a translation record or if there was no choice
      var translatedElsewhere = emitted.Where(member => !IsTranslatedHere(program, member.EnclosingClass)).ToList();
      foreach (var member in translatedElsewhere) {
        var module = member.EnclosingClass.EnclosingModuleDefinition;
        if (program.Compilation.AlreadyTranslatedRecord.OptionsByModule.TryGetValue(module.FullDafnyName, out var entries)) {
          if (entries.TryGetValue(RenamedMembersKey, out var names) && ((IEnumerable<object>)names).Contains(RecordedName(member))) {
            NameLikeType(member, !member.HasNameOfEnclosingType);
          }
        } else if (Options.SystemModuleTranslationMode != CommonOptionBag.SystemModuleMode.OmitAllOtherModules &&
                   (translatedElsewhere.Any(other => other.HasNameOfEnclosingType != member.HasNameOfEnclosingType) ||
                    heirs[family.Key].Any(heir => !IsTranslatedHere(program, heir.Type)))) {
          ReportError(GeneratorErrors.ErrorId.c_unknown_member_name, Reporter, Token.Cli, null,
            "the target name of member '{0}', which is also the name of a type that has this member, was chosen when module '{1}' was translated; use --translation-record with the record of that translation",
            member.FullDafnyName, module.FullDafnyName);
        }
      }

      var fixedMember = emitted.Where(member => HasFixedName(program, member)).MinBy(member => TraitDepth(member));
      var namedLikeType = fixedMember?.IsNamedLikeTypeInTarget ?? true;
      foreach (var member in family.Where(member => replacedMembers.ContainsKey(member) || !HasFixedName(program, member))) {
        NameLikeType(member, namedLikeType);
      }
      if (fixedMember != null && !namedLikeType && TypesCannotHaveMembersOfTheSameName) {
        foreach (var type in emitted.Where(member => member.HasNameOfEnclosingType && !HasFixedName(program, member))
                   .Select(member => member.EnclosingClass).Concat(heirs[family.Key].Select(heir => heir.Type))
                   .Where(type => IsTranslatedHere(program, type)).Distinct()) {
          ReportError(GeneratorErrors.ErrorId.c_member_has_name_of_type, Reporter, type.Origin, null,
            "type '{0}' has a member with the name of the type, which is not possible in the target language, and that name cannot be changed, because '{1}' is extern or in a module that is not translated here",
            type.FullName, fixedMember.FullDafnyName);
        }
      }
    }
  }

  private static void NameLikeType(MemberDecl member, bool value) {
    member.IsNamedLikeTypeInTarget = value;
    if (member is Function { ByMethodDecl: { } byMethodDecl }) {
      byMethodDecl.IsNamedLikeTypeInTarget = value;
    }
  }

  private static int TraitDepth(MemberDecl member) => member.OverriddenMember == null ? 0 : 1 + TraitDepth(member.OverriddenMember);
}
