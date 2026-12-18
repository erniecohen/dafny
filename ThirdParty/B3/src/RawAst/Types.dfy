module Types {
  import opened Std.Wrappers
  import Std.Strings

  // Types

  type TypeName = string

  const BoolTypeName := "bool"
  const IntTypeName := "int"
  const RealTypeName := "real"
  const TagTypeName := "tag"
  const BuiltInTypes: set<TypeName> := {BoolTypeName, IntTypeName, RealTypeName, TagTypeName}
  type BitWidth = width: nat | width > 0 witness 1

  const BitVectorPrefix := "@bv"

  function BitVectorName(width: BitWidth): TypeName {
    BitVectorPrefix + Strings.OfNat(width)
  }

  function BitVectorWidth(name: TypeName): Option<BitWidth> {
    if BitVectorPrefix <= name then
      var digits := name[|BitVectorPrefix|..];
      if IsDecimalFraction(digits) && digits[0] != '0' && Strings.ToNat(digits) > 0 then
        Some(Strings.ToNat(digits))
      else None
    else None
  }

  predicate IsBuiltInType(name: TypeName) {
    name in BuiltInTypes || BitVectorWidth(name).Some?
  }

  function {:tailrecursion} FitsInBits(value: nat, width: nat): bool
    decreases value
  {
    if value == 0 then true
    else if width == 0 then false
    else FitsInBits(value / 2, width - 1)
  }

  // A decimal token carries its exact fractional digits, including leading zeros.
  predicate IsDecimalFraction(digits: string) {
    |digits| > 0 && (forall c <- digits :: '0' <= c <= '9')
  }

  type DecimalFraction = digits: string | IsDecimalFraction(digits) witness "0"
}
