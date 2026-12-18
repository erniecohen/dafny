module Types {
  // Types

  type TypeName = string

  const BoolTypeName := "bool"
  const IntTypeName := "int"
  const RealTypeName := "real"
  const TagTypeName := "tag"
  const BuiltInTypes: set<TypeName> := {BoolTypeName, IntTypeName, RealTypeName, TagTypeName}
  // A decimal token carries its exact fractional digits, including leading zeros.
  predicate IsDecimalFraction(digits: string) {
    |digits| > 0 && (forall c <- digits :: '0' <= c <= '9')
  }

  type DecimalFraction = digits: string | IsDecimalFraction(digits) witness "0"
}