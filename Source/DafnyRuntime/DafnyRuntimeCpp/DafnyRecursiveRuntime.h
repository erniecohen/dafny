// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
#pragma once
#include "DafnyRuntime.h"
#include <gmpxx.h>
#include <limits>
#include <stdexcept>

// The recursive-module compiler uses GMP integers rather than machine arithmetic.
template<> struct get_default<mpz_class> {
  static mpz_class call() { return mpz_class(0); }
};
template<> struct std::hash<mpz_class> {
  size_t operator()(const mpz_class& value) const { return std::hash<std::string>{}(value.get_str()); }
};
inline size_t dafny_native_index(const mpz_class& value) {
  if (value < 0 || mpz_sizeinbase(value.get_mpz_t(), 2) > std::numeric_limits<size_t>::digits) {
    throw std::out_of_range("array index exceeds the target's address space");
  }
  size_t result = 0;
  mpz_export(&result, nullptr, -1, sizeof(result), 0, 0, value.get_mpz_t());
  return result;
}
inline mpz_class dafny_integer_modulo(const mpz_class& a, const mpz_class& b) {
  if (b == 0) { throw std::domain_error("integer division by zero"); }
  mpz_class result;
  mpz_mod(result.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
  return result;
}
inline mpz_class dafny_integer_divide(const mpz_class& a, const mpz_class& b) {
  mpz_class remainder = dafny_integer_modulo(a, b);
  mpz_class quotient;
  mpz_class numerator = a - remainder;
  mpz_divexact(quotient.get_mpz_t(), numerator.get_mpz_t(), b.get_mpz_t());
  return quotient;
}

template<typename T, typename Initializer>
DafnyArray<T> dafny_new_array(size_t length, Initializer initialize) {
  auto result = DafnyArray<T>::New(length);
  for (size_t i = 0; i < length; i++) { result.at(i) = initialize(); }
  return result;
}
