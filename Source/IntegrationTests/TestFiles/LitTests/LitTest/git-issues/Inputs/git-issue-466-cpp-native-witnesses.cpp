#include "DafnyRecursiveRuntime.h"
#include <cstdint>
#include <iostream>

int checks = 0;
void Check(bool condition) {
  if (!condition) { throw std::runtime_error("native witness conversion changed"); }
  ++checks;
}
template<typename T> void CheckCarrier() {
  const T lo = std::numeric_limits<T>::min(), hi = std::numeric_limits<T>::max();
  const mpz_class lower(std::to_string(lo)), upper(std::to_string(hi));
  Check(dafny_native_witness<T>(lower) == lo);
  Check(dafny_native_witness<T>(upper) == hi);
  Check(dafny_native_witness<T>(mpz_class(0)) == 0);
  Check(dafny_native_witness<T>(lo) == lo);
  Check(dafny_native_witness<T>(hi) == hi);
  Check(dafny_native_witness<T>(mpz_class(17)) == T(17));
  if constexpr (std::is_signed<T>::value) {
    Check(dafny_native_witness<T>(mpz_class(-1)) == T(-1));
    Check(dafny_native_witness<T>(int64_t(-1)) == T(-1));
  }
  for (const mpz_class bad: {mpz_class(lower - 1), mpz_class(upper + 1)}) {
    bool rejected = false;
    try { (void)dafny_native_witness<T>(bad); }
    catch (const std::out_of_range& error) {
      rejected = std::string(error.what()) == "native newtype witness exceeds its integer carrier";
    }
    Check(rejected);
  }
}
int main() {
  try {
  CheckCarrier<uint8_t>(); CheckCarrier<int8_t>();
  CheckCarrier<uint16_t>(); CheckCarrier<int16_t>();
  CheckCarrier<uint32_t>(); CheckCarrier<int32_t>();
  CheckCarrier<uint64_t>(); CheckCarrier<int64_t>();
  std::cout << checks << " native conversion controls passed\n";
  } catch (const std::exception& error) {
    std::cerr << error.what() << "\n";
    return 1;
  }
}
