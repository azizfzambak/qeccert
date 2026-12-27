// Shared by certify.cpp and decode.cpp: vectors, bit extraction and the rounding mode, for any 64-bit GCC or Clang target.
#pragma once
#include <cfenv>
#include <cstdint>
#include <cstring>
#include <stdexcept>
#include <string>

#if defined(__BMI2__) || defined(__SSE2__)
#include <immintrin.h>
#endif

#if defined(_WIN32)
#define EXPORT extern "C" __declspec(dllexport)
#else
#define EXPORT extern "C" __attribute__((visibility("default")))
#endif

#if __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error "little-endian targets only"
#endif

namespace qecref {

struct Error : std::runtime_error { using std::runtime_error::runtime_error; };

// 16 floats. The compiler splits them into whatever the target has.
typedef float Vec __attribute__((vector_size(64)));
typedef int32_t Int __attribute__((vector_size(64)));
static inline Vec load(const float* p) { Vec v; std::memcpy(&v, p, 64); return v; }
static inline Int load(const int32_t* p) { Int v; std::memcpy(&v, p, 64); return v; }
static inline void store(float* p, Vec v) { std::memcpy(p, &v, 64); }
static inline Vec all(float x) { return Vec{x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x}; }
static inline Vec max(Vec a, Vec b) { return a > b ? a : b; }
static inline Vec min(Vec a, Vec b) { return a < b ? a : b; }
template <int F> static inline Vec exchange(Vec v) {          // element i gets element i ^ F
    return __builtin_shufflevector(v, v, 0 ^ F, 1 ^ F, 2 ^ F, 3 ^ F, 4 ^ F, 5 ^ F, 6 ^ F, 7 ^ F, 8 ^ F, 9 ^ F, 10 ^ F, 11 ^ F, 12 ^ F, 13 ^ F, 14 ^ F, 15 ^ F);
}

using U = uint64_t;
using Wide = unsigned __int128;
static inline int ones(U x) { return __builtin_popcountll(x); }
static inline int ones(Wide x) { return ones(U(x)) + ones(U(x >> 64)); }

#if defined(__BMI2__)
static inline U extract(U x, U mask) { return _pext_u64(x, mask); }
static inline U deposit(U x, U mask) { return _pdep_u64(x, mask); }
#else
static inline U extract(U x, U mask) {
    U r = 0;
    for (int i = 0; mask; mask &= mask - 1, i++) r |= (x >> __builtin_ctzll(mask) & 1) << i;
    return r;
}
static inline U deposit(U x, U mask) {
    U r = 0;
    for (int i = 0; mask; mask &= mask - 1, i++) r |= (x >> i & 1) << __builtin_ctzll(mask);
    return r;
}
#endif

// Sets the floating-point state for its lifetime. Other libraries in the process may have switched on flushing of small
// numbers to zero, which would break upward rounding, so the whole control word is set and later restored.
class FloatState {
#if defined(__SSE2__)
    unsigned old = _mm_getcsr();
public:
    explicit FloatState(bool upward) { _mm_setcsr(upward ? 0x5F80 : 0x1F80); }
    ~FloatState() { _mm_setcsr(old); }
#elif defined(__aarch64__)
    uint64_t old;
public:
    explicit FloatState(bool upward) {
        __asm__ __volatile__("mrs %0, fpcr" : "=r"(old));
        const uint64_t now = upward ? uint64_t(1) << 22 : 0;
        __asm__ __volatile__("msr fpcr, %0\nisb" : : "r"(now));
    }
    ~FloatState() { __asm__ __volatile__("msr fpcr, %0\nisb" : : "r"(old)); }
#else
#error "the rounding mode is set for x86-64 and arm64 only"
#endif
    FloatState(const FloatState&) = delete;
};

static inline void report(char* text, int size, const char* what) {
    if (size > 0) { std::strncpy(text, what, size_t(size) - 1); text[size - 1] = 0; }
}

}  // namespace qecref
