// Stand-in for <immintrin.h> on arm64: the AVX-512 and BMI2/SSE4.2 intrinsics that
// rank333-f2's search sources use, written as plain loops over 8 x u64 or 64 x i8.
// Semantics follow Intel's definitions; speed is whatever clang makes of the loops.
#pragma once
#include <cstdint>
#include <cstring>
#include <arm_acle.h>

struct __m512i { uint64_t v[8]; };
struct __m256i { uint64_t v[4]; };
struct __m128i { uint64_t v[2]; };
typedef uint8_t __mmask8;
typedef uint64_t __mmask64;

static inline __m512i _mm512_loadu_si512(const void* p) { __m512i r; memcpy(r.v, p, 64); return r; }
static inline void _mm512_storeu_si512(void* p, __m512i a) { memcpy(p, a.v, 64); }
static inline __m512i _mm512_setzero_si512() { __m512i r; memset(r.v, 0, 64); return r; }
static inline __m512i _mm512_set1_epi64(long long x) { __m512i r; for (int i = 0; i < 8; i++) r.v[i] = (uint64_t)x; return r; }
static inline __m512i _mm512_set1_epi8(char x) { __m512i r; memset(r.v, (unsigned char)x, 64); return r; }
static inline __m512i _mm512_and_si512(__m512i a, __m512i b) { for (int i = 0; i < 8; i++) a.v[i] &= b.v[i]; return a; }
static inline __m512i _mm512_andnot_si512(__m512i a, __m512i b) { for (int i = 0; i < 8; i++) a.v[i] = ~a.v[i] & b.v[i]; return a; }
static inline __m512i _mm512_add_epi64(__m512i a, __m512i b) { for (int i = 0; i < 8; i++) a.v[i] += b.v[i]; return a; }
static inline __m512i _mm512_popcnt_epi64(__m512i a) { for (int i = 0; i < 8; i++) a.v[i] = (uint64_t)__builtin_popcountll(a.v[i]); return a; }
static inline long long _mm512_reduce_add_epi64(__m512i a) { uint64_t s = 0; for (int i = 0; i < 8; i++) s += a.v[i]; return (long long)s; }
static inline __mmask8 _mm512_test_epi64_mask(__m512i a, __m512i b) { unsigned m = 0; for (int i = 0; i < 8; i++) m |= (unsigned)((a.v[i] & b.v[i]) != 0) << i; return (__mmask8)m; }
static inline __mmask8 _mm512_cmpge_epu64_mask(__m512i a, __m512i b) { unsigned m = 0; for (int i = 0; i < 8; i++) m |= (unsigned)(a.v[i] >= b.v[i]) << i; return (__mmask8)m; }
static inline __mmask8 _mm512_cmpgt_epi64_mask(__m512i a, __m512i b) { unsigned m = 0; for (int i = 0; i < 8; i++) m |= (unsigned)((int64_t)a.v[i] > (int64_t)b.v[i]) << i; return (__mmask8)m; }
static inline __mmask8 _mm512_cmplt_epi64_mask(__m512i a, __m512i b) { unsigned m = 0; for (int i = 0; i < 8; i++) m |= (unsigned)((int64_t)a.v[i] < (int64_t)b.v[i]) << i; return (__mmask8)m; }
// the low 64 bits of *p, the upper half zero
static inline __m128i _mm_loadl_epi64(const __m128i* p) { __m128i r; memcpy(&r.v[0], p, 8); r.v[1] = 0; return r; }
// sign-extend the low 8 bytes to 8 x i64
static inline __m512i _mm512_cvtepi8_epi64(__m128i a) { __m512i r; for (int i = 0; i < 8; i++) r.v[i] = (uint64_t)(int64_t)(int8_t)(a.v[0] >> (8 * i)); return r; }
// per byte: k ? a - b : src   (and + likewise)
static inline __m512i _mm512_mask_sub_epi8(__m512i src, __mmask64 k, __m512i a, __m512i b) {
  int8_t s[64], x[64], y[64]; memcpy(s, src.v, 64); memcpy(x, a.v, 64); memcpy(y, b.v, 64);
  for (int i = 0; i < 64; i++) if (k >> i & 1) s[i] = (int8_t)(x[i] - y[i]);
  __m512i r; memcpy(r.v, s, 64); return r; }
static inline __m512i _mm512_mask_add_epi8(__m512i src, __mmask64 k, __m512i a, __m512i b) {
  int8_t s[64], x[64], y[64]; memcpy(s, src.v, 64); memcpy(x, a.v, 64); memcpy(y, b.v, 64);
  for (int i = 0; i < 64; i++) if (k >> i & 1) s[i] = (int8_t)(x[i] + y[i]);
  __m512i r; memcpy(r.v, s, 64); return r; }
// per byte, signed: k and a <= b
static inline __mmask64 _mm512_mask_cmple_epi8_mask(__mmask64 k, __m512i a, __m512i b) {
  int8_t x[64], y[64]; memcpy(x, a.v, 64); memcpy(y, b.v, 64);
  uint64_t m = 0; for (int i = 0; i < 64; i++) m |= (uint64_t)(x[i] <= y[i]) << i;
  return m & k; }
// parallel bit extract.  x86 has it in one instruction; here the mask is compiled once into the six move masks of
// the parallel-suffix method (Hacker's Delight 7-4) and kept in a small per-thread cache, since the search extracts
// many words under the same mask.
struct pext_plan_ { uint64_t m; uint64_t mv[6]; };
static inline uint64_t _pext_u64(uint64_t x, uint64_t m) {
  static thread_local pext_plan_ cache[64] = {};
  pext_plan_& p = cache[(m * 0x9E3779B97F4A7C15ull) >> 58];
  if (p.m != m) {
    p.m = m; uint64_t mm = m, mk = ~mm << 1;
    for (int i = 0; i < 6; i++) {
      uint64_t mp = mk ^ (mk << 1); mp ^= mp << 2; mp ^= mp << 4; mp ^= mp << 8; mp ^= mp << 16; mp ^= mp << 32;
      uint64_t mvi = mp & mm; p.mv[i] = mvi; mm = (mm ^ mvi) | (mvi >> (1 << i)); mk &= ~mp; }
  }
  x &= m;
  for (int i = 0; i < 6; i++) { uint64_t t = x & p.mv[i]; x = (x ^ t) | (t >> (1 << i)); }
  return x; }
static inline uint64_t pext_naive_(uint64_t x, uint64_t m) { uint64_t r = 0; int k = 0; while (m) { uint64_t b = m & (0 - m); if (x & b) r |= 1ull << k; k++; m &= m - 1; } return r; }
// CRC-32C, as SSE4.2 computes it
static inline uint64_t _mm_crc32_u64(uint64_t c, uint64_t x) { return (uint64_t)__crc32cd((uint32_t)c, x); }
static inline uint32_t _mm_crc32_u8(uint32_t c, uint8_t x) { return __crc32cb(c, x); }
// the time-stamp counter, here nanoseconds of the monotonic clock (only differences are used)
#include <time.h>
static inline unsigned long long __rdtsc() { return clock_gettime_nsec_np(CLOCK_UPTIME_RAW); }
