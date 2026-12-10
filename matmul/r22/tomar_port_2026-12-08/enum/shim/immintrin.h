// Stand-in for <immintrin.h> on arm64, for rank333-f2-kernel's enumeration program (generators/e1g/cpp:
// lineenum9qe.cc, packlp_avx.h, e1pemit.h).  Every AVX-512 / AVX2 / SSE intrinsic those sources use is written out
// as a loop over the lanes, with Intel's semantics: masked loads and stores touch only the selected lanes, compares
// with a NaN are false for the ordered predicates, min/max return the second operand on a tie or a NaN.
// No operation here multiplies and adds in one expression, so the compiler cannot fuse anything the x86 build keeps apart.
#pragma once
#include <cstdint>
#include <cstring>
#include <cmath>

// lineenum9qe.cc refuses to compile without these
#ifndef __AVX512F__
#define __AVX512F__ 1
#endif
#ifndef __AVX512BW__
#define __AVX512BW__ 1
#endif
#ifndef __AVX512VL__
#define __AVX512VL__ 1
#endif
#ifndef __AVX512VPOPCNTDQ__
#define __AVX512VPOPCNTDQ__ 1
#endif
#ifndef __AVX512VBMI__
#define __AVX512VBMI__ 1
#endif

// packed: the sources read and write these through pointers into byte buffers
struct __attribute__((packed, may_alias)) __m512i { uint64_t q[8]; };
struct __attribute__((packed, may_alias)) __m256i { uint64_t q[4]; };
struct __attribute__((packed, may_alias)) __m128i { uint64_t q[2]; };
struct __attribute__((packed, may_alias)) __m512d { double v[8]; };
typedef uint8_t __mmask8;
typedef uint16_t __mmask16;
typedef uint64_t __mmask64;

#define _CMP_EQ_OQ 0x00
#define _CMP_ORD_Q 0x07
#define _CMP_LT_OQ 0x11
#define _CMP_LE_OQ 0x12
#define _CMP_GE_OQ 0x1D
#define _CMP_GT_OQ 0x1E

#define SHIM_INL static inline __attribute__((always_inline))

// bit i of an 8-bit mask -> byte i = 0xFF or 0x00
SHIM_INL uint64_t shim_mexp8(unsigned m) {
  uint64_t x = ((uint64_t)(m & 0xFF) * 0x0101010101010101ull) & 0x8040201008040201ull;
  x = ((x + 0x7F7F7F7F7F7F7F7Full) >> 7) & 0x0101010101010101ull;
  return x * 0xFF; }
// the top bit of each of 8 bytes -> an 8-bit mask
SHIM_INL unsigned shim_mmask8(uint64_t x) { return (unsigned)(((x & 0x8080808080808080ull) * 0x0002040810204081ull) >> 56); }
// 64 bytes of 0x00 / 0xFF -> a 64-bit mask
SHIM_INL uint64_t shim_mmask64(const uint8_t* t) {
  uint64_t m = 0; for (int j = 0; j < 8; j++) { uint64_t w; memcpy(&w, t + 8 * j, 8); m |= (uint64_t)shim_mmask8(w) << (8 * j); } return m; }
// a 64-bit mask -> 64 bytes of 0x00 / 0xFF
SHIM_INL void shim_mexp64(uint64_t k, uint8_t* t) { for (int j = 0; j < 8; j++) { uint64_t w = shim_mexp8((unsigned)(k >> (8 * j))); memcpy(t + 8 * j, &w, 8); } }

// ---------------------------------------------------------------- 512-bit integers
SHIM_INL __m512i _mm512_setzero_si512() { __m512i r; memset(&r, 0, 64); return r; }
SHIM_INL __m512i _mm512_loadu_si512(const void* p) { __m512i r; memcpy(&r, p, 64); return r; }
SHIM_INL __m512i _mm512_load_si512(const void* p) { __m512i r; memcpy(&r, p, 64); return r; }
SHIM_INL void _mm512_storeu_si512(void* p, __m512i a) { memcpy(p, &a, 64); }
SHIM_INL void _mm512_store_si512(void* p, __m512i a) { memcpy(p, &a, 64); }
SHIM_INL __m512i _mm512_set1_epi64(long long x) { __m512i r; for (int i = 0; i < 8; i++) r.q[i] = (uint64_t)x; return r; }
SHIM_INL __m512i _mm512_set1_epi32(int x) { uint32_t d[16]; for (int i = 0; i < 16; i++) d[i] = (uint32_t)x; __m512i r; memcpy(&r, d, 64); return r; }
SHIM_INL __m512i _mm512_set1_epi8(char x) { __m512i r; memset(&r, (unsigned char)x, 64); return r; }
SHIM_INL __m512i _mm512_setr_epi64(long long e0, long long e1, long long e2, long long e3, long long e4, long long e5, long long e6, long long e7) {
  __m512i r; r.q[0] = (uint64_t)e0; r.q[1] = (uint64_t)e1; r.q[2] = (uint64_t)e2; r.q[3] = (uint64_t)e3; r.q[4] = (uint64_t)e4; r.q[5] = (uint64_t)e5; r.q[6] = (uint64_t)e6; r.q[7] = (uint64_t)e7; return r; }
SHIM_INL __m512i _mm512_setr_epi32(int e0, int e1, int e2, int e3, int e4, int e5, int e6, int e7, int e8, int e9, int e10, int e11, int e12, int e13, int e14, int e15) {
  int32_t d[16] = {e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15}; __m512i r; memcpy(&r, d, 64); return r; }
SHIM_INL __m512i _mm512_and_si512(__m512i a, __m512i b) { for (int i = 0; i < 8; i++) a.q[i] &= b.q[i]; return a; }
SHIM_INL __m512i _mm512_andnot_si512(__m512i a, __m512i b) { for (int i = 0; i < 8; i++) a.q[i] = ~a.q[i] & b.q[i]; return a; }
SHIM_INL __m512i _mm512_add_epi64(__m512i a, __m512i b) { for (int i = 0; i < 8; i++) a.q[i] += b.q[i]; return a; }
SHIM_INL __m512i _mm512_sub_epi64(__m512i a, __m512i b) { for (int i = 0; i < 8; i++) a.q[i] -= b.q[i]; return a; }
SHIM_INL __m512i _mm512_slli_epi64(__m512i a, unsigned n) { for (int i = 0; i < 8; i++) a.q[i] = n > 63 ? 0 : a.q[i] << n; return a; }
SHIM_INL __m512i _mm512_popcnt_epi64(__m512i a) { for (int i = 0; i < 8; i++) a.q[i] = (uint64_t)__builtin_popcountll(a.q[i]); return a; }
SHIM_INL __mmask8 _mm512_cmpgt_epi64_mask(__m512i a, __m512i b) { unsigned m = 0; for (int i = 0; i < 8; i++) m |= (unsigned)((int64_t)a.q[i] > (int64_t)b.q[i]) << i; return (__mmask8)m; }
SHIM_INL __mmask8 _mm512_cmplt_epi64_mask(__m512i a, __m512i b) { unsigned m = 0; for (int i = 0; i < 8; i++) m |= (unsigned)((int64_t)a.q[i] < (int64_t)b.q[i]) << i; return (__mmask8)m; }
// the selected lanes are read; the others are zero and their memory is not touched
SHIM_INL __m512i _mm512_maskz_loadu_epi64(__mmask8 k, const void* p) {
  __m512i r; for (int i = 0; i < 8; i++) { uint64_t x = 0; if (k >> i & 1) memcpy(&x, (const char*)p + 8 * i, 8); r.q[i] = x; } return r; }
// the selected lanes, packed to the low end; the rest zero
SHIM_INL __m512i _mm512_maskz_compress_epi64(__mmask8 k, __m512i a) {
  __m512i r; memset(&r, 0, 64); int n = 0; for (int i = 0; i < 8; i++) if (k >> i & 1) r.q[n++] = a.q[i]; return r; }
// zero-extend the low 8 bytes
SHIM_INL __m512i _mm512_cvtepu8_epi64(__m128i a) { __m512i r; for (int i = 0; i < 8; i++) r.q[i] = (a.q[0] >> (8 * i)) & 0xFF; return r; }
// truncate each 64-bit lane to 32 bits
SHIM_INL __m256i _mm512_cvtepi64_epi32(__m512i a) { uint32_t d[8]; for (int i = 0; i < 8; i++) d[i] = (uint32_t)a.q[i]; __m256i r; memcpy(&r, d, 32); return r; }

// 32-bit lanes
SHIM_INL __m512i _mm512_add_epi32(__m512i a, __m512i b) { uint32_t x[16], y[16]; memcpy(x, &a, 64); memcpy(y, &b, 64); for (int i = 0; i < 16; i++) x[i] += y[i]; __m512i r; memcpy(&r, x, 64); return r; }
#define SHIM_CMP32(NAME, OP) \
  SHIM_INL __mmask16 NAME(__m512i a, __m512i b) { int32_t x[16], y[16]; memcpy(x, &a, 64); memcpy(y, &b, 64); \
    unsigned m = 0; for (int i = 0; i < 16; i++) m |= (unsigned)(x[i] OP y[i]) << i; return (__mmask16)m; }
SHIM_CMP32(_mm512_cmplt_epi32_mask, <)
SHIM_CMP32(_mm512_cmple_epi32_mask, <=)
SHIM_CMP32(_mm512_cmpeq_epi32_mask, ==)
SHIM_CMP32(_mm512_cmpge_epi32_mask, >=)
SHIM_CMP32(shim_cmpneq_epi32_mask, !=)
SHIM_INL __mmask16 _mm512_mask_cmplt_epi32_mask(__mmask16 k, __m512i a, __m512i b) { return (__mmask16)(k & _mm512_cmplt_epi32_mask(a, b)); }
SHIM_INL __mmask16 _mm512_mask_cmpneq_epi32_mask(__mmask16 k, __m512i a, __m512i b) { return (__mmask16)(k & shim_cmpneq_epi32_mask(a, b)); }
// k ? b : a
SHIM_INL __m512i _mm512_mask_blend_epi32(__mmask16 k, __m512i a, __m512i b) {
  uint32_t x[16], y[16]; memcpy(x, &a, 64); memcpy(y, &b, 64); for (int i = 0; i < 16; i++) if (k >> i & 1) x[i] = y[i]; __m512i r; memcpy(&r, x, 64); return r; }
// k ? a : src
SHIM_INL __m512i _mm512_mask_mov_epi32(__m512i src, __mmask16 k, __m512i a) { return _mm512_mask_blend_epi32(k, src, a); }
// the 32 lanes (a high, b low) shifted down by n lanes, low 16 kept: r[i] = i + n < 16 ? b[i + n] : a[i + n - 16]
SHIM_INL __m512i _mm512_alignr_epi32(__m512i a, __m512i b, int n) {
  uint32_t c[32], x[16]; memcpy(c, &b, 64); memcpy(c + 16, &a, 64); n &= 15; for (int i = 0; i < 16; i++) x[i] = c[i + n]; __m512i r; memcpy(&r, x, 64); return r; }
// only the selected lanes are written
SHIM_INL void _mm512_mask_storeu_epi32(void* p, __mmask16 k, __m512i a) {
  uint32_t x[16]; memcpy(x, &a, 64); for (int i = 0; i < 16; i++) if (k >> i & 1) memcpy((char*)p + 4 * i, &x[i], 4); }

// 8-bit lanes
SHIM_INL __m512i _mm512_sub_epi8(__m512i a, __m512i b) { uint8_t x[64], y[64]; memcpy(x, &a, 64); memcpy(y, &b, 64); for (int i = 0; i < 64; i++) x[i] = (uint8_t)(x[i] - y[i]); __m512i r; memcpy(&r, x, 64); return r; }
SHIM_INL __m512i _mm512_min_epu8(__m512i a, __m512i b) { uint8_t x[64], y[64]; memcpy(x, &a, 64); memcpy(y, &b, 64); for (int i = 0; i < 64; i++) x[i] = x[i] < y[i] ? x[i] : y[i]; __m512i r; memcpy(&r, x, 64); return r; }
SHIM_INL __mmask64 _mm512_cmpgt_epu8_mask(__m512i a, __m512i b) {
  uint8_t x[64], y[64], t[64]; memcpy(x, &a, 64); memcpy(y, &b, 64); for (int i = 0; i < 64; i++) t[i] = x[i] > y[i] ? 0xFF : 0; return shim_mmask64(t); }
SHIM_INL __mmask64 _mm512_mask_cmpeq_epi8_mask(__mmask64 k, __m512i a, __m512i b) {
  uint8_t x[64], y[64], t[64]; memcpy(x, &a, 64); memcpy(y, &b, 64); for (int i = 0; i < 64; i++) t[i] = x[i] == y[i] ? 0xFF : 0; return k & shim_mmask64(t); }
// per byte: k ? a + b : src
SHIM_INL __m512i _mm512_mask_add_epi8(__m512i src, __mmask64 k, __m512i a, __m512i b) {
  uint8_t s[64], x[64], y[64], t[64]; memcpy(s, &src, 64); memcpy(x, &a, 64); memcpy(y, &b, 64); shim_mexp64(k, t);
  for (int i = 0; i < 64; i++) s[i] = (uint8_t)((s[i] & ~t[i]) | ((uint8_t)(x[i] + y[i]) & t[i])); __m512i r; memcpy(&r, s, 64); return r; }
SHIM_INL __m512i _mm512_mask_sub_epi8(__m512i src, __mmask64 k, __m512i a, __m512i b) {
  uint8_t s[64], x[64], y[64], t[64]; memcpy(s, &src, 64); memcpy(x, &a, 64); memcpy(y, &b, 64); shim_mexp64(k, t);
  for (int i = 0; i < 64; i++) s[i] = (uint8_t)((s[i] & ~t[i]) | ((uint8_t)(x[i] - y[i]) & t[i])); __m512i r; memcpy(&r, s, 64); return r; }
// per byte: k ? min(a + b, 255) : src
SHIM_INL __m512i _mm512_mask_adds_epu8(__m512i src, __mmask64 k, __m512i a, __m512i b) {
  uint8_t s[64], x[64], y[64], t[64]; memcpy(s, &src, 64); memcpy(x, &a, 64); memcpy(y, &b, 64); shim_mexp64(k, t);
  for (int i = 0; i < 64; i++) { unsigned v = (unsigned)x[i] + y[i]; uint8_t u = (uint8_t)(v > 255 ? 255 : v); s[i] = (uint8_t)((s[i] & ~t[i]) | (u & t[i])); }
  __m512i r; memcpy(&r, s, 64); return r; }
// per byte: k ? a : 0
SHIM_INL __m512i _mm512_maskz_mov_epi8(__mmask64 k, __m512i a) {
  uint8_t x[64], t[64]; memcpy(x, &a, 64); shim_mexp64(k, t); for (int i = 0; i < 64; i++) x[i] &= t[i]; __m512i r; memcpy(&r, x, 64); return r; }
// r[i] = a[idx[i] mod 64]
SHIM_INL __m512i _mm512_permutexvar_epi8(__m512i idx, __m512i a) {
  uint8_t x[64], y[64], z[64]; memcpy(x, &idx, 64); memcpy(y, &a, 64); for (int i = 0; i < 64; i++) z[i] = y[x[i] & 63]; __m512i r; memcpy(&r, z, 64); return r; }

// ---------------------------------------------------------------- 256-bit integers (8 x i32)
SHIM_INL __m256i _mm256_setzero_si256() { __m256i r; memset(&r, 0, 32); return r; }
SHIM_INL __m256i _mm256_set1_epi32(int x) { uint32_t d[8]; for (int i = 0; i < 8; i++) d[i] = (uint32_t)x; __m256i r; memcpy(&r, d, 32); return r; }
SHIM_INL __m256i _mm256_and_si256(__m256i a, __m256i b) { for (int i = 0; i < 4; i++) a.q[i] &= b.q[i]; return a; }
SHIM_INL __m256i _mm256_add_epi32(__m256i a, __m256i b) { uint32_t x[8], y[8]; memcpy(x, &a, 32); memcpy(y, &b, 32); for (int i = 0; i < 8; i++) x[i] += y[i]; __m256i r; memcpy(&r, x, 32); return r; }
SHIM_INL __m256i _mm256_sub_epi32(__m256i a, __m256i b) { uint32_t x[8], y[8]; memcpy(x, &a, 32); memcpy(y, &b, 32); for (int i = 0; i < 8; i++) x[i] -= y[i]; __m256i r; memcpy(&r, x, 32); return r; }
SHIM_INL __m256i _mm256_min_epi32(__m256i a, __m256i b) { int32_t x[8], y[8]; memcpy(x, &a, 32); memcpy(y, &b, 32); for (int i = 0; i < 8; i++) x[i] = x[i] < y[i] ? x[i] : y[i]; __m256i r; memcpy(&r, x, 32); return r; }
SHIM_INL __m256i _mm256_maskz_loadu_epi32(__mmask8 k, const void* p) {
  uint32_t x[8]; for (int i = 0; i < 8; i++) { x[i] = 0; if (k >> i & 1) memcpy(&x[i], (const char*)p + 4 * i, 4); } __m256i r; memcpy(&r, x, 32); return r; }
SHIM_INL __m256i _mm256_cvtepu8_epi32(__m128i a) { uint32_t x[8]; for (int i = 0; i < 8; i++) x[i] = (uint32_t)((a.q[0] >> (8 * i)) & 0xFF); __m256i r; memcpy(&r, x, 32); return r; }
// k ? the 32 bits at base + idx * scale : src
SHIM_INL __m256i _mm256_mmask_i32gather_epi32(__m256i src, __mmask8 k, __m256i idx, const void* base, int scale) {
  int32_t ix[8]; uint32_t x[8]; memcpy(ix, &idx, 32); memcpy(x, &src, 32);
  for (int i = 0; i < 8; i++) if (k >> i & 1) memcpy(&x[i], (const char*)base + (long long)ix[i] * scale, 4);
  __m256i r; memcpy(&r, x, 32); return r; }
#define SHIM_MCMP32_256(NAME, OP) \
  SHIM_INL __mmask8 NAME(__mmask8 k, __m256i a, __m256i b) { int32_t x[8], y[8]; memcpy(x, &a, 32); memcpy(y, &b, 32); \
    unsigned m = 0; for (int i = 0; i < 8; i++) m |= (unsigned)(x[i] OP y[i]) << i; return (__mmask8)(m & k); }
SHIM_MCMP32_256(_mm256_mask_cmplt_epi32_mask, <)
SHIM_MCMP32_256(_mm256_mask_cmpgt_epi32_mask, >)
SHIM_MCMP32_256(_mm256_mask_cmpge_epi32_mask, >=)
SHIM_INL __m256i _mm256_maskz_compress_epi32(__mmask8 k, __m256i a) {
  uint32_t x[8], y[8]; memcpy(x, &a, 32); memset(y, 0, 32); int n = 0; for (int i = 0; i < 8; i++) if (k >> i & 1) y[n++] = x[i]; __m256i r; memcpy(&r, y, 32); return r; }
SHIM_INL void _mm256_storeu_si256(__m256i* p, __m256i a) { memcpy((void*)p, &a, 32); }
// truncate each 32-bit lane to a byte; the upper 8 bytes are zero
SHIM_INL __m128i _mm256_cvtepi32_epi8(__m256i a) { uint32_t x[8]; memcpy(x, &a, 32); __m128i r; r.q[0] = 0; r.q[1] = 0; for (int i = 0; i < 8; i++) r.q[0] |= (uint64_t)(x[i] & 0xFF) << (8 * i); return r; }

// ---------------------------------------------------------------- 128-bit integers
SHIM_INL __m128i _mm_loadl_epi64(const __m128i* p) { __m128i r; memcpy(&r.q[0], (const void*)p, 8); r.q[1] = 0; return r; }
SHIM_INL void _mm_storel_epi64(__m128i* p, __m128i a) { memcpy((void*)p, &a.q[0], 8); }
SHIM_INL __mmask16 _mm_test_epi8_mask(__m128i a, __m128i b) {
  uint8_t x[16], y[16]; memcpy(x, &a, 16); memcpy(y, &b, 16); unsigned m = 0; for (int i = 0; i < 16; i++) m |= (unsigned)((x[i] & y[i]) != 0) << i; return (__mmask16)m; }
SHIM_INL __mmask16 _mm_testn_epi8_mask(__m128i a, __m128i b) {
  uint8_t x[16], y[16]; memcpy(x, &a, 16); memcpy(y, &b, 16); unsigned m = 0; for (int i = 0; i < 16; i++) m |= (unsigned)((x[i] & y[i]) == 0) << i; return (__mmask16)m; }
SHIM_INL __m128i _mm_maskz_loadu_epi8(__mmask16 k, const void* p) {
  uint8_t x[16]; for (int i = 0; i < 16; i++) x[i] = (k >> i & 1) ? ((const uint8_t*)p)[i] : 0; __m128i r; memcpy(&r, x, 16); return r; }

// ---------------------------------------------------------------- 512-bit doubles
SHIM_INL __m512d _mm512_setzero_pd() { __m512d r; for (int i = 0; i < 8; i++) r.v[i] = 0.0; return r; }
SHIM_INL __m512d _mm512_set1_pd(double x) { __m512d r; for (int i = 0; i < 8; i++) r.v[i] = x; return r; }
SHIM_INL __m512d _mm512_loadu_pd(const void* p) { __m512d r; memcpy(&r, p, 64); return r; }
SHIM_INL __m512d _mm512_maskz_loadu_pd(__mmask8 k, const void* p) {
  __m512d r; for (int i = 0; i < 8; i++) { double x = 0.0; if (k >> i & 1) memcpy(&x, (const char*)p + 8 * i, 8); r.v[i] = x; } return r; }
SHIM_INL void _mm512_mask_storeu_pd(void* p, __mmask8 k, __m512d a) { for (int i = 0; i < 8; i++) if (k >> i & 1) { double x = a.v[i]; memcpy((char*)p + 8 * i, &x, 8); } }
SHIM_INL bool shim_cmp_pd(double a, double b, int imm) {
  switch (imm) {
    case _CMP_EQ_OQ: return a == b;
    case _CMP_LT_OQ: return a < b;
    case _CMP_LE_OQ: return a <= b;
    case _CMP_GT_OQ: return a > b;
    case _CMP_GE_OQ: return a >= b;
    case _CMP_ORD_Q: return a == a && b == b;
    default: __builtin_trap(); } }
SHIM_INL __mmask8 _mm512_cmp_pd_mask(__m512d a, __m512d b, int imm) { unsigned m = 0; for (int i = 0; i < 8; i++) m |= (unsigned)shim_cmp_pd(a.v[i], b.v[i], imm) << i; return (__mmask8)m; }
SHIM_INL __mmask8 _mm512_mask_cmp_pd_mask(__mmask8 k, __m512d a, __m512d b, int imm) { return (__mmask8)(k & _mm512_cmp_pd_mask(a, b, imm)); }
SHIM_INL __m512d _mm512_add_pd(__m512d a, __m512d b) { __m512d r; for (int i = 0; i < 8; i++) r.v[i] = a.v[i] + b.v[i]; return r; }
SHIM_INL __m512d _mm512_sub_pd(__m512d a, __m512d b) { __m512d r; for (int i = 0; i < 8; i++) r.v[i] = a.v[i] - b.v[i]; return r; }
SHIM_INL __m512d _mm512_mul_pd(__m512d a, __m512d b) { __m512d r; for (int i = 0; i < 8; i++) r.v[i] = a.v[i] * b.v[i]; return r; }
// a < b ? a : b   (the second operand on a tie or a NaN)
SHIM_INL __m512d _mm512_min_pd(__m512d a, __m512d b) { __m512d r; for (int i = 0; i < 8; i++) r.v[i] = a.v[i] < b.v[i] ? a.v[i] : b.v[i]; return r; }
// k ? (a > b ? a : b) : src
SHIM_INL __m512d _mm512_mask_max_pd(__m512d src, __mmask8 k, __m512d a, __m512d b) {
  __m512d r; for (int i = 0; i < 8; i++) r.v[i] = (k >> i & 1) ? (a.v[i] > b.v[i] ? a.v[i] : b.v[i]) : src.v[i]; return r; }
// k ? a / b : 0
SHIM_INL __m512d _mm512_maskz_div_pd(__mmask8 k, __m512d a, __m512d b) { __m512d r; for (int i = 0; i < 8; i++) r.v[i] = (k >> i & 1) ? a.v[i] / b.v[i] : 0.0; return r; }
// k ? b : a
SHIM_INL __m512d _mm512_mask_blend_pd(__mmask8 k, __m512d a, __m512d b) { __m512d r; for (int i = 0; i < 8; i++) r.v[i] = (k >> i & 1) ? b.v[i] : a.v[i]; return r; }
// k ? a[idx[i] mod 8] : src
SHIM_INL __m512d _mm512_mask_permutexvar_pd(__m512d src, __mmask8 k, __m512i idx, __m512d a) {
  __m512d r; for (int i = 0; i < 8; i++) r.v[i] = (k >> i & 1) ? a.v[idx.q[i] & 7] : src.v[i]; return r; }
// bitwise
SHIM_INL __m512d _mm512_andnot_pd(__m512d a, __m512d b) { uint64_t x[8], y[8]; memcpy(x, &a, 64); memcpy(y, &b, 64); for (int i = 0; i < 8; i++) x[i] = ~x[i] & y[i]; __m512d r; memcpy(&r, x, 64); return r; }
SHIM_INL __m512d _mm512_xor_pd(__m512d a, __m512d b) { uint64_t x[8], y[8]; memcpy(x, &a, 64); memcpy(y, &b, 64); for (int i = 0; i < 8; i++) x[i] ^= y[i]; __m512d r; memcpy(&r, x, 64); return r; }
SHIM_INL double _mm512_reduce_min_pd(__m512d a) { double m = a.v[0]; for (int i = 1; i < 8; i++) m = a.v[i] < m ? a.v[i] : m; return m; }
SHIM_INL double _mm512_reduce_max_pd(__m512d a) { double m = a.v[0]; for (int i = 1; i < 8; i++) m = a.v[i] > m ? a.v[i] : m; return m; }
