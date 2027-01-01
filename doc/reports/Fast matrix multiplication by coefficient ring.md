# Fast matrix multiplication: the coefficient ring decides the record

*A survey of exact schemes by the ring of their coefficients, with their accuracy and their speed in practice. Status: 16 December 2026.*

## Summary

The best known schemes for fast matrix multiplication depend on the ring that their constants come from. A *scheme* multiplies two matrices with a fixed list of products, and its *rank* is the number of these products. The *coefficient ring* of a scheme holds its constants and decides the matrix entries for which the scheme is valid. Recursion turns a scheme into an upper bound on the *exponent* ω of matrix multiplication (Section 1).

- **The ring decides the 4×4 record.** Over every ring the best rank is 49, from Strassen's scheme applied twice. Over F₂, the field with two elements, it is 47. Where 2 is invertible it is 48, with *dyadic* coefficients: fractions whose denominators are powers of 2.
- **No integer 4×4 scheme of rank 48 is known.** A 2026 proof excludes integer schemes only from the symmetry class of the known 48.
- **The 3×3 rank over F₂ is exactly 23** (Tomar, October 2026). The same holds for integer coefficients. Over ℚ and ℂ the 3×3 rank lies between 19 and 23.
- **The best small exact scheme is not a 4×4 scheme.** Smirnov's 2013 scheme for a 3×3 by 3×6 product gives ω ≤ 2.7743 where 2 is invertible.
- **Asymptotic bounds near 2.371 have no practical use.** OpenAI preprints of October and November 2026 claim ω ≤ 9/4 and then ω = 9/4. Neither has peer review yet.
- **Gains in practice are modest.** One or two fast levels over a tuned library usually give 5 to 30% in floating point. Rounding error limits the depth.
- **Greg Sidebottom's work comes in at three points (Section 8).** He lowers additions of every-ring 3×3 schemes, times accurate schemes on an Apple M4 Pro, and builds on Tomar's proof with verified code.

**Table 1.** Best known ranks and exponents of exact schemes, by the ring of the matrix entries. The ranks 7 and 23 are proved optimal. "19 to 23" gives the proved lower bound and the best known scheme. The other ranks are the best known schemes.

| Ring of the matrix entries | 2×2 | 3×3 | 4×4 (exponent) | Best small-format scheme | Its exponent |
|---|---|---|---|---|---|
| Every ring (integer coefficients) | 7 | 23 | 49 (2.8074) | ⟨5,5,12;204⟩, Perminov, 2026 | 2.7972 |
| F₂ and other rings of characteristic 2 | 7 | 23 | 47 (2.7773) | ⟨4,4,4;47⟩, AlphaTensor, 2022 | 2.7773 |
| Rings where 2 is invertible: ℤ[1/2], ℚ, ℝ | 7 | 19 to 23 | 48 (2.7925) | ⟨3,3,6;40⟩, Smirnov, 2013 | 2.7743 |
| ℂ | 7 | 19 to 23 | 48 (2.7925) | ⟨3,3,6;40⟩, Smirnov, 2013 | 2.7743 |

Sources: 2×2 [1, 2]; 3×3 [3, 4]; 4×4 [5, 6, 7, 8]; best schemes [9, 10, 11]. For contrast, the best published asymptotic bound is ω < 2.371339 (2025) [12]. Section 5 keeps such bounds apart.

**The 4×4 chain in five steps.** A short account of this history runs: Strassen, then AlphaTensor over F₂, then a lift to ℂ, then Dumas, Pernet and Sedoglavic (DPS) to dyadic and integer coefficients. The sources confirm three steps and refine two:

1. **Strassen, 1969: confirmed.** Two levels of his 2×2 scheme give 49 products over every ring [5].
2. **AlphaTensor, 2022: confirmed.** Its 47 holds over F₂ and other rings of characteristic 2 only [6, 13].
3. **A lift to ℂ: refined.** Nobody lifted the 47. More than 100,000 schemes of rank 47 over F₂ fail to lift even to ℤ/4, the integers modulo 4 [13]. The complex scheme is a new scheme of rank 48 from AlphaEvolve (2025). Kaporin reported a complex 48 in 2024 [7, 14].
4. **DPS to dyadic, 2025: confirmed.** DPS moved AlphaEvolve's scheme to rational coefficients with denominators 2, 4 and 8 [8].
5. **To integers: refined.** The dyadic scheme multiplies integer matrices exactly, because ℤ lies inside ℤ[1/2]. But it is not an integer scheme, so it fails over F₂ and ℤ/4. No integer scheme of rank 48 is known, and the record for every ring stays at 49 [15, 16].

## 1. Terms used in this report

- **Scheme ⟨n,m,p;r⟩.** It multiplies an n×m matrix A by an m×p matrix B with r products. Each product multiplies a linear combination of entries of A by a linear combination of entries of B. Linear combinations of the products then give the result. The *format* ⟨n,m,p⟩ names the shape alone.
- **Level.** The schemes here keep A on the left in each product and never use commutativity. Thus their entries can be matrix blocks, and a scheme can call itself on its block products. Each call is one level.
- **Rank.** The rank of a scheme is r. The rank of a format over a ring is the smallest r of a scheme that is valid over that ring.
- **Exponent ω.** ω is the smallest number such that n×n matrices multiply in O(n^(ω+ε)) operations, for every ε > 0. Full recursion with ⟨n,m,p;r⟩ gives ω ≤ 3·ln r / ln(nmp), for example log₂ 7 ≈ 2.8074 for Strassen's scheme.
- **Coefficient ring.** A scheme with constants in a ring K is valid over every ring that K maps into, by a map that keeps sums and products.
  - Integer coefficients work over every ring. *Ternary* coefficients, in {−1, 0, 1}, are a special case.
  - Dyadic coefficients form the ring ℤ[1/2]. They work where 2 is invertible, for example over ℚ, ℝ, ℂ and F_p for odd primes p. They fail over F₂ and ℤ/4.
  - Rational coefficients with odd denominators, such as 1/3, still work in characteristic 2.
  - F₂ coefficients work only in rings of characteristic 2, where 1 + 1 = 0.
  - Complex coefficients need a square root of −1 in the ring.
- **Lift.** A lift of an F₂ scheme is a scheme over ℤ or ℚ that gives the F₂ scheme when its coefficients are read modulo 2.
- **Orbit.** Changes of basis on the three matrices move a scheme to another scheme of the same rank. These moves form the orbit of the scheme. They can change the coefficients and the rounding error, but not the rank.
- **Border rank.** An approximate scheme gives the exact product only in a limit ε → 0. The border rank is the smallest rank of such a scheme. It drives asymptotic bounds, not practical code.
- **Growth factor γ.** In floating point, each level multiplies the worst-case bound on the rounding error by γ. Its value depends on the norms that measure the inputs and the error. With full recursion on a k×k scheme, the bound grows like n^(log_k γ), and log_k γ is the *error-bound exponent*.

Many 2025 and 2026 results are preprints without peer review. The report marks claims that its sources did not confirm as *unverified*, and its own deductions as *(reasoning)*.

## 2. Every ring first, then fractions (1969 to 2013)

Strassen's 1969 scheme multiplies 2×2 matrices with 7 products and ternary coefficients [5]. It never uses commutativity, so it works over every ring [17]. Winograd's variant keeps 7 products and cuts the additions from 18 to 15 [17]. Seven is optimal over every field: Hopcroft and Kerr proved it over F₂ and Winograd over ℚ, both in 1971 [2]. Landsberg proved in 2006 that the border rank is also 7, and Bläser, Christandl and Zuiddam gave proofs for every field in 2017 [18, 1].

Laderman's 1976 scheme multiplies 3×3 matrices with 23 products and ternary coefficients, but log₃ 23 ≈ 2.854 is worse than Strassen's exponent [19, 20]. In 2019 Heule, Kauers and Seidl found more than 13,000 inequivalent schemes of rank 23 over F₂ with a SAT solver (a solver for Boolean satisfiability) [20]. They lifted almost all of them to ternary coefficients [20]. Fractions gave the first exact schemes below log₂ 7. Pan's trilinear aggregation (1978) multiplied 70×70 matrices with 143,640 products, which gives ω ≤ 2.7951 [21]. In 2025 Schwartz and Zwecher reached 2.773203 with a 44×44 base case and rational constants [22].

Among small formats, Smirnov's ⟨3,3,6;40⟩ of 2013 gives 2.7743, and no small exact scheme beats it in December 2026 [10, 23]. Its coefficients are dyadic, so it fails in characteristic 2 [11]. The best integer ⟨3,3,6⟩ scheme has rank 42 and gives 2.8110, worse than log₂ 7 [11]. Searches with ternary coefficients, over F₂ and over F₃ all stop at 42 [24]. In 2026 Moran, Schwartz and Yuan proved that the orbit of Smirnov's scheme holds no integer scheme [15].

## 3. F₂ becomes the search ground (2019 to 2026)

Over F₂ a product is an AND and a sum is an XOR, so Heule, Kauers and Seidl searched over F₂ [20]. Most record searches now run over F₂ and then try to lift by Hensel steps to ℤ/4, ℤ/8 and on [25]. Each step solves a linear system over F₂, and when it has no solution the record stays an F₂ record [25].

AlphaTensor (Fawzi and 12 coauthors, Nature, 2022) found ⟨4,4,4;47⟩ and ⟨5,5,5;96⟩ over F₂ by reinforcement learning, against 49 and 98 in standard arithmetic [6]. In standard arithmetic it lowered ⟨4,5,5⟩ from 80 to 76 [6]. Kauers and Moosbauer showed that the 47 and the 96 hold only in characteristic 2 [13]. None of their own more than 100,000 schemes of rank 47 lifts even to ℤ/4 [13]. Failed lifts do not prove that the integer rank is 48 or more, because an untested F₂ scheme can still lift (reasoning).

Flip-graph searches walk between schemes by small changes [13]. They lowered ⟨5,5,5⟩ over F₂ to 95 in 2022 and to 94 in 2023 [13, 26]. In 2025 Moosbauer and Poole found ⟨5,5,5;93⟩ and ⟨6,6,6;153⟩ over F₂ and lifted both to ℤ, so both hold over every ring [27]. Kauers and Wood found about thirty records modulo 2 first; some lift only with odd denominators, and three hold only over F₂ [25]. Perminov's searches cover 680 formats up to 16×16×16, and his table lists the best rank with ternary, integer and non-integer coefficients [24, 16]. No source here reports an F₂ scheme for 4×4 below 47.

The sources disagree on the ring of AlphaTensor's ⟨3,4,5;47⟩:
- Arai, Ichikawa and Hukushima list it among the characteristic-2 records [26]. The sources did not confirm that AlphaTensor's own scheme also holds in standard arithmetic.
- Sedoglavic's Lille catalogue credits it to AlphaTensor with no ring, and Perminov's table reaches 47 with ternary coefficients [28, 16].

So rank 47 for ⟨3,4,5⟩ holds over every ring today. This report does not decide which ring AlphaTensor's own scheme used.

## 4. 48 over ℂ, then dyadic coefficients (2024 to 2026)

Kaporin reported a complex ⟨4,4,4;48⟩ in 2024, found numerically; the sources did not confirm that it is exact [14]. AlphaEvolve, a coding agent of Google DeepMind, published an exact complex ⟨4,4,4;48⟩ in May 2025 [29, 7]. Its entries are integers or half-integers, and Moran, Schwartz and Yuan give its ring as ℚ[i] [7, 15]. AlphaEvolve's paper calls it the first improvement on Strassen for 4×4 complex matrices in 56 years [7]. DPS credit Kaporin with an earlier, similar announcement [8]. This report takes no side on priority; the two schemes are not equivalent [15].

DPS moved AlphaEvolve's scheme along its orbit to rational coefficients with denominators 2, 4 and 8 [8]. The result works in every ring where 2 is invertible. Its current abstract excludes only rings of characteristic 2, which is wider than the condition, since 2 has no inverse in ℤ/4 (reasoning). For real matrices the dyadic form removes complex arithmetic. In 2026 DPS made the scheme more accurate, and with Stapleton and Tichavský they cut its other operations to 204 [30, 31]. The rank stayed at 48.

No integer ⟨4,4,4;48⟩ is known, and no source excludes one outside AlphaEvolve's orbit. Moran, Schwartz and Yuan found a product of the scheme's matrices with trace 1/2 [15]. No change of basis makes this trace an integer, so AlphaEvolve's orbit holds no integer scheme [15]. Perminov's table lists 49 for ternary and integer coefficients [16]. Characteristic 2 gives no obstruction, because F₂ already has 47 (reasoning). The 48 is also no exponent record: log₄ 48 ≈ 2.7925 is above Smirnov's 2.7743 over the same rings.

## 5. Best exponents by ring, apart from the galactic bounds

Table 1 gives the best small-format exponents. The runners-up are ⟨3,4,6;54⟩ with ternary coefficients over every ring (2.7982) and ⟨4,4,4;48⟩ where 2 is invertible (2.7925) [7, 24, 8]. Over ℂ no complex-only scheme does better: AlphaEvolve's complex ⟨3,4,7;63⟩ (2.8052) also has a rational form [15, 8]. Perminov's non-integer column lists ⟨16,16,16;2228⟩ (2.7804), but the sources identify neither its scheme nor its ring, and the Lille catalogue shows 2304 [16, 28]. This report treats 2228 as unverified. The Lille catalogue has no ring column, so its best ranks mix rings [28].

For lower bounds and lifts the rings form three tiers [32, 11, 13]:
1. ℤ and rationals with odd denominators: a scheme reads modulo 2 as an F₂ scheme with no more products.
2. Coefficients that need 1/2, such as dyadic ones and AlphaEvolve's: the scheme has no image in characteristic 2.
3. F₂ only: the scheme does not lift.

**Table 2.** Asymptotic bounds on ω. None of them gives practical code.

| Date | Authors | Bound | Status |
|---|---|---|---|
| 1990 | Coppersmith, Winograd | ω < 2.3755 | published [33] |
| 2025 | Alman, Duan, Vassilevska Williams, Xu, Xu, Zhou | ω < 2.371339 | published, SODA 2025 [12] |
| Aug 2026 | Dupont and 9 coauthors, with AlphaEvolve | ω < 2.371177 | preprint, unverified [34] |
| Oct 2026 | Zadeh | ω < 2.37115924 | preprint, unverified [35] |
| Oct 2026 | OpenAI | ω ≤ 9/4 | claim not on arXiv; two preprints re-derive it; unverified [36, 37] |
| Nov 2026 | OpenAI | ω = 9/4 | claim with a matching lower bound; unverified [38] |

These bounds use approximate schemes, huge tensor powers or non-constructive arguments, and their hidden constants rule out use [33, 39]. Pass gives a constructive 9/4 + γ for integer matrices, and his abstract gives no bound on the constants [37]. Practical schemes stay between 2.77 and 2.81.

## 6. Accuracy: the point on the orbit matters

Exact arithmetic has no rounding error: over F₂, F_p, ℤ and ℚ every correct scheme returns the exact product. Thus the FFLAS-FFPACK authors prefer Winograd's variant over prime fields [40]. In floating point the conventional algorithm meets a componentwise bound, but fast schemes meet only a normwise bound (componentwise: each entry's error is small against |A|·|B|; normwise: against ‖A‖·‖B‖) [41, 42]. A componentwise bound needs about n³ operations (Miller, 1975, as cited in [41]). In the max-entry norm, Strassen's bound grows like n^3.585 and Winograd's like n^4.170 [30]. Normwise stable algorithms still reach every exponent above ω [41].

The growth factor depends on the point of the orbit. For 2×2 the conventional algorithm attains the minimum, 8, while Strassen's scheme has 14.83 and Winograd's 17.85 [43]. DPS found a point on Strassen's orbit with 12.07, against a lower bound of 11.755 for every scheme with 7 products [44]. The sources found no accuracy study of AlphaEvolve's complex scheme.

For ⟨4,4,4;48⟩ with inputs measured in a 2-norm, the 2026 DPS point lowers the error-bound exponent from 2.628 to 2.335 [30]. Strassen's scheme has 2.772 in this setting [30]. With inputs measured in the max norm, Strassen keeps the best bound, 3.585 against 3.605 [30]. In tests the 48 variants came close to the conventional algorithm [30].

The sources disagree on schemes in an alternative basis. Schwartz, Toledo, Vaknin and Wiernik report a first error bound and call these schemes fast and stable (known from search excerpts; unverified) [45]. DPS state that the basis changes always inflate the growth factor, and that they did not reproduce a claim of an unchanged growth factor [46].

Low precision cuts the safe depth. In Andersen's tests on Apple GPUs, one level of Winograd's variant raised the FP16 error from 0.036% to 0.097%, and two levels to 0.26% [47]. He allows two levels in FP16 and one in BF16, two 16-bit formats [47]. In FP8, Xie and coauthors chose an optimal point of Strassen's orbit and cut 10 to 55% of its excess loss on two language models [48]. Demmel and six coauthors grade the classical BLAS (Basic Linear Algebra Subprograms) libraries A, componentwise, and Strassen-like schemes C, normwise [49].

## 7. Speed in practice

A BLAS library provides GEMM, the general matrix multiply. One Strassen level saves 1 product in 8, so it is at most 8/7 ≈ 1.14 times as fast [47]. Two levels are at most 64/49 ≈ 1.31 times as fast [47]. The block additions cost memory traffic, not only operations.

- **CPUs.** Benson and Ballard measured about 20% over Intel MKL on one core, but only about 5% on 24 cores, because additions need bandwidth [50]. Huang and coauthors fused the additions into the packing of the BLIS library and lowered the crossover size to about 500 [51].
- **GPUs.** The SubCuber compiler reports up to 12% with one level and 22% with two on A100 and H200 GPUs [52]. On Apple GPUs Andersen measured 1.01 to 1.21 times the best cubic GEMM [47].
- **Vendors.** The BLAS tests expect grade A, which rules out Strassen-like schemes in a default GEMM [49]. IBM's ESSL ships an opt-in Strassen routine and warns that some scalings make it unstable [53].
- **Exact libraries.** FFLAS-FFPACK gains 13 to 29% with Winograd's variant at n = 10,000 over prime fields [40]. M4RI combines it with the Method of the Four Russians over F₂ [54]. No source reports a library that uses AlphaTensor's 47.
- **AI search.** AlphaTensor reported 10 to 20% from schemes tuned to a GPU or a TPU [55]. These floating-point gains cannot use the 47, which works only over F₂ (reasoning). AlphaEvolve's 23% faster Gemini kernel came from better tiling, not from its 48 [29].

Additions set the leading coefficient. With full recursion, a scheme ⟨n₀,n₀,n₀;r⟩ with q additions costs about (1 + q/(r − n₀²))·n^ω operations (reasoning). Strassen's 18 additions give 7, Winograd's 15 give 6, and the 12 of Karstadt and Schwartz in a changed basis give 5 (reasoning, from the counts in [56]). The dyadic ⟨4,4,4;48⟩ with 204 operations gives 7 + 3/8, and its authors claim no measured speedup [31]. Table 3 shows the additions of 3×3 schemes of rank 23; none of these papers reports a timing.

**Table 3.** Additions per level of 3×3 schemes of rank 23.

| Additions | Change of basis | Authors, date | Sources |
|---|---|---|---|
| 98 | no | Laderman, 1976, naive form | [56] |
| 62 | no | Mårtensson, Stankovski Wagner, 2024 | [56] |
| 58 | no | Perminov, December 2025 | [57] |
| 56 | no | Sun, April 2026 | [58] |
| 55 | no | Karunaratne, Idamekorala, July 2026; Sidebottom, October 2026 | [59, 60] |
| 51, plus 5 for the basis changes | yes | Stapleton, Perminov, September 2026 | [61] |
| 51, plus 11 for the basis changes | yes | Sidebottom, October 2026 | [62] |

## 8. Where Greg Sidebottom's work comes in

### 8.1 Additions for 3×3 schemes over every ring

Sidebottom's first 3×3 paper gives 55 additions, 13 + 14 for the inputs and 28 for the output, with no change of basis [60]. Its coefficients are 0 and ±1, and a proof in the Lean 4 proof assistant checks it over every ring [60]. Exact costs over F₂ bound every choice of signs over ℤ, and they show that only one class of the Heule–Kauers–Seidl database reaches 55 [60]. Two sources claim 55, and this report assigns no priority:
- Karunaratne and Idamekorala posted 55 (13 + 14 + 28) on arXiv on 28 July 2026, from Perminov's scheme cr58_cn122 [59].
- Sidebottom's paper appeared on arXiv on 20 October 2026, with the date line 5 July 2026 [60]. It starts from Perminov's scheme cn122 and lists Sun's 56 as the previous record [60].

His second paper gives 51 additions per level in the alternative basis of Karstadt and Schwartz, with 4 + 4 + 3 additions for the basis changes [62]. The basis changes are integer maps with integer inverses, so the scheme works over every ring, and Lean 4 checks it [62]. Stapleton and Perminov posted a different 51 first, and the paper calls its own work independent and complementary [62, 61]. A sweep of the 17,376 schemes of the database finds four classes at 51 and none at 50 [62]. It also shows that addition chains that are optimal over F₂ often have no valid signs over ℤ: the lifting problem of Section 3, now for additions [62].

### 8.2 Accurate fast schemes on an Apple M4 Pro

His third paper mixes accurate levels over Apple's Accelerate GEMM with a calibrated planner (the GEMM runs on the SME matrix units of Arm's Scalable Matrix Extension) [63]. The levels are DPS points of ⟨2,2,2;7⟩ (coefficients in ℚ(√3)), ⟨4,4,4;48⟩ (dyadic, 262 operations) and ⟨3,3,6;40⟩ (coefficients ±1/2) [63]. The plans run 1.20 to 1.88 times as fast as Accelerate's GEMM, with 0.38 to 0.61 of its error on well-scaled inputs [63]. With the GPU as a second engine, single precision reaches 3.1 times [63]. Winograd's variant over the same GEMM is 1.21 to 1.54 times slower than the plans and has 1.9 to 9.7 times their error [63]. Badly scaled inputs need exact power-of-two scaling, and inputs whose magnitudes cross between blocks defeat the plans [63].

The paper finds that in floating point the growth factor matters more than the ring: rescaling a level by 3 or 5/7 changed the error by about 1% [63]. The 3×3 schemes of rank 23 stayed out of the planner's menu, because their error grows too fast for what they save [63]. The sources found no other published timing of a 4×4 scheme of rank 48 (a negative search result).

### 8.3 The mat_mul repository

The mat_mul repository groups exact schemes by ring: integer, dyadic, other rationals and F₂ [64]. It holds the two 3×3 schemes above with Lean proofs [64]. It also holds a ⟨4,4,4;48⟩ program with 201 operations for rings where 2 is invertible, and a ⟨4,4,4;47⟩ program with 166 XORs for characteristic 2 [64]. The 2026 paper of DPS, Stapleton and Tichavský gives 204 and 170 for these [31].

### 8.4 The matmul_f2 project and Tomar's theorem

Tomar proved in October 2026 that the rank of ⟨3,3,3⟩ over F₂ is 23 [3]. He used the substitution method, Rudich and Rousseau's table of 496 classes of subspaces, and exhaustive searches at rank 22 [3]. Two Lean 4 proofs check the result, one with compiled checks and one in the Lean kernel alone [3]. The paper reports about 478,000 vCPU-hours (hours of virtual CPUs) of machine time for the first, in its Section 8.4, and about 530,000 for the second [3]. His theorem ends a fast 2026 chain of bounds over F₂: 20 in March, 21 in September, 22 on 1 October and 23 on 8 October [2, 65, 32, 3].

The matmul_f2 project builds on Tomar's proof, programs and data, and its programs use his exact counts as gates [66]. Its first aim was to run his searches again with about 500 CPU-hours on one Apple M4 Pro, about a thousandth of his published run [66]. Runs in December 2026 took 450.6 CPU-hours, or 217.5 CPU-hours and 5.05 GPU-hours with one case on the GPU [66]. The comparison is not like for like: his run also made certificates and checked them in Lean, and these programs do neither [66]. The project calls its runs a recomputation, not a proof [66].

Verus is a tool that proves properties of Rust code. A Rust program verified with Verus proved the results of all 88 enumerations of Tomar's proof again, in 162.3 CPU-hours [67]. A theorem in Verus derives rank ≥ 23 from two premises: the reduction that joins the parts, and the refutation of each part [67]. The second premise is proved for three of the five parts; the two searches at rank 22 stay open [67].

Work committed on 16 December 2026 reduces the first premise to three named statements [68]. Lean proofs by Rudich and Rousseau and by Tomar cover two of them [68]. The third is the completeness of the search at rank 22, and a verified search that started that day targets it [68]. The check of the class bounds behind this covers the 66 small classes so far [68].

### 8.5 Why F₂ lower bounds matter for the addition papers

An integer scheme read modulo 2 is an F₂ scheme with no more products, so every F₂ lower bound binds integer schemes [32, 3]. By an argument of Hopcroft and Kerr, this also covers recursive algorithms with integer constants [3]. Thus Tomar's Corollary 1.2 gives rank 23 for 3×3 with integer coefficients [3]. The transfer fails for upper bounds, as the 47 shows, and it stops at rings where 2 is invertible [32, 3]. So a 3×3 scheme of rank 22 with a coefficient 1/2 stays possible, but log₃ 22 ≈ 2.814 does not beat Strassen (reasoning).

For Sidebottom's two 3×3 papers this has a direct meaning. Their schemes have integer coefficients, so rank 23 is optimal for them. The cost of a 3×3 level for every ring can fall only through additions, basis changes and memory traffic. The 55 and the 51 lower exactly these terms. None of the three papers cites Tomar's 23, which appeared on 8 October 2026, and a later version can state this optimality directly [3, 60, 62, 63].

### 8.6 Open questions, by ring

- **Every ring:** an integer ⟨4,4,4;48⟩, or an integer ⟨3,3,6⟩ of rank 41, which gives 2.7929, below log₂ 7 (reasoning).
- **Characteristic 2:** a ⟨4,4,4⟩ scheme of rank 46. The matmul_f2 project names ⟨3,3,4⟩, ⟨3,4,4⟩ and ⟨4,4,4⟩ over F₂ as its next targets, and F₂ lower bounds for them also bind integer schemes [66].
- **ℚ and ℂ:** the 3×3 rank between 19 and 23. Rank 21 gives log₃ 21 ≈ 2.7712, below every small scheme known (reasoning).
- **Practice:** no source times AlphaTensor's 47 in an F₂ library, or the 3×3 addition records against a tuned GEMM.

The coefficient ring is part of every record. A table or a claim without its ring mixes three kinds of scheme: schemes for every ring, schemes for characteristic 2 only, and schemes that need 1/2.

## References

1. Bläser, Christandl, Zuiddam. [Support rank of 2×2 matrix multiplication is 7 over every field.] arXiv:1705.09652, 2017; Chicago J. Theor. Comput. Sci. 2018. https://arxiv.org/abs/1705.09652
2. Wang. [Lower bound 20 for ⟨3,3,3⟩ over F₂, with machine-checkable certificates; also cites Hopcroft and Kerr (1971) and Winograd (1971).] arXiv:2603.07280, v1 7 March 2026, v11 29 August 2026. https://arxiv.org/abs/2603.07280
3. Tomar. The rank of 3x3 matrix multiplication over F2 is 23. arXiv:2610.11823, v1 8 October 2026, v3 19 October 2026. https://arxiv.org/abs/2610.11823 (Lean proofs: https://github.com/tejasvi/rank333-f2 and https://github.com/tejasvi/rank333-f2-kernel)
4. Bläser. On the complexity of the multiplication of matrices of small formats. J. Complexity 19(1):43–60, 2003. https://doi.org/10.1016/S0885-064X(02)00007-9 (DOI from catalogue records; page not read)
5. Strassen. Gaussian elimination is not optimal. Numer. Math. 13(4):354–356, 1969. https://doi.org/10.1007/BF02165411
6. Fawzi and 12 coauthors (AlphaTensor). Discovering faster matrix multiplication algorithms with reinforcement learning. Nature 610:47–53, 2022. https://doi.org/10.1038/s41586-022-05172-4
7. Novikov and 17 coauthors (AlphaEvolve). AlphaEvolve: A coding agent for scientific and algorithmic discovery. arXiv:2506.13131, 16 June 2025. https://arxiv.org/abs/2506.13131
8. Dumas, Pernet, Sedoglavic. A non-commutative algorithm for multiplying 4x4 matrices using 48 non-complex multiplications. arXiv:2506.13242, v1 16 June 2025, v7 27 July 2026. https://arxiv.org/abs/2506.13242
9. Perminov. Meta Flip Graph meets Serendipitous Product: new Fast Matrix Multiplication results. arXiv:2606.02480, v2 5 June 2026. https://arxiv.org/abs/2606.02480
10. Smirnov. The bilinear complexity and practical algorithms for matrix multiplication. Comput. Math. Math. Phys. 53(12):1781–1795, 2013. https://doi.org/10.1134/S0965542513120129
11. Kauers, Moosbauer. Some new non-commutative matrix multiplication algorithms of size (n,m,6). arXiv:2306.00882, 2023. https://arxiv.org/abs/2306.00882
12. Alman, Duan, Vassilevska Williams, Xu, Xu, Zhou. More Asymmetry Yields Faster Matrix Multiplication. SODA 2025; arXiv:2404.16349. https://arxiv.org/abs/2404.16349
13. Kauers, Moosbauer. Flip graphs for matrix multiplication. arXiv:2212.01175, 2022; ISSAC 2023. https://arxiv.org/abs/2212.01175
14. Kaporin. Finding complex-valued solutions of Brent equations using nonlinear least squares. Comput. Math. Math. Phys. 64(9):1881–1891, 2024. https://doi.org/10.1134/S0965542524701021 (not read; known through citing papers)
15. Moran, Schwartz, Yuan. Complex to Rational Fast Matrix Multiplication. arXiv:2602.13171, 13 February 2026. https://arxiv.org/abs/2602.13171
16. Perminov. FastMatrixMultiplication rank table, docs/ranks.md (undated; read 16 December 2026). https://github.com/dronperminov/FastMatrixMultiplication/blob/master/docs/ranks.md
17. Wikipedia. Strassen algorithm (read 16 December 2026). https://en.wikipedia.org/wiki/Strassen_algorithm
18. Landsberg. [Border rank of 2×2 matrix multiplication is 7.] J. Amer. Math. Soc. 19(2):447–459, 2006. https://arxiv.org/abs/math/0407224
19. Laderman. A noncommutative algorithm for multiplying 3×3 matrices using 23 multiplications. Bull. Amer. Math. Soc. 82(1):126–128, 1976. https://doi.org/10.1090/S0002-9904-1976-13988-2
20. Heule, Kauers, Seidl. New ways to multiply 3×3-matrices, arXiv:1905.10192, 2019, https://arxiv.org/abs/1905.10192; and Local search for fast matrix multiplication, SAT 2019, https://arxiv.org/abs/1903.11391
21. Pan. Better late than never [retrospective on trilinear aggregation]. arXiv:1411.1972, 2014. https://arxiv.org/abs/1411.1972
22. Schwartz, Zwecher. Towards Faster Feasible Matrix Multiplication by Trilinear Aggregation. arXiv:2508.01748, 2025. https://arxiv.org/abs/2508.01748
23. Chatain Lacelle. A catalog of fast matrix multiplication algorithms with exhaustive derivations. arXiv:2606.13408, 2026. https://arxiv.org/abs/2606.13408
24. Perminov. Fast Matrix Multiplication in Small Formats: Discovering New Schemes with an Open-Source Flip Graph Framework. arXiv:2603.02398, 2 March 2026. https://arxiv.org/abs/2603.02398
25. Kauers, Wood. Exploring the Meta Flip Graph for Matrix Multiplication. arXiv:2510.19787, 22 October 2025. https://arxiv.org/abs/2510.19787
26. Arai, Ichikawa, Hukushima. Adaptive Flip Graph Algorithm for Matrix Multiplication. arXiv:2312.16960; ISSAC 2024. https://arxiv.org/abs/2312.16960
27. Moosbauer, Poole. Flip Graphs with Symmetry and New Matrix Multiplication Schemes. arXiv:2502.04514, 6 February 2025. https://arxiv.org/abs/2502.04514
28. Sedoglavic. Yet another catalogue of fast matrix multiplication algorithms. Université de Lille (read 16 December 2026). https://fmm.univ-lille.fr/ (16×16×16 page: https://fmm.univ-lille.fr/16x16x16.html)
29. Google DeepMind. AlphaEvolve: a Gemini-powered coding agent for designing advanced algorithms. Blog, 14 May 2025. https://deepmind.google/discover/blog/alphaevolve-a-gemini-powered-coding-agent-for-designing-advanced-algorithms/
30. Dumas, Pernet, Sedoglavic. A more accurate rational non-commutative algorithm for multiplying 4×4 matrices using 48 multiplications. arXiv:2603.18699, v3 29 July 2026. https://arxiv.org/abs/2603.18699
31. Dumas, Pernet, Sedoglavic, Stapleton, Tichavský. Fast matrix multiplication via recursive ⟨4x4x4:48⟩ algorithms into practice. arXiv:2609.12027, v2 2 October 2026. https://arxiv.org/abs/2609.12027
32. Rudich, Rousseau. Lower Bound of 22 for 3x3 Matrix Multiplication over the Integers. arXiv:2610.01639, 1 October 2026. https://arxiv.org/abs/2610.01639
33. Le Gall. Powers of tensors and fast matrix multiplication. ISSAC 2014; arXiv:1401.7714. https://arxiv.org/abs/1401.7714
34. Dupont and 9 coauthors. Improving the matrix multiplication exponent with modern optimization and AlphaEvolve. arXiv:2608.16884, 17 August 2026. https://arxiv.org/abs/2608.16884
35. Zadeh. A faster matrix multiplication algorithm through structured optimization. arXiv:2610.10593, 6 October 2026. https://arxiv.org/abs/2610.10593
36. Amanov, van den Berg, Zuiddam. Multiplying matrices via polynomials: exposition and barriers. arXiv:2610.30054, 21 October 2026. https://arxiv.org/abs/2610.30054
37. Pass. Matrix Multiplication from Polynomial Packings: A Constructive and Elementary Proof of ω ≤ 9/4. arXiv:2610.28627, October 2026. https://arxiv.org/abs/2610.28627
38. OpenAI. The matrix multiplication exponent is nine fourths. Preprint on GitHub, 24 November 2026. https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/README.md
39. Wikipedia. Matrix multiplication algorithm (read 16 December 2026). https://en.wikipedia.org/wiki/Matrix_multiplication_algorithm
40. Dumas, Giorgi, Pernet. Dense linear algebra over word-size prime fields: the FFLAS and FFPACK packages. ACM Trans. Math. Softw. 35(3); arXiv:cs/0601133. https://arxiv.org/abs/cs/0601133
41. Demmel, Dumitriu, Holtz, Kleinberg. Fast matrix multiplication is stable. Numer. Math. 106(2):199–224, 2007. https://arxiv.org/abs/math/0603207
42. Ballard, Benson, Druinsky, Lipshitz, Schwartz. [Error bounds and diagonal scaling for fast matrix multiplication.] SIAM J. Matrix Anal. Appl. 37(4), 2016. https://doi.org/10.1137/15M1032168 (arXiv: https://arxiv.org/abs/1507.00687)
43. Dai, Lim. Numerical stability and tensor nuclear norm. Numer. Math., 2023; arXiv:2207.08769. https://arxiv.org/abs/2207.08769
44. Dumas, Pernet, Sedoglavic. Strassen's algorithm is not optimally accurate. ISSAC 2024; arXiv:2402.05630. https://arxiv.org/abs/2402.05630
45. Schwartz, Toledo, Vaknin, Wiernik. Alternative basis matrix multiplication is fast and stable. IPDPS 2024; Numer. Math. 158(3):1151–1185, 2026. https://doi.org/10.1007/s00211-026-01531-9 (known from search excerpts; unverified)
46. Dumas, Pernet, Sedoglavic. Towards automated generation of fast and accurate algorithms for recursive matrix multiplication. arXiv:2506.19405, 24 June 2025. https://arxiv.org/abs/2506.19405
47. Andersen. Strassen-Winograd Matrix Multiplies and Apple Silicon: Two Fast Things That Go Fast Together. arXiv:2612.03052, 2 December 2026. https://arxiv.org/abs/2612.03052
48. Xie, Xie, Cao, Ran, Yang, Xie. Fast Matrix Multiplication in fp8: Certified Coefficient Optimization and Measured Error. arXiv:2609.26077, 2026. https://arxiv.org/abs/2609.26077
49. Demmel, Henry, Kozachenko, Langou, Li, Riedy, Vanover. How to grade the accuracy of the BLAS. arXiv:2609.12307, 11 September 2026. https://arxiv.org/abs/2609.12307
50. Benson, Ballard. A framework for practical parallel fast matrix multiplication. PPoPP 2015; arXiv:1409.2908. https://arxiv.org/abs/1409.2908
51. Huang, Smith, Henry, van de Geijn. Strassen's algorithm reloaded. SC16; arXiv:1605.01078. https://arxiv.org/abs/1605.01078
52. Jangda. Compiling Strassen-like matrix multiplication algorithms to fast CUDA kernels (SubCuber). PLDI 2026. https://doi.org/10.1145/3808267 (not read; summary page: https://www.microsoft.com/en-us/research/?p=1170525)
53. IBM. ESSL Guide and Reference, _GEMMS (Winograd's variant of Strassen's method), AIX V3R3. https://wwwuser.gwdguser.de/~parallel/parallelrechner/p690_documentation/essl/html/essl124.html
54. Albrecht, Bard, Hart. Algorithm 898: efficient multiplication of dense matrices over GF(2). ACM Trans. Math. Softw., 2010; arXiv:0811.1714. https://arxiv.org/abs/0811.1714
55. DeepMind. Discovering novel algorithms with AlphaTensor. Blog, 5 October 2022. https://deepmind.google/discover/blog/discovering-novel-algorithms-with-alphatensor/
56. Mårtensson, Stankovski Wagner. The number of the beast: reducing additions in fast matrix multiplication algorithms for dimensions up to 666. ACDA 2025, pp. 47–60. https://doi.org/10.1137/1.9781611978759.4 (record: https://lup.lub.lu.se/record/b54757d4-d957-44b0-9faf-875735558313)
57. Perminov. [3×3 scheme of rank 23 with 58 additions.] arXiv:2512.21980, 26 December 2025. https://arxiv.org/abs/2512.21980
58. Sun. [3×3 scheme of rank 23 with 56 additions.] arXiv:2604.27645, 30 April 2026. https://arxiv.org/abs/2604.27645
59. Karunaratne, Idamekorala. [3×3 scheme of rank 23 with 55 additions.] arXiv:2607.28676, 28 July 2026. https://arxiv.org/abs/2607.28676
60. Sidebottom. A 55-Addition Rank-23 Scheme for 3×3 Matrix Multiplication via Exact Two-Sided Minimization. arXiv:2610.27451, 20 October 2026. https://arxiv.org/abs/2610.27451
61. Stapleton, Perminov. [51-addition alternative-basis kernel for 3×3 rank 23.] arXiv:2609.32388, 26 September 2026. https://arxiv.org/abs/2609.32388
62. Sidebottom. 51 Additions per Recursive Step for Rank-23 3×3 Matrix Multiplication, Machine-Checked over Arbitrary Rings. arXiv:2611.12907, submitted 17 October 2026. https://arxiv.org/abs/2611.12907
63. Sidebottom. Fast matrix multiplication: mixing fast, accurate schemes over a vendor GEMM, chosen by a calibrated planner. arXiv:2611.38484, 28 November 2026. https://arxiv.org/abs/2611.38484
64. Sidebottom. mat_mul repository (exact schemes by ring, with Lean proofs). https://github.com/gsidebottom/mat_mul
65. Wang. [Lower bound 21 for ⟨3,3,3⟩ over F₂.] arXiv:2609.06725, 6 September 2026. https://arxiv.org/abs/2609.06725
66. Sidebottom. matmul_f2 repository and README. https://github.com/gsidebottom/matmul_f2
67. Sidebottom. Verified Rust Code for the Rank of 3×3 Matrix Multiplication over F₂: What It Proves and What It Costs. 15 December 2026, revised 16 December 2026. https://github.com/gsidebottom/matmul_f2/blob/main/doc/verus_rank23.pdf
68. Sidebottom. verus_ckern README, stage records of the premises (stages R3 and R4 committed 16 December 2026). https://github.com/gsidebottom/matmul_f2/blob/main/matmul/r22/tomar_port_2026-12-08/verus_ckern/README.md

Titles in square brackets are descriptions, because the sources did not give the exact title.
