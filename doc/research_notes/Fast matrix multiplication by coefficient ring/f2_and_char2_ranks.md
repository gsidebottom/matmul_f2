# Matrix multiplication ranks over F₂ and other fields of characteristic 2, 1969 to December 2026

Conventions used in these notes (read first):

- ⟨n,m,p;r⟩ is a bilinear, non-commutative scheme that multiplies an n×m matrix by an m×p matrix with r multiplications. So r is an upper bound on the tensor rank of ⟨n,m,p⟩.
- "ω bound" is 3·ln r / ln(nmp), which is log_n r for a square n×n format. I computed every ω value in these notes myself, to 5 decimals; the sources do not give them unless stated.
- In the papers below, "Z₂" means the field with two elements, Z/2Z = F₂, not the 2-adic integers.
- A scheme is "valid in characteristic 2" if its coefficients lie in F₂, or in a ring that maps onto F₂. Such rings are Z and the rationals with odd denominators, for example Z[1/3]. A scheme that needs 1/2 has no image in characteristic 2.
- Every result in these notes is exact (tensor rank). None is approximate (border rank).

## 1. Dated list: which upper bounds (schemes) and lower bounds hold in characteristic 2, 1969 to December 2026?

### Takeaway
For 4×4, the best rank in characteristic 2 is still 47 (AlphaTensor, October 2022). It is two below the best rank that works over every field (49) and one below the best rational or complex rank (48, from 2025). No rank of 46 was found. For 5×5 and 6×6, the best known schemes (93 and 153, Moosbauer–Poole, February 2025) were found over F₂ and lifted to Z, so they work in every characteristic. For 3×3, a chain of 2026 papers raised the F₂ lower bound from 19 (Bläser 2003) to 20, 21, 22 and then 23. Laderman's 23 is therefore exactly optimal over F₂ and for integer coefficients.

### Cited Findings

#### Upper bounds: schemes valid in characteristic 2

| Date | Authors | Scheme(s) | Where the scheme is valid | ω bound | Source |
|---|---|---|---|---|---|
| 1969 | Strassen | ⟨2,2,2;7⟩ | Any ring. Arai et al. list it as the best known in characteristic 2. | 2.80735 | [Arai et al. table](https://arxiv.org/html/2312.16960v2); original Numer. Math. 13 (1969) 354–356, https://doi.org/10.1007/BF02165411 (bibliographic data from memory, page not fetched: unverified) |
| 1971 | Hopcroft, Kerr | ⟨2,2,3;11⟩, ⟨2,2,4;14⟩, ⟨2,3,3;15⟩, ⟨2,2,5;18⟩, ⟨2,3,4;20⟩, ⟨2,3,5;25⟩, ⟨2,4,4;26⟩, ⟨2,4,5;33⟩, ⟨2,5,5;40⟩ | Arai et al. list them as the best known in characteristic 2 | 2.81076 (⟨2,3,3;15⟩, the best of them) up to 2.89495 | [Arai et al. table](https://arxiv.org/html/2312.16960v2) |
| 1976 | Laderman | ⟨3,3,3;23⟩ | Integer coefficients, so also F₂ | 2.85405 | [Arai et al. table](https://arxiv.org/html/2312.16960v2); [Tomar abstract](https://arxiv.org/abs/2610.11823) |
| Aug 2011 | Courtois, Bard, Hulme | A new ⟨3,3,3;23⟩ from SAT solving of the Brent equations. The authors claim it "is NOT an equivalent variant" of Laderman's. | The abstract page does not name the ring | 2.85405 | [arXiv 1108.2830](https://arxiv.org/abs/1108.2830) |
| 2013 | Smirnov | ⟨3,3,4;29⟩, ⟨3,3,5;36⟩, ⟨3,4,4;38⟩ | Arai et al. list them as the best known in characteristic 2 | 2.81899, 2.82414, 2.81896 | [Arai et al. table](https://arxiv.org/html/2312.16960v2) |
| Mar/May 2019 | Heule, Kauers, Seidl | More than 13,000 mutually inequivalent ⟨3,3,3;23⟩, found over Z₂ and almost all lifted to Z | Z₂, and Z for almost all of them | 2.85405 | [arXiv 1903.11391](https://arxiv.org/abs/1903.11391); [arXiv 1905.10192](https://arxiv.org/abs/1905.10192) |
| 2021 | Sedoglavic, Smirnov | ⟨3,5,5;58⟩ | Arai et al. list it as the best known in characteristic 2 | 2.82139 | [Arai et al. table](https://arxiv.org/html/2312.16960v2) |
| 5 Oct 2022 | Fawzi et al. (AlphaTensor) | **⟨4,4,4;47⟩** and **⟨5,5,5;96⟩** | Z₂ only | 2.77729 and 2.83599 | [Nature 610, 47–53](https://www.nature.com/articles/s41586-022-05172-4); [Kauers–Moosbauer flip graphs](https://ar5iv.labs.arxiv.org/html/2212.01175) |
| 5 Oct 2022 | Fawzi et al. | ⟨3,4,5;47⟩, ⟨4,4,5;63⟩, ⟨4,5,5;76⟩ | Characteristic 2. ⟨4,4,5;63⟩ and ⟨4,5,5;76⟩ also hold in standard arithmetic. | 2.82107, 2.83645, 2.82122 | [Arai et al. table](https://arxiv.org/html/2312.16960v2); [Nature](https://www.nature.com/articles/s41586-022-05172-4); [flip graphs table](https://ar5iv.labs.arxiv.org/html/2212.01175) |
| 8–13 Oct 2022 | Kauers, Moosbauer | **⟨5,5,5;95⟩**, and a second ⟨4,4,4;47⟩ that is not equivalent to AlphaTensor's | Rings of characteristic 2 | 2.82948 and 2.77729 | [arXiv 2210.04045](https://arxiv.org/abs/2210.04045); [ar5iv text](https://ar5iv.labs.arxiv.org/html/2210.04045) |
| 2 Dec 2022 (ISSAC 2023, pp. 381–388) | Kauers, Moosbauer (flip graphs) | **⟨4,4,5;60⟩** over Z₂; ⟨4,4,5;62⟩ and ⟨5,5,5;97⟩ over every field; more than 100,000 ⟨4,4,4;47⟩ and more than 30,000 ⟨5,5,5;95⟩ over Z₂ | As stated in each item | 2.80305; 2.82550; 2.84243 | [arXiv 2212.01175](https://arxiv.org/abs/2212.01175); [ar5iv table 1](https://ar5iv.labs.arxiv.org/html/2212.01175); DOI 10.1145/3597066.3597120 as given in [Moosbauer–Poole's bibliography](https://arxiv.org/html/2502.04514v1) |
| 1 Jun 2023 | Kauers, Moosbauer | ⟨3,3,6;42⟩ with integer coefficients; ⟨2,6,6;56⟩ (down from 57); their characteristic-2 schemes for ⟨n,m,6⟩ are on GitHub | The 42 is integer, so it also holds in characteristic 2 | 2.81099; 2.82371 | [arXiv 2306.00882](https://arxiv.org/abs/2306.00882); [ar5iv text](https://ar5iv.labs.arxiv.org/html/2306.00882) |
| Dec 2023 (v2 16 Mar 2024; ISSAC 2024, pp. 292–298) | Arai, Ichikawa, Hukushima | **⟨4,5,5;73⟩** and **⟨5,5,5;94⟩** | Characteristic 2. The paper reports no lifting. | 2.79498; 2.82291 | [arXiv 2312.16960](https://arxiv.org/html/2312.16960v2); pages from [Moosbauer–Poole's bibliography](https://arxiv.org/html/2502.04514v1) |
| 6 Feb 2025 | Moosbauer, Poole | **⟨5,5,5;93⟩**, **⟨6,6,6;153⟩**. Both were found over F₂ with a symmetry and lifted to Z. | Every field | 2.81626; 2.80754 | [arXiv 2502.04514](https://arxiv.org/abs/2502.04514); [HTML](https://arxiv.org/html/2502.04514v1) |
| 16 Jun 2025 (arXiv) | Novikov et al. (AlphaEvolve) | No result in characteristic 2 | — | — | [arXiv 2506.13131 HTML](https://arxiv.org/html/2506.13131v1) |
| 22 Oct 2025 | Kauers, Wood (meta flip graph) | Better bounds for about 30 formats, all found mod 2 first. The improvements for (4,5,6), (3,7,8) and (3,8,8) "appear to work only over Z₂". From a garbled table, the ranks look like 89, 129 and 145 (unverified). | Some only Z₂, some Z, some only Q | 2.81273, 2.84534, 2.83979 if those ranks are right | [arXiv 2510.19787](https://arxiv.org/abs/2510.19787); [HTML](https://arxiv.org/html/2510.19787v1) |
| Nov 2025 (v2 29 Nov 2025) | Perminov (ternary meta flip graphs) | 30 rank improvements "over the binary field" (Z₂). Among them: ⟨4,4,8;94⟩, ⟨4,5,6;89⟩, ⟨4,5,9;133⟩, ⟨4,5,10;146⟩, ⟨5,5,12;217⟩, ⟨7,7,7;248⟩, ⟨7,8,8;302⟩, ⟨8,8,8;329⟩ | Z₂ | for example ⟨8,8,8;329⟩ gives 2.78731 and ⟨4,4,8;94⟩ gives 2.80911 | [arXiv 2511.20317v2 HTML, Table 3](https://arxiv.org/html/2511.20317v2) |
| 2 Mar 2026 | Perminov (open-source flip-graph framework) | Supports Z₂, Z₃ and {−1,0,1}. Reports 79 rank improvements and ⟨4,4,10;115⟩ (ω ≈ 2.80478 in the abstract). For (3,3,6), searches over Z_T, Z₂ and Z₃ "consistently stall at rank 42". | The abstract does not give the ring of the 115 scheme | 2.80479 | [arXiv 2603.02398](https://arxiv.org/abs/2603.02398); [HTML](https://arxiv.org/html/2603.02398v1) |
| 2–3 Dec 2026 | Koyfman | Flip graphs for one-step products of several inputs, for example abc: "best known one-step algorithms over GF(2) for 43 products"; 14 of them also hold over the integers. This is not ordinary two-matrix multiplication. | GF(2) | — | [arXiv 2612.03901](https://arxiv.org/abs/2612.03901) |

#### Lower bounds that hold over F₂

| Date | Authors | Bound | Field | Source |
|---|---|---|---|---|
| 1971 | Hopcroft, Kerr | ⟨2,2,n⟩ ≥ ⌈7n/2⌉, so ⟨2,2,2⟩ ≥ 7, ⟨2,2,3⟩ ≥ 11 and ⟨2,2,4⟩ ≥ 14. Also ⟨2,3,3⟩ ≥ 15. They mention ⟨2,3,4⟩ ≥ 19 without proof. | F₂ | Attributed in [Wang 2026, HTML v1](https://arxiv.org/html/2603.07280v1). The SIAM landing page for DOI 10.1137/0120004 returned HTTP 403, so the paper's bibliographic data are unverified. |
| 1971 | Winograd | ⟨2,2,2⟩ ≥ 7 | Q | [Wang 2026](https://arxiv.org/html/2603.07280v1) |
| 1999 | Bläser | ⟨l,m,n⟩ ≥ lm + mn + l − m + n − 3 for n ≥ l ≥ 2. Wang says this also holds over Q and F₂. | Algebraically closed fields | [Wang 2026](https://arxiv.org/html/2603.07280v1) |
| 2003 | Bläser | ⟨n,m,n⟩ ≥ 2mn + 2n − m − 2 for m ≥ n ≥ 3, which gives ⟨3,3,3⟩ ≥ 19 | Any field | [Wang 2026](https://arxiv.org/html/2603.07280v1) |
| 7 Mar 2026 (v11 29 Aug 2026) | Chengu Wang | ⟨3,3,3⟩ ≥ 20, "raising the bound of 19 that had stood since Bläser (2003)". Also a formal proof of ⟨2,3,4⟩ ≥ 19. Each bound comes with a machine-checkable certificate. | F₂ | [arXiv 2603.07280](https://arxiv.org/abs/2603.07280) |
| 6 Sep 2026 | Chengu Wang | ⟨3,3,3⟩ ≥ 21 | F₂ | [arXiv 2609.06725](https://arxiv.org/abs/2609.06725) |
| 1 Oct 2026 | Rudich, Rousseau | ⟨3,3,3⟩ ≥ 22 over F₂, carried over to algorithms with integer constants. Formalized in Lean. | F₂ and Z | [arXiv 2610.01639](https://arxiv.org/abs/2610.01639); [HTML](https://arxiv.org/html/2610.01639v1) |
| 8 Oct 2026 (v3 19 Oct) | Tomar | The rank of ⟨3,3,3⟩ over F₂ is 23. Certificates are checked in Lean 4. | F₂, and also integer coefficients | [arXiv 2610.11823](https://arxiv.org/abs/2610.11823) |

### Inferences
- The 4×4 results keep a hierarchy in place through December 2026: 47 in characteristic 2 only, 48 with 1/2 (rational or complex coefficients), and 49 over every ring. The only small formats where the characteristic-2 rank is still strictly below every other known rank are the 4×4 case and a few medium formats: ⟨4,4,5⟩ 60 against 61 or 62, ⟨4,5,5⟩ 73 against 76, and Kauers–Wood's and Perminov's Z₂-only formats. The 4×5×5 comparison assumes that I found no later improvement valid over every field; I did not check this exhaustively.
- Applying Bläser's 2003 formula as quoted by Wang gives ⟨4,4,4⟩ ≥ 34 and ⟨5,5,5⟩ ≥ 53 over every field, F₂ included. I found no lower bound for these formats specific to F₂.
- For 6×6 in characteristic 2 before February 2025, the product of Strassen's and Laderman's schemes gives ⟨6,6,6⟩ ≤ 7·23 = 161 over every ring. My inference: the record 160 that Moosbauer–Poole cite needs fractional coefficients, because Kauers–Moosbauer 2023 star it as such ([ar5iv 2306.00882](https://ar5iv.labs.arxiv.org/html/2306.00882)). So 161 was probably the best bound valid in characteristic 2 until 153 appeared.

### Gaps
- I did not fetch the original 1969–2003 papers (Strassen, Hopcroft–Kerr, Winograd, Laderman, Bläser). Their attributions come from 2023–2026 papers that cite them.
- Kauers–Wood's ranks for (4,5,6), (3,7,8) and (3,8,8) were read from a garbled HTML table. Perminov's Table 3 independently gives ⟨4,5,6;89⟩ over Z₂, which agrees. For (3,8,8), Perminov lists 145 as "equal to Q ring", but Kauers–Wood say the improvement "appears to work only over Z₂". This conflict is unresolved.
- I found no results specific to F₄ or to other fields F_{2^k} with k > 1. A scheme over F₂ works over every ring of characteristic 2, but the rank can drop over a larger field. I found no paper that studies this.

## 2. What were AlphaTensor's mod-2 results, why do they hold only in characteristic 2, and does the 4×4 rank-47 scheme lift to Z or Z/4?

### Takeaway
AlphaTensor (Nature, 5 October 2022) gave ⟨4,4,4;47⟩ and ⟨5,5,5;96⟩ in "modular arithmetic" (Z₂). In standard arithmetic it had 49 and 98 for these formats. Its other entries, ⟨3,4,5;47⟩, ⟨4,4,5;63⟩ and ⟨4,5,5;76⟩, are not specific to mod 2. Kauers and Moosbauer showed that the 47 and 96 schemes are "only valid in characteristic two" and are not the reduction of any scheme over Q. None of their own more than 100,000 rank-47 schemes over Z₂ lifts even to Z/4. Moosbauer–Poole (2025) state that several F₂ schemes from AlphaTensor and the flip-graph papers "can provably not be lifted". I found no proof that no rank-47 scheme exists over Z or Q. That question looks open. The best rank over Q is 48, and that scheme uses 1/2.

### Cited Findings
- AlphaTensor was published on 5 October 2022 in Nature, volume 610, issue 7930, pages 47–53. DOI 10.1038/s41586-022-05172-4. — [Nature](https://www.nature.com/articles/s41586-022-05172-4); [GitHub README BibTeX](https://github.com/google-deepmind/alphatensor)
- The paper defines modular arithmetic as multiplying matrices in the quotient ring Z₂, and standard arithmetic as working in ℝ. Its Methods say that in Z₂ the factor entries lie in {0, 1} and a modulo-2 operation follows each state update. — [Nature](https://www.nature.com/articles/s41586-022-05172-4)
- 4×4 over Z₂ needs 47 multiplications, against 49 for two levels of Strassen. The Extended Data Fig. 1 caption reads: "Algorithm for multiplying 4 × 4 matrices in modular arithmetic (Z2) with 47 multiplications". Applied recursively, this gives "a practical matrix multiplication algorithm in" Z₂ with complexity O(N^2.778). — [Nature](https://www.nature.com/articles/s41586-022-05172-4)
- In standard arithmetic AlphaTensor improved ⟨4,5,5⟩ from 80 to 76. The paper says the results for larger formats (n,m,p ≤ 12) combine smaller algorithms and are in ℝ arithmetic. — [Nature](https://www.nature.com/articles/s41586-022-05172-4)
- Arai et al.'s characteristic-2 table has a column for AlphaTensor ("AT"). It lists ⟨4,4,4⟩ 47, ⟨5,5,5⟩ 96, ⟨4,4,5⟩ 63, ⟨4,5,5⟩ 76 and ⟨3,4,5⟩ 47. For every smaller format the column equals the classical rank (7, 11, 14, 15, 18, 20, 23, 25, 26, 29, 33, 36, 38, 40, 58). — [Arai et al. HTML](https://arxiv.org/html/2312.16960v2)
- Kauers–Moosbauer's flip-graph table gives the earlier best ranks as follows. ⟨4,4,5⟩: 63 (Fawzi et al.), both over Z₂ and over every field. ⟨5,5,5⟩: 96 (Fawzi et al.) over Z₂ and 98 (Smirnov) over every field. ⟨4,4,4⟩: 47 over Z₂ and 49 (Strassen) over every field. — [ar5iv 2212.01175](https://ar5iv.labs.arxiv.org/html/2212.01175)
- Kauers–Moosbauer's October 2022 note gives the 5×5 record before AlphaTensor as 98 and credits it to Sedoglavic and Smirnov. The flip-graph table credits Smirnov alone. This is a small attribution difference. — [ar5iv 2210.04045](https://ar5iv.labs.arxiv.org/html/2210.04045)
- The Nature Methods state that integer-valued decompositions "lead to decompositions in arbitrary rings". The paper does not discuss lifting mod-2 schemes to the integers, and it does not explain why the 47 scheme fails in standard arithmetic. — [Nature](https://www.nature.com/articles/s41586-022-05172-4)
- Kauers–Moosbauer state that the Fawzi et al. schemes for (4,4,4) of rank 47 and (5,5,5) of rank 96 "are only valid in characteristic two and can be shown not to be the homomorphic image of a scheme for K=ℚ". — [ar5iv 2212.01175](https://ar5iv.labs.arxiv.org/html/2212.01175)
- Kauers–Moosbauer report that "none of our more than 100000 schemes of rank 47 for (n,m,p)=(4,4,4) ... can be lifted from ℤ2 to ℤ4". The same holds for more than 30,000 rank-95 schemes for (5,5,5) and for their rank-60 schemes for (4,4,5). — [ar5iv 2212.01175](https://ar5iv.labs.arxiv.org/html/2212.01175)
- Moosbauer–Poole write: "several of the matrix multiplication schemes discovered over F₂ in prior work [11, 16, 2] can provably not be lifted". Here [11] is Fawzi et al. (Nature 2022), [16] is Kauers–Moosbauer (flip graphs, ISSAC 2023), and [2] is Arai et al. (ISSAC 2024). — [Moosbauer–Poole HTML](https://arxiv.org/html/2502.04514v1)
- Moosbauer–Poole give one concrete way in which characteristic 2 differs. In their symmetric search, any move that creates a certain Strassen rank-one tensor creates it 6 times, "so it becomes 0 over F₂". They also note that "Orbits of size two will always lead to an even coefficient." Their symmetric 4×4 search found nothing below 49, "while schemes without symmetry exist with rank 47". — [Moosbauer–Poole HTML](https://arxiv.org/html/2502.04514v1)
- Hensel lifting moves a Z₂ scheme to Z/2^ℓ. Each step solves an inhomogeneous linear system over Z₂, which is sometimes unsolvable. Fractions with even denominators "have no homomorphic image in ℤ₂". — [Kauers–Wood HTML](https://arxiv.org/html/2510.19787v1)
- AlphaEvolve (arXiv, 16 June 2025) calls the rank-47 result "the very specific case of multiplying in the field with 2 elements". It says Strassen's rank-49 algorithm "works over any field". It presents its complex-valued 4×4 rank-48 scheme as the first improvement over Strassen in characteristic 0. — [AlphaEvolve HTML](https://arxiv.org/html/2506.13131v1)
- Four of AlphaEvolve's 13 new algorithms have coefficients in Z[1/2] or Z[1/2, i]. "Dumas et al. removed i but not 1/2." — [Kauers–Wood HTML](https://arxiv.org/html/2510.19787v1)
- The AlphaTensor repository stores standard-arithmetic factorizations in `factorizations_r.npz` and mod-2 factorizations in `factorizations_f2.npz`. — [GitHub README](https://github.com/google-deepmind/alphatensor)
- The title "FBHHRBNRSSSHK-Algorithm" of Kauers–Moosbauer's note is made of the initials of the 13 Nature authors: Fawzi, Balog, Huang, Hubert, Romera-Paredes, Barekatain, Novikov, Ruiz, Schrittwieser, Swirszcz, Silver, Hassabis, Kohli. — author list from [Moosbauer–Poole's bibliography](https://arxiv.org/html/2502.04514v1); [arXiv 2210.04045](https://arxiv.org/abs/2210.04045)

### Inferences
- Why some schemes hold only in characteristic 2: a scheme over F₂ solves the Brent equations mod 2. In some equations the integer sum of the products is 2 (or another even number) where it must be 0, and 1 + 1 = 0 hides this in F₂. A lift needs integer coefficients with the same image mod 2 that make every sum exact. The Hensel step from Z/2 to Z/4 is a linear system over F₂. If that system has no solution, then no scheme over Z, Z/4, the 2-adic integers, or Q with odd denominators reduces to the given F₂ scheme.
- Failure to lift particular schemes does not prove that the rank of ⟨4,4,4⟩ over Z or Q is at least 48. An integer rank-47 scheme would reduce mod 2 to some F₂ scheme of rank at most 47, but that scheme need not be among the more than 100,000 that Kauers–Moosbauer tested. A rational rank-47 scheme that needs 1/2 would not reduce mod 2 at all.
- Within AlphaTensor's Figure 3, only ⟨4,4,4⟩ (47 against 49) and ⟨5,5,5⟩ (96 against 98) are mod-2-only improvements. I base this on the three sources together: Arai's AT column, the Nature text, and the flip-graph table.
- The 4×4 rank-48 schemes need 1/2, so they do not exist in characteristic 2. In characteristic 2 the jump is from 47 straight to 49 for schemes valid over every ring.

### Gaps
- The Figure 3 table is an image, and the fetched text did not contain it. The earlier records ⟨4,4,5⟩ = 64 and ⟨3,4,5⟩ = 48 (Smirnov), and the claim that AlphaTensor's ⟨3,4,5;47⟩ also holds in standard arithmetic, come from my memory. They are unverified.
- I found no source on whether a rank-47 scheme exists over Z/4 or Z by any other route, or on a lower bound above 47 over Z or Q.
- The AlphaTensor README mentions 14,236 nonequivalent 4×4 algorithms (`alphatensor_14236_factorizations.npz`) but does not give their rank or arithmetic. I did not confirm whether they are rank-47 mod-2 schemes. — [GitHub README](https://github.com/google-deepmind/alphatensor)

## 3. Flip graphs and the records over F₂ from 2022 to 2026 (Kauers–Moosbauer, Arai et al., Moosbauer–Poole, Kauers–Wood, Perminov, AlphaEvolve)

### Takeaway
5×5 in characteristic 2 went from 96 (AlphaTensor, October 2022) to 95 (Kauers–Moosbauer, October 2022), then 94 (Arai et al., December 2023 and ISSAC 2024), then 93 (Moosbauer–Poole, February 2025). The 93 was found over F₂ but was lifted, so it holds over every field. 4×4 has stayed at 47 since 2022, and I found no rank-46 scheme in characteristic 2. 6×6 is at 153 over every field (Moosbauer–Poole), with no improvement specific to F₂. In late 2025, Kauers–Wood and Perminov added F₂-only improvements for medium formats, such as ⟨4,5,6;89⟩. AlphaEvolve reported nothing in characteristic 2. Nearly all modern flip-graph searches run over Z₂ and then try to lift.

### Cited Findings
- Kauers–Moosbauer (arXiv 8 October 2022, v3 13 October 2022) gave 5×5 over Z₂ with 95 multiplications, starting from the 96 of Fawzi et al. The same technique, starting from the standard 64-multiplication algorithm, gave a 4×4 rank-47 scheme that is "another non-equivalent solution". Their schemes apply to coefficients "in a ring R of characteristic 2". — [arXiv 2210.04045](https://arxiv.org/abs/2210.04045); [ar5iv](https://ar5iv.labs.arxiv.org/html/2210.04045)
- The flip-graph paper (arXiv 2 December 2022; ISSAC '23, Tromsø, pp. 381–388) reduces "the number of multiplications for the matrix formats (4, 4, 5) and (5, 5, 5), both in characteristic two and for arbitrary ground fields". Its table gives ⟨4,4,5⟩ 60 over Z₂ and 62 over every field, ⟨5,5,5⟩ 95 over Z₂ and 97 over every field, and ⟨4,4,4⟩ 47 over Z₂ and 49 over every field. A rank-97 scheme for 5×5 and some rank-62 schemes for ⟨4,4,5⟩ were lifted from Z₂ to Z. — [arXiv 2212.01175](https://arxiv.org/abs/2212.01175); [ar5iv](https://ar5iv.labs.arxiv.org/html/2212.01175)
- Kauers–Wood add that starting from AlphaTensor's rank-96 scheme "easily reached" rank 95 over Z₂, while starting from the standard algorithm stalled at 97. — [Kauers–Wood HTML](https://arxiv.org/html/2510.19787v1)
- Arai, Ichikawa and Hukushima's "Adaptive Flip Graph Algorithm" reduces ⟨4,5,5⟩ from 76 to 73 and ⟨5,5,5⟩ from 95 to 94, "in characteristic two". In Section 6 they "restricted matrix multiplication schemes to ground fields of characteristic two, K=ℤ2". ⟨4,4,4⟩ stays at 47 and ⟨4,4,5⟩ at 60. The paper says nothing about lifting. The schemes are at https://github.com/Yamato-Arai/adap. — [arXiv 2312.16960 HTML](https://arxiv.org/html/2312.16960v2)
- Moosbauer–Poole (arXiv 6 February 2025) give ⟨5,5,5;93⟩ and ⟨6,6,6;153⟩, valid "over arbitrary ground fields". The previous records they cite are 97 (every field) and 94 (F₂, Arai et al.) for 5×5, and 160 for 6×6. They searched over F₂ with a cyclic C₃ symmetry and lifted with a Hensel procedure that keeps the symmetry. Every candidate reached an integer solution within a few steps. — [arXiv 2502.04514](https://arxiv.org/abs/2502.04514); [HTML](https://arxiv.org/html/2502.04514v1)
- Kauers–Moosbauer (June 2023) star the earlier 6×6 record of 160 as using fractional coefficients, which "apply only under characteristic restrictions". — [ar5iv 2306.00882](https://ar5iv.labs.arxiv.org/html/2306.00882)
- AlphaEvolve's table (arXiv 16 June 2025) lists improvements for ⟨2,4,5⟩ 32, ⟨2,4,7⟩ 45, ⟨2,4,8⟩ 51, ⟨2,5,6⟩ 47, ⟨3,4,6⟩ 54, ⟨3,4,7⟩ 63, ⟨3,4,8⟩ 74, ⟨3,5,6⟩ 68, ⟨3,5,7⟩ 80, ⟨4,4,4⟩ 48, ⟨4,4,5⟩ 61, ⟨4,4,7⟩ 85, ⟨4,4,8⟩ 96 and ⟨4,5,6⟩ 90, and it matches ⟨5,5,5⟩ 93. The table does not name a coefficient field for each row. The paper reports no result in characteristic 2. — [AlphaEvolve HTML](https://arxiv.org/html/2506.13131v1)
- Kauers–Wood (arXiv 22 October 2025) report "improved rank bounds for about thirty matrix formats". "All the results documented in the table were thus first obtained modulo 2." For most formats at least one smallest scheme lifts to Z. For (4,5,6), (3,7,8) and (3,8,8) "the improvement appears to work only over ℤ₂". For (2,5,7), (2,5,8), (3,4,8), (3,5,7), (2,6,8), (2,7,7) and (3,7,7), Hensel lifting gave only rational coefficients, with odd denominators such as Z[1/3] or Z[1/3, 1/5, 1/7]. — [arXiv 2510.19787](https://arxiv.org/abs/2510.19787); [HTML](https://arxiv.org/html/2510.19787v1)
- Kauers–Wood say flip-graph searches "have so far always been performed with ℤ₂ as ground domain", because it is simple to choose what to add and subtract. Their searches over Z₃ and Z₅ matched some known bounds but improved none. — [Kauers–Wood HTML](https://arxiv.org/html/2510.19787v1)
- Perminov (arXiv 2511.20317, v2 29 November 2025) restricts coefficients to {−1, 0, 1} on GPUs. He reports 3 new ternary records (⟨4,5,12;179⟩, ⟨5,6,10;217⟩, ⟨6,7,9;268⟩) and "30 rank improvements over the binary field". His Table 3 (all over Z₂) includes: ⟨3,5,7⟩ 80→79, ⟨4,4,8⟩ 96→94, ⟨4,4,12⟩ 142→141, ⟨4,4,16⟩ 189→188, ⟨4,5,6⟩ 90→89, ⟨4,5,9⟩ 136→133, ⟨4,5,10⟩ 151→146, ⟨4,5,11⟩ 165→162, ⟨4,5,12⟩ 180→177, ⟨5,5,9⟩ 167→166, ⟨5,5,10⟩ 184→183, ⟨5,5,11⟩ 202→200, ⟨5,5,12⟩ 220→217, ⟨5,6,10⟩ 218→217, ⟨5,7,9⟩ 234→229, ⟨6,7,9⟩ 270→268, ⟨7,7,7⟩ 249→248, ⟨7,7,8⟩ 277→275, ⟨7,7,9⟩ 315→313, ⟨7,8,8⟩ 306→302 and ⟨8,8,8⟩ 336→329. It also gives first Z₂ entries equal to the Q rank for formats such as ⟨3,3,7;49⟩ and ⟨3,8,8;145⟩. He calls these "new candidate schemes for future ternary conversion" and reports no lifting results. — [arXiv 2511.20317v2 HTML](https://arxiv.org/html/2511.20317v2)
- Perminov's framework paper (arXiv 2 March 2026) supports Z₂, Z₃ and Z_T = {−1, 0, 1}. It covers 680 schemes from 2×2×2 to 16×16×16, reports 79 rank improvements, and gives ⟨4,4,10;115⟩ with ω ≈ 2.80478. It has no Z₂ rank table. One collaborator's runs "discovered a few schemes in ℤ₂ coefficients, which were subsequently lifted to ℤ_T". — [arXiv 2603.02398](https://arxiv.org/abs/2603.02398); [HTML](https://arxiv.org/html/2603.02398v1)
- Khoruzhii, Gelß and Pokutta (arXiv 13 November 2025) run flip-graph searches over F₂ and F₃ for structured products (triangular, symmetric and skew-symmetric matrices, and products with a transpose) with n from 2 to 5, then lift to Z or Q. Some schemes derived over F₃ need the inverse of 2, so they cannot exist in characteristic 2. — [arXiv 2511.10786](https://arxiv.org/abs/2511.10786)
- A search for a 4×4 scheme with 46 multiplications in characteristic 2 from 2025–2026 found none. The search summary mentions Waksman's 1970 method with 46 multiplications, which is a commutative inner-product method that needs division by 2. It comes from a blog post (secondary source, unverified) and is not a non-commutative bilinear scheme. — [MaplePrimes post](https://mapleprimes.com/posts/230205-About-That-4x4-Matrix-Multiplication-Result)

### Inferences
- Several of Perminov's Z₂ records equal 47·k: ⟨4,4,8;94⟩ = 47·2 and ⟨8,8,8;329⟩ = 47·7. The previous values he compares against, 96 = 48·2 and 336 = 48·7, are products of the characteristic-0 rank-48 scheme. So these entries most likely show that the 47 scheme is available in characteristic 2, not new structure. His ⟨4,4,12;141⟩ = 47·3 and ⟨4,4,16;188⟩ = 47·4 fit the same pattern. Their previous values, 142 and 189, are not multiples of 48.
- For 5×5 and 6×6, the best rank in characteristic 2 now equals the best rank over every field (93 and 153). The F₂-only 94 was overtaken by a scheme found over F₂ and lifted.
- F₂ is now mainly the search domain for records in every characteristic, because its arithmetic is AND and XOR. Results that stay F₂-only are the ones where Hensel lifting fails.

### Gaps
- The exact Kauers–Wood ranks are not confirmed, because their HTML table is garbled. See also the (3,8,8) conflict in section 1.
- I found no F₂ result below 47 for 4×4, below 93 for 5×5, or below 153 for 6×6 up to 16 December 2026. A short search cannot rule out an obscure preprint.
- The ring of Perminov's ⟨4,4,10;115⟩ is not confirmed.
- Arai et al. did not report lifting. Moosbauer–Poole cite [2] among the papers with schemes that "can provably not be lifted" but do not say which of its schemes.

## 4. 3×3 over F₂: Laderman, the schemes found by SAT, and the lower bounds

### Takeaway
Laderman's 1976 rank-23 scheme has integer coefficients and holds over F₂. SAT methods over Z₂ found more than 13,000 rank-23 schemes that are mutually inequivalent (Heule–Kauers–Seidl 2019). Almost all of them lift to Z. Courtois–Bard–Hulme (2011) had found a SAT scheme that is not equivalent to Laderman's. Until 2026 the lower bound over F₂ was Bläser's 19, which holds over every field. In 2026 the F₂ bound rose to 20 (Wang, March), 21 (Wang, September), 22 (Rudich–Rousseau, 1 October) and 23 (Tomar, 8 October). So the rank over F₂ is exactly 23, and Laderman's count is optimal over F₂ and among algorithms with integer coefficients. (Another researcher covers Tomar's paper in depth.)

### Cited Findings
- Heule, Kauers and Seidl, "Local Search for Fast Matrix Multiplication" (arXiv 27 March 2019, v2 19 August 2019): "For solving the Brent equations with a SAT solver, we use ℤ2 as coefficient domain, so that multiplication translates into 'and' and addition translates into 'xor'." They generated "more than 13,000 mutually inequivalent new matrix multiplication schemes" for 3×3 with 23 multiplications and lifted them from Z₂ to Z with Gröbner bases. Finding a 22-multiplication scheme is their open "Challenge 4". — [arXiv 1903.11391](https://arxiv.org/abs/1903.11391); [ar5iv](https://ar5iv.labs.arxiv.org/html/1903.11391)
- Heule, Kauers and Seidl, "New ways to multiply 3×3-matrices" (arXiv 24 May 2019): the abstract gives "more than 13 000 new and mutually inequivalent schemes" and a solution set of dimension at least 17. They isolated about 13,000 classes from roughly 270,000 SAT solutions. The appendix tables "include the few schemes that could not be lifted to ℤ". For one such scheme, any scheme over Z that reduces to it "must have at least one coefficient with absolute value ≥2". The paper concludes "it remains open whether a scheme with 22 multiplications exists". — [arXiv 1905.10192](https://arxiv.org/abs/1905.10192); [ar5iv](https://ar5iv.labs.arxiv.org/html/1905.10192)
- A search-result summary of the journal version (J. Symbolic Comput. 104 (2021) 899–916, NSF-hosted copy) gives "more than 17,000" inequivalent schemes and families with up to 17 free parameters. I did not fetch that version (it is a PDF), so the 17,000 figure is unverified. — search listing: [NSF PAR](https://par.nsf.gov/servlets/purl/10302523)
- Courtois, Bard and Hulme (arXiv 14 August 2011, v3 19 August 2011) recast the Brent equations as SAT, used "some 500 SAT solvers", and present a new 23-multiplication solution that they claim "is NOT an equivalent variant of the Laderman's original solution". The abstract page does not name the coefficient ring. — [arXiv 1108.2830](https://arxiv.org/abs/1108.2830)
- Chengu Wang (arXiv 7 March 2026, v11 29 August 2026) gives an automated framework with verifiable certificates. It proves that 3×3 over F₂ needs at least 20 multiplications, "raising the bound of 19 that had stood since Bläser (2003)". — [arXiv 2603.07280](https://arxiv.org/abs/2603.07280)
- Chengu Wang (arXiv 6 September 2026) proves 3×3 over F₂ needs at least 21, "improving the previous lower bound of 20". The method uses subspace capacities and a profile enumeration that is reduced by symmetry. — [arXiv 2609.06725](https://arxiv.org/abs/2609.06725)
- Rudich and Rousseau (arXiv 1 October 2026) prove at least 22 over F₂ and carry it over to algorithms with integer constants. They give exact values for 359 of Wang's 496 subproblems, and the proof is formalized in Lean. They also cite a 21 over F₂ by "Yang et al." and a conditional 21 by Tahir that has not been peer reviewed. I did not find those two papers. — [arXiv 2610.01639](https://arxiv.org/abs/2610.01639); [HTML](https://arxiv.org/html/2610.01639v1)
- Tomar (arXiv 8 October 2026, v3 19 October 2026): "The rank of 3x3 matrix multiplication over F2 is 23". Laderman's algorithm "uses the fewest multiplications among all bilinear algorithms over F2 and among all bilinear algorithms with integer coefficients". The certificates are checked in Lean 4. — [arXiv 2610.11823](https://arxiv.org/abs/2610.11823)

### Inferences
- log₃ 22 ≈ 2.81359 is greater than log₂ 7 ≈ 2.80735. So even a 3×3 scheme of rank 22 would not have beaten Strassen's exponent. Only rank 21 or less would have done so (log₃ 21 ≈ 2.77124), and rank 21 would also have beaten the 4×4 rank-47 scheme. Rudich–Rousseau make the point about 22 against Strassen in their abstract.
- The F₂ result does not cover schemes that need 1/2 or other even denominators, or complex coefficients. For those, the published lower bound I found is still Bläser's 19.

### Gaps
- The total number of inequivalent rank-23 schemes over F₂ is not known from these sources. The 13,000 (or 17,000) figure is a count of the schemes found, not of all schemes.
- The 2021 journal metadata (volume 104, pages 899–916) and the SAT 2019 venue come from search listings. dblp blocked automated access, so they are unverified.

## 5. 2×2 over F₂: is 7 optimal, and how many rank-7 schemes exist?

### Takeaway
Seven is optimal over F₂. Hopcroft–Kerr (1971) proved ⟨2,2,n⟩ ≥ ⌈7n/2⌉ over F₂, which gives 7 for n = 2. Winograd (1971) proved 7 over Q. Bläser–Christandl–Zuiddam (2017) showed that the support rank is 7 over every field, which also implies rank at least 7 over F₂. De Groote's theorem says rank-7 decompositions are unique up to symmetry ("sandwiching"). I found no published count of the rank-7 decompositions over F₂.

### Cited Findings
- Wang (2026) attributes to Hopcroft and Kerr (1971) the F₂ bounds ⟨2,2,n⟩ ≥ ⌈7n/2⌉ and ⟨2,3,3⟩ ≥ 15. He lists Winograd (1971, over Q) and Hopcroft–Kerr against the ⟨2,2,2⟩ row, and his framework reproduces ⟨2,2,2⟩ ≥ 7 over F₂. — [Wang HTML v1](https://arxiv.org/html/2603.07280v1)
- Bläser, Christandl and Zuiddam (arXiv 26 May 2017) give "two proofs that the support rank is seven over any field". One proof uses "a result of De Groote saying that the decomposition of this tensor is unique up to sandwiching". Their result on border support rank is stated over ℂ only. — [arXiv 1705.09652](https://arxiv.org/abs/1705.09652)
- Chiantini, Ikenmeyer, Landsberg and Ottaviani (arXiv 25 October 2016) give a geometric proof of Burichenko's theorem on the symmetry group of Strassen's algorithm. The abstract names no field and gives no count over a finite field. — [arXiv 1610.08364](https://arxiv.org/abs/1610.08364)
- Ikenmeyer and Moosbauer (arXiv 7 March 2025) give "a short proof" that the rank is at most 7, using an order-6 group action and orbit flip graphs. It has no count over F₂. — [arXiv 2503.05467](https://arxiv.org/abs/2503.05467)
- Strassen's scheme has coefficients 0 and ±1, so it holds over every ring, F₂ included. Arai et al. list ⟨2,2,2⟩ = 7 (Strassen 1969) in their characteristic-2 table. — [Arai et al. HTML](https://arxiv.org/html/2312.16960v2)

### Inferences
- If de Groote's uniqueness holds over F₂ (I did not confirm this for F₂), the rank-7 decompositions over F₂ form one orbit. Their number is then |G| / |Stab|, where G is the symmetry group of ⟨2,2,2⟩ over F₂ and Stab is the stabilizer of Strassen's decomposition. GL₂(F₂) has order 6 and the scalars are trivial, so the order of G is at most 6³ × 6 = 1296, counting the cyclic and transpose symmetries. I did not verify the stabilizer over F₂, so I give no count. A direct enumeration with the project's own tools would settle it.

### Gaps
- I found no published number of rank-7 schemes for 2×2 over F₂. I also found no explicit published statement that de Groote's theorem holds over F₂.
- I could not open Hopcroft–Kerr's 1971 paper (SIAM page returned 403), so I could not check whether its 2×2 bound over F₂ assumes non-commutativity.

## 6. How do F₂ results relate to integer-coefficient and characteristic-0 results?

### Takeaway
Reading a scheme with integer coefficients modulo 2 gives a scheme over F₂ with no more multiplications. The same holds for rational coefficients with odd denominators. So the rank over F₂ is at most the rank over Z, and every lower bound over F₂ is also a lower bound for integer-coefficient schemes. The converse fails. The F₂ upper bounds 47 (4×4), 96, 95 and 94 (5×5), 60 (⟨4,4,5⟩), 73 (⟨4,5,5⟩) and Kauers–Wood's three formats have no known lift. Schemes that need 1/2 have no image in characteristic 2 at all. Examples are Smirnov's ⟨3,3,6;40⟩ and the 4×4 rank-48 schemes. Hopcroft–Kerr (1971), Rudich–Rousseau (2026) and Tomar (2026) explicitly state that lower bounds carry over from F₂ to the integers.

### Cited Findings
- Rudich–Rousseau: "By Hopcroft and Kerr, a lower bound over 𝔽2 also holds for algorithms with integer constants that work on blocks." "An algorithm with integer constants, read modulo 2, is an algorithm over 𝔽2 with no more multiplications." "Lower bounds over 𝔽2 transfer to the integers, but upper bound over 𝔽2 do not." — [Rudich–Rousseau HTML](https://arxiv.org/html/2610.01639v1)
- Rudich–Rousseau's abstract says their bound "rules out" a 3×3 algorithm with integer constants that beats Strassen. Their program model allows only integer scaling, which limits the result to algorithms with integer constants. — [arXiv 2610.01639](https://arxiv.org/abs/2610.01639); [HTML](https://arxiv.org/html/2610.01639v1)
- Tomar: Laderman's algorithm is optimal "among all bilinear algorithms over F2 and among all bilinear algorithms with integer coefficients". — [arXiv 2610.11823](https://arxiv.org/abs/2610.11823)
- AlphaTensor Methods: integer-valued decompositions "lead to decompositions in arbitrary rings". This is the direction from upper bounds over Z to every ring. — [Nature](https://www.nature.com/articles/s41586-022-05172-4)
- Kauers–Moosbauer (June 2023): Smirnov's ⟨3,3,6⟩ rank-40 scheme "has coefficients in ℤ[1/2], so it is not valid for ground fields of characteristic two". Their own ⟨3,3,6;42⟩ has integer coefficients. — [ar5iv 2306.00882](https://ar5iv.labs.arxiv.org/html/2306.00882)
- Kauers–Wood: fractions with even denominators have no homomorphic image in Z₂, so a search mod 2 cannot find such schemes. — [Kauers–Wood HTML](https://arxiv.org/html/2510.19787v1)
- Kauers–Moosbauer: the 47 and 96 schemes of Fawzi et al. "can be shown not to be the homomorphic image of a scheme for K=ℚ". — [ar5iv 2212.01175](https://ar5iv.labs.arxiv.org/html/2212.01175)
- Moosbauer–Poole: the symmetry "helps lift solutions from F₂ to Z". Their 93 and 153 were found over F₂ and lifted. — [arXiv 2502.04514](https://arxiv.org/abs/2502.04514)

### Inferences
- This gives three tiers of coefficient rings, by what reduces to characteristic 2:
  1. Z, and Q with odd denominators (for example Z[1/3]): the scheme reduces to F₂.
  2. Q with even denominators (Z[1/2]), and ℂ: the scheme does not exist in characteristic 2.
  3. F₂ only: the scheme does not lift.
  The 3×3 lower bound of 23 binds tier 1 but not tier 2. The 4×4 upper bound of 47 lives only in tier 3.
- Kauers–Wood's rational-only lifts (Z[1/3], Z[1/5] and others) have odd denominators, so they are valid in characteristic 2. They were found mod 2 in the first place.

### Gaps
- I found no paper that proves an F₂ lower bound for 4×4 or 5×5 and draws integer consequences. Only the 3×3 chain of 2026 does this.

## 7. Which exact small-format scheme valid in characteristic 2 gives the best exponent, as of December 2026?

### Takeaway
In characteristic 2 the best exponent from an exact small-format scheme is log₄ 47 ≈ 2.77729 (AlphaTensor 2022, and Kauers–Moosbauer's 4×4 rank-47 schemes). Smirnov's ⟨3,3,6;40⟩ gives a better exponent, 3·ln 40/ln 54 ≈ 2.77430, but its coefficients are in Z[1/2], so it is not valid in characteristic 2. The best known ⟨3,3,6⟩ with integer coefficients has rank 42 (≈ 2.81099), and searches over Z₂ stall at 42. So the best small-format exponent in characteristic 2 (2.77729) is slightly worse than the best in characteristic 0 (2.77430).

### Cited Findings
- 47 for 4×4 is valid over Z₂. AlphaTensor states O(N^2.778) for its recursive use in Z₂. — [Nature](https://www.nature.com/articles/s41586-022-05172-4)
- Smirnov 2013 (Comput. Math. Math. Phys. 53, 1781–1795, DOI 10.1134/S0965542513120129) gave ⟨3,3,6;40⟩. The Lille catalogue lists its complexity exponent as 2.774299980 but does not state the coefficient ring. — [fmm catalogue](https://fmm.univ-lille.fr/); [3x3x6 page](https://fmm.univ-lille.fr/3x3x6.html)
- Smirnov's ⟨3,3,6;40⟩ "has coefficients in ℤ[1/2], so it is not valid for ground fields of characteristic two". Kauers–Moosbauer's integer ⟨3,3,6;42⟩ comes with the remark "We do not know whether our bound 42 is best-possible among all schemes that apply to arbitrary characteristic." — [ar5iv 2306.00882](https://ar5iv.labs.arxiv.org/html/2306.00882)
- Perminov (March 2026) lists ⟨3,3,6;40⟩ over Q with ω ≈ 2.77430 as the best exponent among the schemes he lists. Searches in Z_T, Z₂ and Z₃ "consistently stall at rank 42", and rank-40 schemes with ternary or integer coefficients "remain elusive". — [Perminov 2026 HTML](https://arxiv.org/html/2603.02398v1)
- The 4×4 rank-48 schemes need 1/2 (AlphaEvolve's needs Z[1/2, i]; Dumas et al. "removed i but not 1/2"), so they do not exist in characteristic 2. Their exponent, log₄ 48 ≈ 2.79248, is worse than 47's in any case. — [Kauers–Wood HTML](https://arxiv.org/html/2510.19787v1); [AlphaEvolve HTML](https://arxiv.org/html/2506.13131v1)

### Inferences
- These are the best ω values I computed for exact schemes valid in characteristic 2, using the ranks in the sources above:
  - ⟨4,4,4;47⟩: 2.77729
  - ⟨8,8,8;329⟩ (= 47·7, Perminov, Z₂): 2.78731
  - ⟨4,5,5;73⟩ (Arai, characteristic 2): 2.79498
  - ⟨4,4,5;60⟩ (Z₂): 2.80305
  - ⟨4,4,10;115⟩ (ring unconfirmed): 2.80479
  - ⟨2,2,2;7⟩: 2.80735
  - ⟨6,6,6;153⟩ (every field): 2.80754
  - ⟨4,4,8;94⟩ (Z₂): 2.80911
  - ⟨3,3,6;42⟩ (integer): 2.81099
  - ⟨5,5,5;93⟩ (every field): 2.81626
- A ⟨3,3,6⟩ scheme of rank 40 over F₂ would tie Smirnov's exponent and beat 47's. Rank 41 would give 2.79288 and would not beat 47. No such F₂ scheme is known.
- A 3×3 scheme of rank 21 would have given 2.77124 and beaten 47. The 2026 result that the F₂ rank is 23 rules this out in characteristic 2.

### Gaps
- I compared only small formats from the sources above. Older large-format exact constructions, such as Pan's trilinear aggregation from the 1970s and 1980s, give exponents near 2.77–2.78. I did not check their coefficient rings or whether they hold in characteristic 2, so they are not in this comparison (unverified).
- The asymptotic bounds on ω from the laser method (about 2.37) do not come from exact small schemes. They are out of scope for this note.
