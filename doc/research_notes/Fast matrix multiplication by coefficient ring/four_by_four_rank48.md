# 4×4 matrix multiplication with 48 multiplications in characteristic 0 (2025–2026): chronology, coefficient rings, exponents

Scope: rank-48 schemes for the 4×4 product ⟨4,4,4⟩ (AlphaEvolve's complex scheme, Kaporin's earlier complex scheme, the Dumas–Pernet–Sedoglavic rational scheme and its 2026 variants), the question of an integer scheme, and later 4×4 results up to 16 December 2026. Notation: ⟨n,m,p:r⟩ is an exact bilinear scheme (tensor decomposition) with r multiplications for an n×m by m×p product. Recursion gives ω ≤ 3·ln r / ln(nmp); for ⟨4,4,4:r⟩ this is log₄ r. Exponent values without a cited source are my own computations with that formula (log₄49 = log₂7 ≈ 2.8074, log₄48 ≈ 2.7925, log₄47 ≈ 2.7773). Abbreviations: DPS = Dumas, Pernet, Sedoglavic; MSY = Moran, Schwartz, Yuan; SLP = straight-line program; γ = growth factor of an error bound.

## 1. Chronology of the 4×4 schemes and the state of the bounds by coefficient ring (December 2026)

### Takeaway
Kaporin (2024) reported a complex ⟨4,4,4:48⟩ that he found numerically. AlphaEvolve (white paper 14 May 2025, arXiv 16 June 2025) published an exact complex ⟨4,4,4:48⟩ with integer or half-integer complex entries. On 16 June 2025, the day the AlphaEvolve paper reached arXiv, DPS posted a version of that scheme moved by an isotropy to rational coefficients with denominators 2, 4 and 8. They built it from the May white paper, and it works over every ring in which 2 is invertible. Work in 2026 did three things: it made the scheme more accurate (error-bound exponent ≈ 2.335), cut its additive cost (204 operations, leading constant 7+3/8), and proved that AlphaEvolve's orbit contains no integer scheme. In December 2026 the 4×4 bounds by ring are 49 over every ring (no integer 48 is known), 48 where 2 is a unit (so in all fields of characteristic 0), 47 in characteristic 2 only, and nothing below 48 in characteristic 0.

### Cited Findings

#### Chronology

| When | Who | Result | Ring of validity; coefficients | Exact? | Exponent | What it added | Sources |
|---|---|---|---|---|---|---|---|
| 1969 | V. Strassen | ⟨2,2,2:7⟩ applied twice gives ⟨4,4,4:49⟩ | The AlphaEvolve paper says it works over any field. | exact | log₂7 ≈ 2.8074 | baseline | [AlphaEvolve §3.1](https://arxiv.org/html/2506.13131); [DPS abstract](https://arxiv.org/abs/2506.13242) |
| 2022 (Nature 610(7930):47–53) | A. Fawzi et al. (AlphaTensor, DeepMind) | ⟨4,4,4:47⟩ | field with two elements, i.e. characteristic 2 only | exact | log₄47 ≈ 2.7773 | first 4×4 below 49, characteristic 2 only | [AlphaEvolve §3.1](https://arxiv.org/html/2506.13131); [DPS abstract](https://arxiv.org/abs/2506.13242); DOI as cited there: [10.1038/s41586-022-05172-4](https://doi.org/10.1038/s41586-022-05172-4) (not opened) |
| 2024 (Comput. Math. Math. Phys. 64(9):1881–1891) | I. E. Kaporin | ⟨4,4,4:48⟩ over ℂ, found by solving reparametrized Brent equations numerically with a derivative-free nonlinear least-squares solver | ℂ. MSY (2026) show that it has no real equivalent under De Groote actions. | not confirmed | ≈ 2.7925 | first announcement of a complex 48 | [DPS v1 footnote](https://arxiv.org/html/2506.13242v1); [DPS v7, ref. 14](https://arxiv.org/html/2506.13242); [MSY abstract](https://arxiv.org/abs/2602.13171); abstract seen only as a search excerpt of an aggregator ([Bohrium](https://www.bohrium.com/paper-details/finding-complex-valued-solutions-of-brent-equations-using-nonlinear-least-squares/1073911074010431512-1297)); DOI [10.1134/S0965542524701021](https://doi.org/10.1134/S0965542524701021) (publisher page redirected to a login) |
| 14 May 2025 (blog and white paper); arXiv 2506.13131 v1, 16 Jun 2025 | A. Novikov, N. Vũ, …, P. Kohli, M. Balog (Google DeepMind, 18 authors) | exact ⟨4,4,4:48⟩ with complex coefficients; 13 other rank improvements | entries are integers or half-integers, complex for ⟨4,4,4⟩; MSY call the ring ℚ[i] | exact | ≈ 2.7925 | first exact, published, recursive complex 48 | [blog](https://deepmind.google/discover/blog/alphaevolve-a-gemini-powered-coding-agent-for-designing-advanced-algorithms/); [arXiv abs](https://arxiv.org/abs/2506.13131); [HTML Table 3 caption](https://arxiv.org/html/2506.13131); [MSY](https://arxiv.org/html/2602.13171) |
| 16 Jun 2025 (v1) to 27 Jul 2026 (v7) | J.-G. Dumas, C. Pernet, A. Sedoglavic, arXiv 2506.13242 | rational ⟨4,4,4:48⟩ in the isotropy orbit of AlphaEvolve's scheme; later versions add a rational ⟨3,4,7:63⟩ | denominators 2, 4, 8 (MSY's table: ℤ[1/8]). v1 says the result holds over any ring containing an inverse of 2; the current abstract says every ring except those of characteristic 2. | exact | ≈ 2.7925 | removes the complex numbers; SLP of 353 operations (v1), then 315 (v7) | [abs](https://arxiv.org/abs/2506.13242); [v1 HTML](https://arxiv.org/html/2506.13242v1); [v7 HTML](https://arxiv.org/html/2506.13242) |
| 13 Feb 2026 | Y. Moran, O. Schwartz, S. Yuan, arXiv 2602.13171 | a method that turns a complex scheme into equivalent rational ones, or proves that none exist | — | — | — | recovers DPS; AlphaEvolve's 48 has no ℤ form; Kaporin's 48 has no ℝ form | [abs](https://arxiv.org/abs/2602.13171); [HTML](https://arxiv.org/html/2602.13171) |
| 19 Mar 2026 (v1); v3 29 Jul 2026 | DPS, arXiv 2603.18699 | a more accurate rational ⟨4,4,4:48⟩ | any ring containing an inverse of 2; Table 1 has denominators 2 and 4 | exact | ≈ 2.7925 | error-bound exponent ≈ 2.335; SLP of 284 operations, leading constant 316/32 | [abs](https://arxiv.org/abs/2603.18699); [HTML](https://arxiv.org/html/2603.18699) |
| 10 Sep 2026 (v1); v2 2 Oct 2026 | Dumas, Pernet, Sedoglavic, J. Stapleton, P. Tichavský, arXiv 2609.12027 | ⟨4,4,4:48⟩ with 204 other operations | any ring containing an inverse of 2 (the SLP uses halvings) | exact | ≈ 2.7925 | leading constant 7+3/8; 6+13/32 with an alternative basis; 5+2/3 with rectangular encodings | [abs](https://arxiv.org/abs/2609.12027); [HTML](https://arxiv.org/html/2609.12027) |

#### State of the ⟨4,4,4⟩ bounds by ring, December 2026

| Where the scheme must work | Best known rank | Scheme | Exponent | Sources |
|---|---|---|---|---|
| every ring (coefficients in ℤ or in {−1, 0, 1}) | 49 | Strassen applied twice | 2.8074 | Perminov's rank table lists 49 for ternary and 49 for integer coefficients and 48 for rational ones ([ranks.md](https://github.com/dronperminov/FastMatrixMultiplication/blob/master/docs/ranks.md)) |
| rings in which 2 is invertible (all fields of characteristic ≠ 2) | 48 | DPS rational scheme and its 2026 variants | 2.7925 | [DPS](https://arxiv.org/abs/2506.13242); [2603.18699](https://arxiv.org/abs/2603.18699); [2609.12027](https://arxiv.org/abs/2609.12027); [fmm 4x4x4 page](https://fmm.univ-lille.fr/4x4x4.html) |
| complex coefficients | 48 | AlphaEvolve; Kaporin | 2.7925 | [AlphaEvolve](https://arxiv.org/abs/2506.13131); [MSY](https://arxiv.org/abs/2602.13171) |
| characteristic 2 | 47 | AlphaTensor | 2.7773 | In October 2026 the 2609.12027 paper still describes the 47-product algorithm as working in characteristic 2 only ([HTML](https://arxiv.org/html/2609.12027)); [AlphaEvolve §3.1](https://arxiv.org/html/2506.13131) |
| characteristic 0, below 48 | none found | — | — | The main table of the [fmm catalogue](https://fmm.univ-lille.fr/) lists ⟨4×4×4:48⟩ (Novikov et al., AlphaEvolve 2025; naive rank 64, ratio .75, complexity 2.792481250, stabilizer (C2×C4)⋊D4). Perminov lists rational rank 48 ([ranks.md](https://github.com/dronperminov/FastMatrixMultiplication/blob/master/docs/ranks.md)). |

### Inferences
- ℤ[1/8] = ℤ[1/2] as rings. So the DPS scheme works in every ring in which 2 is a unit. This condition is narrower than the wording of the current abstract, which excludes only rings of characteristic 2: ℤ/4ℤ has characteristic 4, but 2 is not a unit there. For integer matrices, an implementation can compute in ℤ[1/2], or scale by powers of 2 and divide exactly at the end. A secondary review says the same: it applies over the integers with divisions by powers of 2 ([themoonlight.io review](https://www.themoonlight.io/en/review/a-non-commutative-algorithm-for-multiplying-4x4-matrices-using-48-non-complex-multiplications), seen as a search excerpt only).
- If all of AlphaEvolve's entries have integer or half-integer real and imaginary parts, the scheme lies over ℤ[i, 1/2]. It then works over any ring that contains central elements i (with i² = −1) and 1/2, for example ℂ, ℚ(i), or F_p with p ≡ 1 (mod 4). This is my inference; I did not check the coefficients themselves.
- Kaporin's 48 and AlphaEvolve's 48 are not De Groote-equivalent. AlphaEvolve's orbit contains DPS's rational, and so real, scheme, while MSY show that Kaporin's orbit contains no real scheme.
- The step from 49 to 48 lowers the 4×4 recursive exponent from 2.8074 to 2.7925, over ℂ (AlphaEvolve) and over any ring with 1/2 (DPS). Over rings in which 2 is not a unit (ℤ, ℤ/2^kℤ), the 4×4 exponent is still log₂7.

### Gaps
- I could not verify the exact coefficient list of AlphaEvolve's 4×4 decomposition. GitHub does not render the Colab notebook (1.25 MB), and my rules did not allow fetching the raw file.
- Kaporin's paper: I could not open the publisher page (login redirect), and the aggregator page returned a bot check. I saw his abstract only in search excerpts. I could not confirm whether his scheme is exact or which number field its coefficients lie in. One search summary gives the Russian original as Zh. Vychisl. Mat. Mat. Fiz. 64(9):1578–1588 (2024); that is unverified.
- I did not find which DPS versions (v2 to v6) introduced the 315-operation SLP and the rational ⟨3,4,7:63⟩.

## 2. AlphaEvolve (Google DeepMind, May 2025; arXiv 2506.13131): the claim, coefficient ring, recursion, scope, other results

### Takeaway
AlphaEvolve gives an exact rank-48 decomposition of the ⟨4,4,4⟩ tensor with complex coefficients whose entries are integers or half-integers. Because it is a tensor decomposition, it is non-commutative and recurses, which gives log₄48 ≈ 2.7925 over ℂ. The paper limits its claim of a first improvement in 56 years to 4×4 complex-valued matrices (characteristic 0), cites AlphaTensor's 47 as valid over F₂ only, and does not cite Kaporin (2024). The same paper reports 14 rank improvements among 54 formats; 3 of them use complex coefficients.

### Cited Findings
- **Dates and authors.** The blog post and white-paper PDF appeared on 14 May 2025, with 18 named contributors: [blog](https://deepmind.google/discover/blog/alphaevolve-a-gemini-powered-coding-agent-for-designing-advanced-algorithms/), [white paper PDF link](https://storage.googleapis.com/deepmind-media/DeepMind.com/Blog/alphaevolve-a-gemini-powered-coding-agent-for-designing-advanced-algorithms/AlphaEvolve.pdf) (not opened, since it is a PDF). The arXiv paper 2506.13131 v1 is dated 16 Jun 2025 06:37 UTC and was submitted by Matej Balog; it was the only version at my fetch. Its 18 authors run from A. Novikov to M. Balog. Title: "AlphaEvolve: A coding agent for scientific and algorithmic discovery". — [arXiv abs](https://arxiv.org/abs/2506.13131)
- **The claim.** The abstract reports a procedure that multiplies two 4×4 complex-valued matrices with 48 scalar multiplications and calls it "the first improvement, after 56 years, over Strassen's algorithm in this setting" — [arXiv abs](https://arxiv.org/abs/2506.13131)
- **Scope in the body.** Section 3.1 says the following. AlphaEvolve is the first method to find a rank-48 algorithm for two 4×4 complex-valued matrices. Strassen's rank-49 algorithm works over any field. For 56 years, nobody knew a rank below 49 over any field of characteristic 0. Fawzi et al. (AlphaTensor) found rank 47 only for the field with two elements. — [arXiv HTML](https://arxiv.org/html/2506.13131)
- **Recursion.** A footnote says that some algorithms with fewer than 49 multiplications are not decompositions of the matrix multiplication tensor, so they cannot be applied recursively — [arXiv HTML](https://arxiv.org/html/2506.13131). On Hacker News, a commenter who said he was one of the authors (user alexnovikov) explained the difference from Winograd's commutative 48. Winograd's algorithm works only over commutative rings, so it does not give a rank-48 factorization of the ⟨4,4,4⟩ tensor and does not recurse. — [HN thread](https://news.ycombinator.com/item?id=43988380)
- **Coefficients.** The Table 3 caption says that all of AlphaEvolve's algorithms are exact and use integer or half-integer entries. The ⟨3,4,7⟩, ⟨4,4,4⟩ and ⟨4,4,8⟩ algorithms use complex-valued multiplications, which give exact products of complex or real matrices. The optimization code (Figure 9) has a soft discretization loss that pushes entries towards integers or multiples of 1/2. — [arXiv HTML](https://arxiv.org/html/2506.13131)
- MSY describe AlphaEvolve's ⟨4,4,4,48⟩ and ⟨3,4,7,63⟩ as algorithms over ℚ[i] — [MSY HTML](https://arxiv.org/html/2602.13171)
- **Method.** AlphaEvolve designed parts of a gradient-based optimization procedure, which found the decompositions — [blog](https://deepmind.google/discover/blog/alphaevolve-a-gemini-powered-coding-agent-for-designing-advanced-algorithms/). The decompositions are published in a [Colab notebook](https://colab.research.google.com/github/google-deepmind/alphaevolve_results/blob/master/mathematical_results.ipynb), which the paper and the blog both link — [arXiv HTML](https://arxiv.org/html/2506.13131)
- **Other matrix-multiplication ranks in the paper (Table 2; previous best → AlphaEvolve; exponent of the new rank computed by me).** The paper cites Moosbauer and Poole for the previous 93 of ⟨5,5,5⟩ and Laderman for the 23 of ⟨3,3,3⟩. — [arXiv HTML](https://arxiv.org/html/2506.13131)
  - ⟨2,4,5⟩: 33 → 32 (2.8185)
  - ⟨2,4,7⟩: 46 → 45 (2.8370)
  - ⟨2,4,8⟩: 52 → 51 (2.8362)
  - ⟨2,5,6⟩: 48 → 47 (2.8211)
  - ⟨3,4,6⟩: 56 → 54 (2.7982)
  - ⟨3,4,7⟩: 66 → 63, complex (2.8052)
  - ⟨3,4,8⟩: 75 → 74 (2.8289)
  - ⟨3,5,6⟩: 70 → 68 (2.8131)
  - ⟨3,5,7⟩: 82 → 80 (2.8247)
  - ⟨4,4,4⟩: 49 → 48, complex (2.7925)
  - ⟨4,4,5⟩: 62 → 61 (2.8144)
  - ⟨4,4,7⟩: 87 → 85 (2.8246)
  - ⟨4,4,8⟩: 98 → 96, complex (2.8221)
  - ⟨4,5,6⟩: 93 → 90 (2.8197)
  - matched: ⟨3,3,3⟩ at 23 and ⟨5,5,5⟩ at 93
- Over all 54 sizes in Table 3, AlphaEvolve matches the best known rank 38 times, beats it 14 times and falls behind twice. A note says that concurrent work (reference [49]) also found rank 90 for ⟨4,5,6⟩. — [arXiv HTML](https://arxiv.org/html/2506.13131)
- **Practical matrix-multiplication results in the same blog post.** A better tiling heuristic sped up a Gemini matrix-multiplication kernel by 23%, which cut Gemini's training time by 1%. AlphaEvolve also proposed a Verilog rewrite of an arithmetic circuit for matrix multiplication; after verification it was integrated into an upcoming TPU. — [blog](https://deepmind.google/discover/blog/alphaevolve-a-gemini-powered-coding-agent-for-designing-advanced-algorithms/)
- **Comparison with AlphaTensor.** The blog says that AlphaTensor, for 4×4 matrices, had found improvements only for binary arithmetic — [blog](https://deepmind.google/discover/blog/alphaevolve-a-gemini-powered-coding-agent-for-designing-advanced-algorithms/)
- **Negative finding.** In both halves of the arXiv HTML that I read, I found no mention of Kaporin, of Winograd or of commutative algorithms by name. The generic footnote above is the only related text. — [arXiv HTML](https://arxiv.org/html/2506.13131)

### Inferences
- The coefficient ring is probably ℤ[i, 1/2]: entries (a + b·i)/2 with integers a and b. MSY's broader ℚ[i] is consistent with this. The Table 3 caption supports the half-integer reading, but I did not check the decomposition itself.
- The claim to be first is contested. Kaporin (2024) had announced a complex 4×4 scheme with 48 multiplications, and DPS note this in a footnote (see §3). AlphaEvolve's scheme is still the first exact complex 48 that was published with its coefficients and verified, as far as these sources show.
- Since it is a tensor decomposition, the scheme recurses on blocks over any (non-commutative) ring that contains i and 1/2 centrally, which gives O(n^2.7925) arithmetic operations over ℂ.

### Gaps
- I could not check the wording of the May 2025 white paper (PDF). I cannot say whether the claim's wording changed between the white paper and arXiv v1.
- I did not identify which paper reference [49] (concurrent work on ⟨4,5,6⟩:90) points to.

## 3. Dumas–Pernet–Sedoglavic (arXiv 2506.13242, June 2025 to July 2026) and its 2026 follow-ups: ring, versions, venue, additions, accuracy, code

### Takeaway
DPS used an isotropy (De Groote action) to turn AlphaEvolve's scheme into an exact rational ⟨4,4,4:48⟩ with denominators 2, 4 and 8, valid where 2 is invertible. The paper has 7 arXiv versions (16 June 2025 to 27 July 2026), and I found no journal or conference venue. Total operations fell from 353 (v1) to 315 (v7), then to 284 for the more accurate variant (March 2026) and to 204 (September 2026). For the error bounds in the (∞,2) norm pair, the exponent is ≈ 2.628 for the 2025 rational scheme and ≈ 2.335 for the 2026 variant, against 2.772 for Strassen's algorithm. None of these papers reports a timing. The code is in the PLinOpt library.

### Cited Findings
- **Bibliography.** Title: "A non-commutative algorithm for multiplying 4x4 matrices using 48 non-complex multiplications". Authors: Jean-Guillaume Dumas (CASC), Clément Pernet (CASC), Alexandre Sedoglavic (CRIStAL); category cs.SC. Versions: v1 16 Jun 2025 08:42 UTC (16 KB); v2 17 Jun 2025; v3 24 Jun 2025; v4 26 Jun 2025; v5 21 Jul 2025; v6 26 Nov 2025; v7 27 Jul 2026 (58 KB). The abs page shows no comments field, journal reference or venue. DOI 10.48550/arXiv.2506.13242. — [arXiv abs](https://arxiv.org/abs/2506.13242)
- **v1 (16 Jun 2025).** — [v1 HTML](https://arxiv.org/html/2506.13242v1)
  - It gives a 48-multiplication algorithm with only rational coefficients, which removes the need for complex numbers. The complexity result holds over any ring containing an inverse of 2.
  - The authors built it from the stabilizer of AlphaEvolve's algorithm plus educated guesses. They cite the AlphaEvolve technical report (May 2025).
  - The equations and the P matrix of the SLP contain 1/2, 1/4 and 1/8.
  - SLP: L has 104 additions; R has 76 additions and 14 shifts; P has 124 additions and 35 shifts. That is 353 operations, with bound (385/32)·n^(log₄48) − (353/32)·n² ≈ 12.03·n^2.79.
  - v1 also claimed leading coefficient 19/16 for an alternative-basis variant (sparse bilinear part of 1, 2 and 3 additions; change-of-basis programs of 103, 74 + 15 shifts, and 128 + 38 shifts).
  - Footnote: a similar result had been announced earlier in Kaporin (2024), the paper on complex solutions of Brent equations by nonlinear least squares.
  - It mentions ⟨3,4,7:63⟩ only as future work, and says that a study of numerical accuracy remains to be done.
- **Current abstract (v7).** It recalls the history: 49 from two levels of Strassen, 47 in characteristic 2, 48 over ℂ. It says the rational algorithm is valid over every ring except those of characteristic 2. It adds an SLP with fewer additions and scalar multiplications, an alternative-basis variant, and a rational ⟨3,4,7:63⟩. — [arXiv abs](https://arxiv.org/abs/2506.13242)
- **v7 (27 Jul 2026).** — [v7 HTML](https://arxiv.org/html/2506.13242)
  - Method: isotropy actions on AlphaEvolve's complex decomposition, a stabilizer subgroup, and a lemma (3.2) that gives an isotropy making the generators and seeds rational. The rational scheme is written out in equations 35–82.
  - L, R and P have 400, 240 and 320 nonzeros; a naive program needs 1,216 operations.
  - Optimized SLP: 315 operations, giving (347/32)·n^(2+log₄3) − (315/32)·n² ≈ 10.84375·n^2.7925.
  - Alternative-basis variant: ≈ 7·n^(log₄48) − 6·n^(log₄47), with change-of-basis SLPs totalling 312 operations, which count only in lower-order terms.
  - The conclusion says a constant of 262/32 ≈ 8.1875 may be reachable at other points of the orbit.
  - Appendix B: a rational ⟨3,4,7:63⟩, better than the 66 in Smirnov (2021) and equal to AlphaEvolve's complex 63.
  - It cites MSY (arXiv 2602.13171) as independent work that supports its results.
- **Code.** PLinOpt v2.3 (commit 937cdb3), a C++ library for linear and bilinear programs at [github.com/jgdumas/plinopt](https://github.com/jgdumas/plinopt). Data files: `4x4x4_48_rational_{L,R,P}.{sms,slp}`, `4x4x4_48_rational-{ALT,CoB}_{L,R,P}.{sms,slp}`, and the same pattern for `3x4x7_63`. A Maple check file `4x4x4_48_check.mpl` is embedded in the PDF. — [v7 HTML](https://arxiv.org/html/2506.13242)
- **The fmm catalogue's 4×4×4 page** shows the DPS variant of the AlphaEvolve scheme as the one that removes the reliance on complex coefficients. Its stabilizer is a group of 64 isotropies. The page gives Maple files and lists the two 2026 variants (the more accurate one, and the Stapleton–Tichavský one with the best known complexity). — [fmm 4x4x4](https://fmm.univ-lille.fr/4x4x4.html)
- **More accurate variant, arXiv 2603.18699** (DPS; v1 19 Mar 2026, v2 27 Jul 2026, v3 29 Jul 2026; cs.DS and cs.SC). — [abs](https://arxiv.org/abs/2603.18699); [HTML v3](https://arxiv.org/html/2603.18699)
  - Ring: any ring containing an inverse of 2. Table 1 has denominators 2 and 4, and the L matrix is integral.
  - Construction: the authors minimized the 2-norm growth factor γ₂ over the De Groote orbit of the 2025 rational scheme, with orthogonal isotropies and random walks of sparse Householder updates (PLinOpt's orbiter).
  - SLP: L has 80 additions and 4 shifts; R has 68 additions and 8 shifts; P has 108 additions and 16 shifts. That is 284 operations, giving (316/32)·n^(log₄48) − (284/32)·n² ≈ 9.875·n^2.7925. An alternative-basis version has constant 7.
  - Accuracy, Table 2, (p,q) = (∞,2), growth factor γ and error-bound exponent:

    | Algorithm | γ | Exponent |
    |---|---|---|
    | Winograd's variant of ⟨2,2,2:7⟩ | 8 | 3 |
    | Strassen ⟨2,2,2:7⟩ | 6.829 | 2.772 |
    | DPS 2024 ⟨2,2,2:7⟩ | 5.966 | 2.577 |
    | DPS 2025 ⟨4,4,4:48⟩ | 38.163 | 2.628 |
    | the new variant | 25.456 | 2.335 |

  - For the new variant in the other norm pairs: (∞,∞) γ 148, exponent 3.605; (2,∞) γ 515, exponent 4.504; (2,2) γ 91.21, exponent 3.256. Strassen's algorithm has the best bound for (∞,∞) and (2,∞); the new variant has the best for (∞,2) and (2,2).
  - Remark 2.2: γ₂ = (1+√2)·64 ≈ 154.5 for the new variant, against (1+√2)(48+16√6) ≈ 210.5 for the 2025 scheme.
  - Figure 1 plots the max-norm error for normally distributed inputs of sizes 32 to 512, with errors from about 10⁻¹⁴ to 10⁻¹¹. The text says the ⟨4,4,4:48⟩ variants come very close to the classical cubic algorithm and are more accurate than the ⟨2,2,2:7⟩ ones. No timings.
- **Operation count, arXiv 2609.12027** ("Fast matrix multiplication via recursive ⟨4x4x4:48⟩ algorithms into practice"; Dumas, Pernet, Sedoglavic, Joshua Stapleton, Petr Tichavský; v1 10 Sep 2026, v2 2 Oct 2026; cs.SC). — [abs](https://arxiv.org/abs/2609.12027); [HTML v2](https://arxiv.org/html/2609.12027)
  - The scheme uses 48 multiplications and 204 other operations (200 additions or subtractions and 4 halvings) over any ring containing an inverse of 2. Recursion gives leading constant 7 + 3/8.
  - Alternative bases with square change-of-basis matrices give 6 + 13/32 (abstract). My fetch also saw 6 + 7/16 in the introduction and the conclusion, which is inconsistent.
  - Rectangular encodings with inner dimensions 24 and 32 give 5 + 2/3. Inner dimension 24 alone gives 73/12; inner dimension 47 gives 7. A sparse variant has 230 operations, constant ≈ 8.1875.
  - Tools: PLinOpt common-subexpression elimination and kernel methods. The paper calls these attained arithmetic bounds and makes no claim of optimality or of a measured runtime gain; numerical experiments are left for future work.
  - It compares arithmetic only, with variants of Strassen–Winograd and with the characteristic-2 algorithm of 47 products.
- **Timings.** DPS v7 gives none in the text I read ([v7 HTML](https://arxiv.org/html/2506.13242)), and 2603.18699 evaluates accuracy only ([HTML](https://arxiv.org/html/2603.18699)).

### Inferences
- For a recursive ⟨4,4,4:48⟩ with a additions and scalings per step, the leading constant is 1 + a/32. The sequence 353 → 315 → 284 → 230 → 204 operations gives 12.03 → 10.84 → 9.875 → 8.19 → 7.375. All these figures match the papers.
- For scale (a standard calculation, not from these papers): Strassen–Winograd with 15 additions gives 6·n^(log₂7). The 2026 constant of 7.375 multiplies the smaller power n^2.7925, so the 48 scheme needs fewer operations than Strassen–Winograd only for large enough n.
- I could not establish from the pages why the alternative-basis claim changed from 19/16 in v1 to about 7 in v7. The rectangular encodings in 2609.12027 suggest that a sparse square basis with 6 additions was not reached.

### Gaps
- No venue found for 2506.13242, 2603.18699 or 2609.12027; their abs pages list no journal reference.
- I did not find what Stapleton and Tichavský contributed to 2609.12027.
- My fetch's summary of 2609.12027 mentioned a reference by Li, Wang and Hu on a family of ⟨4×4×4:48⟩ algorithms. I could not see that entry in the reference list, and a search found no such paper. Unverified.

## 4. Is there a 4×4 rank-48 scheme with integer coefficients, valid over every ring including characteristic 2?

### Takeaway
No such scheme is known as of December 2026. Perminov's database lists ⟨4,4,4⟩ at 49 for ternary and for integer coefficients and at 48 only for rational coefficients. His GPU flip-graph search with coefficients in {−1, 0, 1} found only 49. Moran–Schwartz–Yuan (February 2026) proved that no integer scheme lies in the De Groote orbit of AlphaEvolve's scheme. Nobody has excluded an inequivalent integer scheme of rank 48, so the question remains open, and the record over every ring stays at 49.

### Cited Findings
- **Perminov's rank table** gives, for each format, the rank with ternary coefficients {−1, 0, 1} (ZT), with integer coefficients (Z) and with rational coefficients (Q). Selected rows; the table has no F₂ column and no update date. — [ranks.md](https://github.com/dronperminov/FastMatrixMultiplication/blob/master/docs/ranks.md)

  | Format | ZT | Z | Q |
  |---|---|---|---|
  | 4×4×4 | 49 | 49 | 48 |
  | 4×4×5 | 61 | 61 | 61 |
  | 4×5×5 | 76 | 76 | 76 |
  | 4×4×6 | 73 | 73 | 73 |
  | 4×4×8 | 96 | 96 | 95 |
  | 3×4×7 | 64 | 64 | 63 |

- **Perminov, "Fast Matrix Multiplication via Ternary Meta Flip Graphs", arXiv 2511.20317** (sole author A. I. Perminov; v1 25 Nov 2025, v2 29 Nov 2025). A GPU meta flip graph searches for schemes with coefficients in {−1, 0, 1}. Of 164 known schemes analysed, 92 admit a ternary implementation and 72 were not found under that constraint. Table 5 lists (4,4,4) with best known rank 48 over ℚ and ternary rank 49, and (3,4,7) with 63 over ℚ and 64 ternary. — [abs](https://arxiv.org/abs/2511.20317); [HTML v2](https://arxiv.org/html/2511.20317v2)
- **Perminov, "Fast Matrix Multiplication in Small Formats…", arXiv 2603.02398** (2 Mar 2026). It classifies coefficient rings as ℤ₂, ℤ₃, ternary ℤT, ℤ (some coefficient outside {−1, 0, 1}) and ℚ (some non-integer coefficient). It lists 4×4×4 only at rank 48 over ℚ (Table 4, exponent ≈ 2.79248) and gives no integer 48. It discusses gaps between rational and integer ranks for 3×3×6 and 2×4×5, not for 4×4×4. — [HTML](https://arxiv.org/html/2603.02398)
- **Moran, Schwartz, Yuan, "Complex to Rational Fast Matrix Multiplication", arXiv 2602.13171** (v1 13 Feb 2026; 21 pages; math.RA and cs.CC). — [abs](https://arxiv.org/abs/2602.13171); [HTML](https://arxiv.org/html/2602.13171)
  - Equivalence means De Groote actions (X, Y, Z invertible), with entries in the target ring up to scalars.
  - Proposition 3: if the trace of some product of the scheme's matrices is not an integer, no conjugation makes them all integral.
  - For AlphaEvolve's ⟨4,4,4,48⟩ they find two products, each of trace 1, whose product has trace 1/2. They conclude that no ℤ-equivalent form exists.
  - Their table lists AlphaEvolve's ⟨4,4,4,48⟩ with original ring ℚ[i], new ring ℤ[1/8] and no ℤ form. The same holds for AlphaEvolve's ⟨3,4,7,63⟩ (new ring ℚ, no ℤ form), Smirnov's ⟨3,3,6,40⟩ (ℤ[1/2], no ℤ form), ⟨2,4,5,32⟩ (ℤ[1/2], no ℤ form) and ⟨2,4,4,26⟩ (ℤ[1/2], no ℤ form, shown by a triple trace).
  - Kaporin's ⟨4,4,4,48⟩ over ℂ has no ℝ form.
- **The fmm catalogue's 4×4×4 page** shows only the rational DPS variant at rank 48 and gives no integer version — [fmm 4x4x4](https://fmm.univ-lille.fr/4x4x4.html)
- **Characteristic 2 in the October 2026 paper.** 2609.12027 describes the 47-product algorithm as working in characteristic 2 only, and does not discuss integer-only schemes — [HTML](https://arxiv.org/html/2609.12027)
- **Kauers and Wood in the catalogue.** The fmm catalogue cites Kauers and Wood (2025) in rows for other formats, such as 3×7×7, 4×5×6, 4×6×7 and 4×7×7, not for 4×4×4 — [fmm catalogue](https://fmm.univ-lille.fr/)

### Inferences
- MSY's trace obstruction does not change when the rank-one terms are rescaled or when the De Groote action is applied. So it rules out every integer scheme in AlphaEvolve's orbit, and with it every integer scheme in the orbit of DPS's rational scheme and its 2026 variants. It says nothing about rank-48 schemes outside that orbit.
- Kaporin's orbit has no real point, so it has no integer point either.
- A ℤ-scheme of rank 48 would reduce mod 2 to an F₂-scheme of rank 48. Since rank 47 is known over F₂, characteristic 2 gives no obstruction to such a scheme.
- Perminov's ternary search found 49 for (4,4,4). This is evidence that an integer 48, if one exists, is not easy to reach by flip-graph walks over {−1, 0, 1}. It is not a proof.

### Gaps
- My searches (integer coefficients, every ring, characteristic 2, 2025–2026) found no claim of a ⟨4,4,4:48⟩ with integer coefficients, and no 2025–2026 4×4 result by Kauers–Wood, Moosbauer–Poole, Heule or Arai. This is a negative search result, not a source.
- I found no paper that searched specifically for an integer 4×4 scheme of rank 48 outside AlphaEvolve's orbit, other than Perminov's general ternary search, and no impossibility result.
- Perminov's rank table has no ℤ₂ column. The characteristic-2 status (47, or lower) belongs to the characteristic-2 researcher.

## 5. Further 4×4 results after mid-2025 by ring, and related formats (⟨4,4,5⟩, ⟨4,4,8⟩, ⟨4,5,5⟩ and others)

### Takeaway
After mid-2025 no ⟨4,4,4⟩ rank below 48 appeared in characteristic 0, and none below 47 appeared in characteristic 2 in the sources I read. Later 4×4 work improved additions, accuracy and the coefficient ring instead. In related formats, AlphaEvolve (2025) lowered ⟨4,4,5⟩ to 61, ⟨4,4,7⟩ to 85, ⟨4,4,8⟩ to 96 (complex) and ⟨4,5,6⟩ to 90, and left ⟨4,5,5⟩ at 76. Perminov (2026) lowered ⟨4,4,8⟩ to 95 over ℚ. DPS gave a rational ⟨3,4,7:63⟩.

### Cited Findings
- **No 4×4 below 48 in characteristic 0.** The fmm catalogue lists ⟨4×4×4:48⟩ (AlphaEvolve 2025) as its 4×4×4 entry — [fmm](https://fmm.univ-lille.fr/). Perminov's ℚ rank is 48 — [ranks.md](https://github.com/dronperminov/FastMatrixMultiplication/blob/master/docs/ranks.md). The March 2026 paper improves accuracy, not rank — [2603.18699](https://arxiv.org/abs/2603.18699). An extended search of my own for a 47 over ℚ or ℂ found none (a negative search result, not a source).
- **Characteristic 2.** The 47 of AlphaTensor is still the characteristic-2 reference in the October 2026 paper — [2609.12027 HTML](https://arxiv.org/html/2609.12027). I found no 46.
- **AlphaEvolve's 4×n formats.** ⟨4,4,5⟩ 62 → 61, ⟨4,4,7⟩ 87 → 85, ⟨4,4,8⟩ 98 → 96 (complex), ⟨4,5,6⟩ 93 → 90 — [AlphaEvolve HTML](https://arxiv.org/html/2506.13131). The catalogue credits ⟨4,5,5:76⟩ to Fawzi et al. (2022), so AlphaEvolve did not improve it — [fmm](https://fmm.univ-lille.fr/)
- **Current catalogue entries:**
  - ⟨4×4×5:61⟩, AlphaEvolve 2025, ω ≈ 2.814365
  - ⟨4×4×6:73⟩, Smirnov 2023, 2.819982
  - ⟨4×4×7:85⟩, AlphaEvolve 2025, 2.824617
  - ⟨4×4×8:95⟩, Perminov 2026 ([GitHub](https://github.com/dronperminov/FastMatrixMultiplication)), 2.815652
  - ⟨4×4×9:104⟩, Smirnov 2022 (irrational coefficients), 2.803561
  - ⟨4×5×5:76⟩, Fawzi et al. 2022, 2.821220

  The page notes that the database is being reconstructed. — [fmm](https://fmm.univ-lille.fr/)
- **Ring detail from Perminov's table.** ⟨4,4,8⟩ is 95 over ℚ and 96 over ℤ and ternary coefficients; ⟨4,4,5⟩ 61 and ⟨4,5,5⟩ 76 exist with ternary coefficients — [ranks.md](https://github.com/dronperminov/FastMatrixMultiplication/blob/master/docs/ranks.md)
- **Perminov, Nov 2025.** He found a ternary (4,4,8) of rank 96, previously known only with non-integer coefficients; over the binary field he lowered (4,4,8) from 96 to 94. His Table 4 lowers the naive addition counts of (4,4,5) rank 61 from 455 to 452 and of (4,5,5) rank 76 from 549 to 532. — [HTML v2](https://arxiv.org/html/2511.20317v2)
- **DPS's rational ⟨3,4,7:63⟩** (v7 Appendix B) is better than the earlier 66 and equal to AlphaEvolve's complex 63 — [v7 HTML](https://arxiv.org/html/2506.13242). MSY show that it has no ℤ form — [MSY HTML](https://arxiv.org/html/2602.13171)
- **Perminov's later 2026 papers, seen in search excerpts only.** arXiv 2603.02398 covers 680 formats from 2×2×2 to 16×16×16 with 79 rank improvements, among them 4×4×10 at 115. arXiv 2606.02480 (June 2026, "Meta Flip Graph meets Serendipitous Product") claims improved ranks for 207 formats and 23 new schemes with exponent below log₂7, 52 in all. — [2603.02398](https://arxiv.org/abs/2603.02398); [2606.02480](https://arxiv.org/html/2606.02480) (unverified beyond the excerpts)

### Inferences
- In the papers I read, every improvement on 4×4 after June 2025 concerns the coefficient ring (ℂ → ℚ with 1/2), the additive constant (12.03 → 7.375) or the accuracy (error exponent 2.628 → 2.335). None lowers the rank.
- Among the related formats in the catalogue, ⟨4,4,9:104⟩ (2.8036, irrational coefficients over ℚ(√161) per MSY) and ⟨4,4,10:115⟩ (2.8048) give better exponents than ⟨4,4,8⟩, but none beats log₄48.

### Gaps
- The catalogue's main table does not give coefficient rings. I relied on Perminov's table for the ring of each rank.
- I did not verify the exact content of Perminov's June 2026 paper (2606.02480).

## 6. Press and blog descriptions against the papers' own scoping; do the papers compare exponents with other formats?

### Takeaway
DeepMind's blog and the press called the result a first improvement on Strassen's 1969 algorithm in 56 years, for 4×4 complex-valued matrices. VentureBeat said a 56-year-old record fell. Forum discussion quickly raised Winograd's 48 for commutative rings (1967 or 1968), which does not recurse, and Waksman's 46 (1970). That Waksman's method is also commutative is my background knowledge, not checked here. None of the 2025 papers I read compares the exponent log₄48 ≈ 2.7925 with earlier exact characteristic-0 schemes in other formats. For example, Smirnov's ⟨3,3,6:40⟩, with coefficients in ℤ[1/2] according to MSY, gives ≈ 2.7743, which is better.

### Cited Findings
- **DeepMind blog (14 May 2025).** AlphaEvolve's procedure found an algorithm for 4×4 complex-valued matrices with 48 scalar multiplications. The blog says this improves on Strassen's 1969 algorithm, the best known before in this setting, and calls AlphaEvolve a big step beyond AlphaTensor, which for 4×4 had only improved binary arithmetic. — [blog](https://deepmind.google/discover/blog/alphaevolve-a-gemini-powered-coding-agent-for-designing-advanced-algorithms/)
- **VentureBeat (Michael Nuñez, 14 May 2025).** In its own words, the article says one discovery toppled a mathematical record that had stood for 56 years, multiplying two 4×4 complex-valued matrices with 48 scalar multiplications instead of 49. It quotes Matej Balog saying that AlphaEvolve beat Strassen's 1969 algorithm for these 4×4 matrices for the first time in that setting. — [VentureBeat](https://venturebeat.com/ai/meet-alphaevolve-the-google-ai-that-writes-its-own-code-and-just-saved-millions-in-computing-costs)
- **Hacker News (14–20 May 2025).**
  - A commenter cited Winograd's 1967 algorithm, which uses 48 multiplications for 4×4 over any commutative ring.
  - Another cited Waksman's (1970) 46 multiplications, which may need divisions by 2.
  - The author commenter explained that Winograd's method is not a rank-48 tensor factorization and does not recurse.
  - One commenter quoted the paper's characteristic-0 wording.
  - A commenter noted that the fmm 4x4x4 page then listed 49.
  - The thread links a 2019 math.stackexchange answer (https://math.stackexchange.com/questions/578342/number-of-elementary-multiplications-for-multiplying-4x4-matrices) and a Mastodon post by Fredrik Johansson (https://mathstodon.xyz/@fredrikj/114508287537669113). I did not open either.

  — [HN](https://news.ycombinator.com/item?id=43988380). Winograd's paper is usually cited as IEEE Trans. Computers C-17 (1968); that is unverified here.
- **Critical blog notes, seen only as search excerpts.**
  - Ernest Davis (NYU) argues that the count of real multiplications for real inputs is not 48: between 50 if only one multiplication is complex and 144 if all are complex — [AlphaEvolveNotes.pdf](https://cs.nyu.edu/~davise/papers/AlphaEvolveNotes.pdf) (a PDF, not opened; unverified)
  - A Julia Discourse thread says AlphaEvolve had no measure of numerical stability — [discourse.julialang.org](https://discourse.julialang.org/t/new-4x4-algorithm-found/129012) (search excerpt; a forum opinion)
- **How the papers scope their claims.**
  - AlphaEvolve limits the claim to 4×4 complex-valued matrices and to characteristic 0. It says Strassen's 49 works over any field, and that AlphaTensor's 47 is specific to the field with two elements — [arXiv HTML](https://arxiv.org/html/2506.13131)
  - DPS say "non-complex" and "rational". The 47 is characteristic 2 only, and a footnote gives Kaporin (2024) credit for an earlier similar announcement — [v1 HTML](https://arxiv.org/html/2506.13242v1)
  - 2609.12027 states that its bounds are arithmetic and makes no claim of a measured runtime gain — [HTML](https://arxiv.org/html/2609.12027)
- **Exponent comparisons with other formats.**
  - I found no such comparison in the AlphaEvolve paper. It cites Smirnov ([91]–[93]) only for previous ranks in Table 3 — [arXiv HTML](https://arxiv.org/html/2506.13131)
  - DPS v1 does not mention ω, Smirnov or ⟨3,3,6:40⟩ — [v1 HTML](https://arxiv.org/html/2506.13242v1)
  - DPS v7 names Smirnov's ⟨3×3×6:40⟩ only in a list of stabilizers of known decompositions (Section 3.1) — [v7 HTML](https://arxiv.org/html/2506.13242)
  - MSY record Smirnov's ⟨3,3,6,40⟩ as a scheme over ℤ[1/2] with no ℤ form — [MSY HTML](https://arxiv.org/html/2602.13171)
  - Perminov (March 2026) lists ⟨4×4×4:48⟩ (≈ 2.79248) and ⟨3×4×7:63⟩ (≈ 2.80522) among his schemes with exponents below Strassen's — [2603.02398 HTML](https://arxiv.org/html/2603.02398)

### Inferences
- The claim of a first improvement in 56 years is accurate only in a narrow sense: an exact, recursive (tensor-rank) 4×4 scheme with fewer than 49 multiplications in characteristic 0. Even then it omits Kaporin (2024). It is not an exponent record.
- By my computation, ⟨3,3,6:40⟩ gives 3·ln 40 / ln 54 ≈ 2.7743, below log₄48 ≈ 2.7925. If MSY are right that its coefficients lie in ℤ[1/2], then since 2013 a better exponent than the 2025 4×4 result had held over the same rings, those in which 2 is invertible. Smirnov's work belongs to another researcher; this point is my inference.
- In characteristic 2, AlphaTensor's ⟨4,4,4:47⟩ (2.7773) was already better than 48 in 2022.

### Gaps
- Mainstream science press beyond VentureBeat: The Register's article (15 May 2025) sits behind a bot wall, and my searches found no Quanta or New Scientist piece on the 4×4 result. I could not survey press wording more widely.
- The Davis notes and the Julia thread are known only from search excerpts.
