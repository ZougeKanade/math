# What the Chen bound counts and how to check it

[Paper](Manuscript.md) · [中文摘要](摘要.md) · [Citation and commands](README.md)

## Quantifiers and normalization

Fix $`0\lt A\lt B\lt 1`$ before taking $N$ to infinity through even integers. Count a source prime $p$ once when $`AN\lt N-p\le BN`$ and its complement is prime or a product of two distinct primes. Every prime factor must strictly exceed $N^\beta$. The lower bound is $cW$, where $W=(B-A)\mathfrak S(N)N/\log^2 N$ uses the full binary singular series. The threshold for sufficiently large $N$ can depend on the window. Even the entire lower bound could come from semiprime complements.

For the central window $(N/4,N/2]$, compare [Daniel, Theorem 1.1](https://zenodo.org/records/24457310). His scale $M$ satisfies $M/W=(\log N/\log(N/2))^2\to1$. The strict margin below permits $0.052M$ for sufficiently large $N$, with cutoff $N^{0.267}$ in place of $(N/2)^{0.267}$. The ratio $0.052/0.008=6.5$ compares stated guarantees. It says nothing about a ratio of observed counts. The $0.270$ row trades a smaller guarantee for a stronger cutoff.

## Reading the proof

1. In §1 check the fourth-root partition and the square-factor error. The direct sieve gives a lower estimate. The switched sieve bounds the unwanted three-factor layer and a band of two-factor products from above.
2. Check the distribution inputs in §2 against [Lichtman v1](https://arxiv.org/pdf/2309.08522v1), in particular the allowed shift, the rough support, uniformity after imposing coprimality and the three independent modulus weights. Check that the assignments used later satisfy all inequalities simultaneously. An estimate for separated weights need not hold for an arbitrary weight on their product.
3. On the switched side, check the second marking within the same expansion. Only certified subregions contribute the extra gain. Check the signs before rounding, the coverage of the continuous regions and the limit with the window fixed.

| Supplement | What to inspect |
|---|---|
| [Small moduli](SmallModuli.md) | Uniformity in the cutoff and the extra coprimality restriction, starting from Siegel–Walfisz |
| [Two free variables](FreeVariables.md) | Rectangle discrepancies from a complete Weil bound, the roughness restriction and moving product endpoints |
| [Positive shifts](MovingShift.md) | The reciprocity phase, coefficient collisions and the application of a spectral estimate from Lichtman |
| [Comparable shifts](ComparableShift.md) | An alternative for the range used here. Check the normalization at both cusps, both signs, continuous and old spectra, Hecke inversion and the transform bounds on short blocks |

These deductions still use deep external results. In particular, the alternative route uses the Kuznetsov formula, ordinary spectral large sieves and bounds for Hecke eigenvalues. We have not independently verified all of the underlying automorphic theory. The appendices explain sufficient inputs without claiming an error in earlier work.

For the two signs and the normalization of the spectral coefficients, compare [Drappeau v4, Lemma 4.5](https://arxiv.org/pdf/1504.05549v4#page=12) and [Proposition 4.7](https://arxiv.org/pdf/1504.05549v4#page=13). For the continuous spectrum, see [Young v2, §8](https://arxiv.org/pdf/1710.03624v2#page=19). In tracing the argument, distinguish the pairing in the trace formula from the positive square norms used after Cauchy's inequality.

## Reproduce the arithmetic

Run the two commands in the [overview](README.md) from this directory. [check.py](certificates/check.py) runs three programs, checks exit status and reports the digest of each source. Timestamps vary.

* [lower.py](certificates/lower.py) uses four vertex bounds. The loss is at most $9629/5000000$ and the lower coefficient rounded down is $0.852205328449$.
* [lower_grid.py](certificates/lower_grid.py) checks the lower calculation by a separate mesh enclosure. Its rounded value is $0.852135397409$. Both calculations use the same analytic reduction.
* [upper.py](certificates/upper.py) gives the three-factor contribution $0.49928642676051$. Adding the two-factor band gives the upper column below.
* [table_check.py](certificates/table_check.py) checks integer inequalities for the two directed primitive tables in the upper calculation. It checks a pinned portion of the source and should print “Both directed primitive tables passed.”

The margin is $0.85213539$ minus the upper column minus the stated $c$. Its strict positivity allows the asymptotic errors in the paper.

| $\beta$ | $c$ | Upper coefficient | Margin |
|---:|---:|---:|---:|
| 0.267 | 0.052 | 0.79974512529639 | 0.00039026470361 |
| 0.2695 | 0.0092 | 0.84289091701413 | 0.00004447298587 |
| 0.270 | 0.00064 | 0.85148692955823 | 0.00000846044177 |

The programs check finite arithmetic. The connection to the prime counts requires the analysis in the paper. Partial local Lean work covers components such as counting reductions. In particular, an implication that assumes the needed bounds on the sieve sums still requires proofs of those bounds. No closed Lean proof of Theorem 1 accompanies this edition.

## Review and limits

ZougeKanade directed the project. OpenAI Codex assisted with the arguments, writing, code and internal checks. Gemini Hydrogen read an earlier draft, including the team's own assessments, and reported rerunning the numerical examples. This was an AI review. No human peer review or determination of priority is claimed. See [contributions](../../ATTRIBUTION.md).

The publication checks used CPython 3.12.16 with assertions enabled. From this directory, compare the outputs above and check the files against [SHA256SUMS](SHA256SUMS), for example with `sha256sum -c SHA256SUMS` on an LF checkout. The manifest excludes itself. Revision 1 contains paper arguments and Python checks. A complete Lean proof, independent rebuild and kernel replay remain outstanding.
