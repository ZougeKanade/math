# Proof scope and verification record · Part IV

**13 December 2026** · [Paper](Manuscript.md) · [PDF](Manuscript.pdf) · [Source](Manuscript.tex) · [中文摘要](摘要.md)

ZougeKanade. *A Power Improvement for Reciprocal Subsums Approaching One from Below*. Zouge Mathematics, Preprint 001, Part IV, 13 December 2026.

## What the two theorems assert

Fix the exponent $`\gamma`$ before choosing the input. For every real $`K>1`$ and every finite list of total reciprocal mass greater than $`K`$, some subsum lies in $`(1-\exp(-c_\gamma K^\gamma),1]`$. The constant is uniform in the list, its length and $`K`$. Repetitions can be selected separately. A zero denominator contributes zero.

| Result | Range and example | Lattice input |
|---|---|---|
| Theorem 1 | $`1/2<\gamma<1520/2959`$, including $`19/37`$ | The elementary argument for orthogonal direct sums in Section 5.1 suffices for the stability comparisons. This theorem does not use Chen–Yuan. |
| Theorem 2 | $`1/2<\gamma<400/773`$, including $`15/29`$ | Section 5.2 uses a tensor square and Section 5.3 may use two different factors. Both comparisons use [Chen–Yuan v1, Theorem 1.2](https://arxiv.org/pdf/2611.28474v1#page=6). |

Both proofs invoke [Reis–Rothvoss v5, Theorems 1, 3 and 35](https://arxiv.org/pdf/2303.14605v5). They use the reverse Minkowski estimate in Section 4.1, and the covering and inverse Santaló estimates in Section 1.1. In the tensor version the relevant maximal slopes are nonpositive. The lattice factors need not have determinant one.

Neither right endpoint is included. No numerical starting threshold is given. Compared with [Part I, Theorem A](https://github.com/ZougeKanade/math/blob/v1.2.1/preprints/001-reciprocal-subsums/Manuscript.md), the gain is asymptotic for each fixed admissible exponent. The proof includes the reduction to general lists and can be read independently of [Part II](https://github.com/ZougeKanade/math/blob/v1.2.1/preprints/001-reciprocal-subsums/companions/Part-II/Manuscript.md) and [Part III](https://github.com/ZougeKanade/math/blob/v1.2.1/preprints/001-reciprocal-subsums/companions/Part-III/Manuscript.md). The linear exponent in [Erdős problem 312](https://www.erdosproblems.com/312) remains open.

## Where to check the argument

| Location | Point to check |
|---|---|
| Proposition 1.1 and (3)–(4) | The statement covers every admissible set of distinct primes, without an upper bound on the primes. The rows use simultaneous residues on a common column set. |
| Lemma 3.1 and (7)–(14) | Repeated approximation multiplies the two residual lengths. After five iterations the resulting low-dimensional approximation contradicts separation of distinct integer rows. |
| Sections 4.2–4.4 | The rounding argument uses the coupling of [Letwin–Reis–Rothvoss v2, Section 4.3](https://arxiv.org/pdf/2610.29238v2#page=17). The scaling and sign argument has a close precedent in [Lakhani–Mukhopadhyay, revision 1, Section 3.1](https://eccc.weizmann.ac.il/report/2026/185/revision/1/download/#page=12). Lemma 4.1 proves the mixed inner product estimate needed for a conditionally unbiased perturbation. |
| Sections 5.2–5.5 | In (22) two blocks are drawn independently by size. The errors in (23) are fixed before choosing integer directions. Both versions use (19) for the three groups in (25), where subtracting the first-order Taylor terms gives divisibility by a prime square. |
| Sections 6–8 | Batches are prescribed before the two maps in (30). In (34b) both estimates use the same spectral projection, and the projected inner products may have either sign. In the large moment case the bound on the moment is obtained before using the approximation errors. The two cases meet at (34). |
| Section 9 | When applying (36), combine the relevant classes with a common ratio before paying the additive cost. The last step also treats bounded $`K`$ and preserves the strict lower endpoint. |

### Arithmetic checks

The eleven expressions in Section 8.5 are affine on the parameter region for each version. To reproduce the table, set $`\theta=0`$ and substitute the vertices $`(0,0)`$, $`(\sigma_0,0)`$ and $`(\sigma_0,c_{\rm dim}\sigma_0)`$ in the variables $`(\sigma,\rho)`$. Use $`(\sigma_0,c_{\rm dim})=(81/1520,2/3)`$ or $`(27/400,1/2)`$. Multiply the common origin values by 160 and the remaining values by 30400 or 16000, respectively. Subtracting the value at $`\theta=0`$ from the value at $`\theta=1`$ gives each coefficient of $`\theta`$.

An exact rational calculation matched all 55 displayed integers and all 11 coefficients against the signed source. At the last vertex in each version rows 2 and 4 vanish. The lower bound $`0.099724(1-\sigma/\sigma_0)`$ applies only to these eleven expressions. This calculation checks the transcribed arithmetic. It cannot certify the reasoning that produces the inequalities.

## Revision and review

ZougeKanade selected the problem, organized the work and made the publication decisions. AI agents in OpenAI Codex developed and checked the arguments, compared sources and prepared the manuscripts. Individual checks varied in coverage and prior exposure to the proof.

Gemini Hydrogen returned one combined report describing a two-stage AI review of the preceding drafts. No separate first-stage report was available for comparison. This record counts one external AI review. The cited external theorems were taken as inputs and their original proofs were not independently verified. There has been no human peer review. No new Lean formalization accompanies this paper. The [Lean record for Part I](https://github.com/ZougeKanade/math/blob/v1.2.1/preprints/001-reciprocal-subsums/lean/Verification.md) covers earlier results only.

The signed text adds the author and contribution statements, identifies the lattice dependencies immediately after the theorems, clarifies which estimate is proved in Section 4.3, and links the earlier papers to release v1.2.1. The covering-radius argument at the beginning of Section 1 is retained. The two theorem statements, the numbered equations and the parameter table are unchanged.

## Document checks

| Item | Result |
|---|---|
| Source | 71 unique labels, 143 internal cross-references and 10 bibliography entries. All reference and citation keys resolve. |
| PDF | Tectonic 0.17.0 with cached packages, 28 pages, 19 embedded fonts and 162 internal links with destinations. All pages were rendered for layout inspection. |
| Comparison | The two main theorem environments, all 40 tagged equations, the unnumbered displays and the inline mathematical expressions agree with the reviewed source. |

To rebuild the PDF, run `tectonic Manuscript.tex` with the necessary TeX packages available. The references are embedded in the source. For a discrepancy in mathematical notation, consult the source and the numbered statement or equation.

| Version | SHA-256 of the LaTeX source |
|---|---|
| Unsigned draft supplied for review | `6b7f6885a0078cd8441f69ad4a0a1f0cd37e50ca04152abeb039e82098c2fcf0` |
| Signed manuscript of 13 December 2026 | `4dfad199da1f404e4feeb823dc8166f6f11f84af8beef35545f94b15c426d6f0` |
