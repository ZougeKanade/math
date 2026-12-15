# Checking the three threshold descriptions

[Paper](Manuscript.md) · [中文摘要](摘要.md) · [Citation and commands](README.md)

## Which implications matter?

Fix $K\ge1$. The arithmetic problem permits weights that depend on the even target. Their common upper bound is chosen before the accuracy exponents. Each divisor has its own interval and progression tests. Sum the separate worst errors. Layers above $K$ retain unit weight, and all source primes with prime complement receive zero weight.

Theorem 1 compares three suprema, with the empty supremum set to zero. The proof must work at every strictly smaller positive level where a loss of level is allowed. General attainment at the common endpoint remains open here.

For $K=2$ the common supremum is $1/2$ and is excluded. At every smaller level the two-factor density can carry mass one on a central interval. As the level tends to $1/2$, that interval shrinks. To exclude arithmetic feasibility at the endpoint it matters that the necessary direction retains a common bound on the density across the smaller levels.

| Passage | Check |
|---|---|
| Arithmetic to continuous | Use the measured rows in finite inclusion and exclusion before discarding repeated factors. The two windows supply normalization without assuming a lower bound for every target. |
| Continuous to grid | Multinomial sampling gives reference mass $n/(j!\prod_i k_i)$. Keep a fixed positive support cutoff and common bound across infinitely many denominators. |
| Grid to continuous | Control signed mass under projection and take limits on the open visible region. Include the empty projection. |
| Continuous to arithmetic | Preserve nonnegativity in smoothing. Control each marked fiber, the dependence on the growing grid and the sum over divisors after moving back to actual primes. |

In Theorem 2, above the threshold and for each fixed weight bound, the positive loss constant is chosen before the exceptional-set exponent. Ordinary intervals already suffice. Check the typical lower bound for the full pair count in §7 and the finite choice of tests. The appendix also gives a weaker positive-proportion conclusion under weaker inputs.

[Ford and Maynard, §6](https://arxiv.org/pdf/2407.14368#page=29) provide antecedents for continuous cancellation and fragmentation. Here the comparison concerns finite layers on reflected primes, including the return to arithmetic weights. These target-dependent assignments cannot establish a failure of Goldbach for the original unit weights.

## Reproduce the boundary example

Run the [grid program](certificates/grid.py) as in the [overview](README.md). At $K=3$ and denominator 12, one assignment passes at level $1/2$. Increasing the level to $61/120$ makes a singleton and a pair visible. The atom $(6,6)$ contributes twice its mass $7/6$ to the singleton. The three orderings of $(3,3,6)$ add $3/18$ there and $6/18$ to the pair. Thus equal coordinates still give distinct injections. Collect signed mass before taking absolute values.

| Level | Integer cutoff | Variations for zero, one and two marked positions | Decision for this assignment |
|---|---:|---|---|
| $1/2$ | 6 | $0,0,0$ | Pass |
| $61/120$ | 7 | $0,5/2,1/3$ | Fail |

The program should end with “Exact finite checks passed.” A failed assignment does not exclude other assignments. A successful denominator does not supply infinitely many.

## Formal work

The [combined statement](lean/Paper003.lean) gives both main theorems for every positive integer $K$. The [verification record](lean/Verification.md) describes the build, replay, external inputs and independent internal checks. The formal proofs do not require the [companion Chen preprint](../002-chen-windows/README.md).

| Paper | Lean files | Point to check |
|---|---|---|
| (1)–(2) | [RealModel](lean/FixedLayers/RealModel.lean) · [RowMaximum](lean/FixedLayers/RowMaximum.lean) | The weight bound precedes the accuracy parameters. Each divisor takes its own maximum. |
| (3)–(7) | [Domains](lean/FixedLayers/Domains.lean) · [FiniteProgram](lean/FixedLayers/FiniteProgram.lean) | The empty projection, ordered injections and strict visibility boundary are included. |
| Theorem 1 | [Main](lean/FixedLayers/Main.lean) · [Threshold](lean/FixedLayers/Threshold.lean) · [BernsteinGrid](lean/FixedLayers/BernsteinGrid.lean) | The transfer to every strictly smaller positive level includes exponential tolerance for all sufficiently large denominators. |
| Two layers | [KTwoArithmetic](lean/KTwoArithmetic.lean) | All three cutoffs equal one half. All three exclude the endpoint. |
| Theorem 2 | [BalancedFromRepository](lean/BalancedFromRepository.lean) · [Paper003](lean/Paper003.lean) | The declaration `paper003_eq9` expands the strict discrepancy inequality with the exceptional set chosen before the weights. |
| (20) | [ReferenceCount](lean/ReferenceCount.lean) | The explicit lower bound is one eighth of the paper's scale. |

The Lean route to Theorem 2 takes an imported exceptional-set estimate and applies the finite-test argument in Appendix A. The main text derives the reference lower bound by a different argument. The [dependency notes](lean/NOTICE.md) identify the external sources and adaptations.

## Review and limits

ZougeKanade directed the project. OpenAI Codex assisted with the arguments, writing, code and independent internal checks. DeepSeek completed the main Lean build and first replay. Gemini Hydrogen read an earlier draft, including the team's own assessments, and reported rerunning the numerical examples. This was an AI review. No human peer review or determination of priority is claimed. See [contributions](../../ATTRIBUTION.md).

The original numerical checks used CPython 3.12.16 with assertions enabled. From this directory, compare the outputs above and check the files against [SHA256SUMS](SHA256SUMS), for example with `sha256sum -c SHA256SUMS` on an LF checkout. The manifest excludes itself. The [Lean input list](lean/SHA256SUMS) separately identifies the files needed to reconstruct the proof.
