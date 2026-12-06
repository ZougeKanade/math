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

Ordinary local Lean compilation covered the necessary arithmetic direction for arbitrary positive $K$, equality of the continuous and grid cutoffs and the special case $K=1$. General arithmetic sufficiency and the quantitative strengthening lack complete formal verification. No Lean development is distributed in this edition. The paper gives its own mathematical arguments and can be read independently of the [companion Chen preprint](../002-chen-windows/README.md).

## Review and limits

ZougeKanade directed the project. OpenAI Codex assisted with the arguments, writing, code and internal checks. Gemini Hydrogen read an earlier draft, including the team's own assessments, and reported rerunning the numerical examples. This was an AI review. No human peer review or determination of priority is claimed. See [contributions](../../ATTRIBUTION.md).

The publication checks used CPython 3.12.16 with assertions enabled. From this directory, compare the outputs above and check the files against [SHA256SUMS](SHA256SUMS), for example with `sha256sum -c SHA256SUMS` on an LF checkout. The manifest excludes itself. Revision 1 contains paper arguments and Python checks. A complete Lean proof, independent rebuild and kernel replay remain outstanding.
