# Proof scope and verification record · Part V

**13 December 2026** · [Paper](Manuscript.md) · [PDF](Manuscript.pdf) · [Source](Manuscript.tex) · [中文摘要](摘要.md)

ZougeKanade. *Covering and separation for short samples of prime reciprocals*. Zouge Mathematics, Preprint 001, Part V, 13 December 2026.

## What the sample guarantees

Theorem 1 starts with any finite set $`E`$ of distinct primes with both $`\lvert E\rvert`$ and $`\min E`$ at least $`x^{1.99}`$. There is no upper bound on the primes. The selection is without replacement. Given the history, the next draw is uniform on a set of at least $`\lvert E\rvert/3`$ unused primes. The candidate set may change with the history.

With probability tending to one as $`x\to\infty`$, the same ordered sample works for every permitted consecutive block and every real target vector. The rounding can depend on both. The theorem gives no such guarantee for an arbitrary small subset specified in advance. It does not reduce a general list of integers to an admissible set of primes or give the linear exponent in [Erdős problem 312](https://www.erdosproblems.com/312).

| Statement | Where to check it | Scope |
|---|---|---|
| Theorem 1 | Sections 3–5 and Appendices A–E | The event (4.1) uses integer pairs and conditional probabilities. The proof fixes common columns before counting lattice points and recovers a single table on many primes. |
| Corollary 2, separation | Section 2.1 | The first $`m=\lceil100x\rceil`$ positions yield a separated subset. All its points come from the same box. |
| Corollary 2, concentration | Section 2.2 | Translation counts bound the uniform measure on each half of the original box. Conditioning gives the full-box bound. No rows are discarded. |
| Corollary 2, absolute integral | Section 2.3 | The product law on coefficients holds with the sample fixed. Squared integrals on the two halves give (1.4). This weighted integral does not bound the unweighted measure of simultaneous near multiples in the original prime set. |
| Corollary 3 | Section 1.1 and Section 2.1 | For every set satisfying (1.5), one successful sample suffices. The two applications use different targets. |

### Two applications of the same covering theorem

Set $`L=\log x`$, $`\eta=e^{-x}`$, $`\delta=10^{-5}`$, $`\lambda=L^{-2}`$ and $`\alpha=x^{-2\delta}`$. In the following comparison $`\lvert E\rvert=N=\lceil\lceil x^{2-\delta}\rceil/L\rceil`$ and $`\min E\ge NL^2`$.

1. **Counting occupied intervals.** Use $`v_p=Tp/m`$ on a grid of mesh $`3\eta`$ in $`[\lambda/3,2\lambda/3]`$. Extension by zero preserves the total mass bound $`\lambda`$ and the coordinate bound $`\lambda/m\le\alpha\lambda`$. Strictly separated sums occupy distinct half-open intervals of width $`\eta`$. The logarithm of the count is at least $`x-2\log L-O(1)`$. Thus (1.6) proves the sufficient condition in [Part III, release v1.2.1, equation (7.6)](https://github.com/ZougeKanade/math/blob/v1.2.1/preprints/001-reciprocal-subsums/companions/Part-III/Manuscript.tex#L1441-L1468) with both restrictions intact. No prescribed multiplicities are needed.
2. **Approaching one.** Here each prime supplies $`M_p`$ copies with $`M_p/p\ge\alpha`$. Use $`v_p=(1-\eta/2)p/m`$. The rounded coefficients satisfy $`0\le n_p/p\le 2/m\le\alpha`$, and the sum belongs to $`(1-\eta,1)`$. For large $`x`$ this exceeds the counting budget $`\lambda`$.

## Proof inputs and arithmetic

Section 3.1 uses [Reis–Rothvoss v5, Theorems 1, 3 and 35](https://arxiv.org/abs/2303.14605v5) for reverse Minkowski, the covering radius estimate and reverse Santaló. Appendix B.1 adapts the coupling in [Letwin–Reis–Rothvoss v2, Section 4.3](https://arxiv.org/abs/2610.29238v2). The matrix scaling and sign fourth moment argument has a precedent in [Lakhani–Mukhopadhyay, revision 1, Section 3.1](https://eccc.weizmann.ac.il/report/2026/185/revision/1/download/). Appendix B.1 gives the proof of the mixed inner product estimate in the argument for (B.1). It uses the fourth moment of the sign matrix, conditional unbiasedness and a second moment bound for the rounded matrix.

Proposition 3.1 is proved here with the label and height bounds of (3.2). The proof does not require a theorem from Part IV. In Appendix E.4 the four margins are affine in $`\rho`$ on $`[0,1/105]`$. Substitution at the endpoints gives the following exact values, in the order of the rows in the paper.

| Row | $`\rho=0`$ | $`\rho=1/105`$ |
|---|---:|---:|
| 1 | 92249/140000 | 206747/420000 |
| 2 | 18931/87500 | 383/12500 |
| 3 | 101231/700000 | 1231/700000 |
| 4 | 6337/25000 | 83077/525000 |

Local rational arithmetic checks passed for 102 strict comparisons and 19 identities using transcribed expressions. These checks concern numerical margins only. They establish neither the analytic arguments nor a numerical starting threshold for $`x`$.

## Authorship and review

ZougeKanade is the sole named author. Zouge Mathematics is the project name and implies no institutional affiliation. ZougeKanade initiated the project, chose the problem, organized the work and made the research and publication decisions. AI agents in OpenAI Codex developed the arguments, searched for counterexamples, checked portions of the proofs and prepared and revised the text.

Gemini Hydrogen returned one combined report describing a two-stage AI review of the preceding drafts. The review treated external theorems as given. The present signed revision was not directly reviewed by Gemini Hydrogen. There has been no human peer review or new Lean formalization. No claim of priority is made.

The signed revision clarifies the sampling rule and limits in the abstract, separates the two applications in Corollary 3, specifies the estimate proved in Appendix B.1 and adds attribution and a fixed link to Part III. The original numbering is retained.

## Document checks

| Item | Result |
|---|---|
| Source | 52 unique labels, 119 internal cross-references and four bibliography entries. All reference and citation keys resolve. |
| Comparison | The six theorem, corollary, proposition and lemma statements, 34 numbered display environments and 62 unnumbered displays agree with the reviewed source. |
| PDF | Tectonic 0.17.0 with cached packages, 21 pages, 21 embedded fonts and 125 internal links with valid destinations. All pages were rendered and inspected for layout. |

To rebuild the PDF, run `tectonic Manuscript.tex` with the necessary TeX packages available. The bibliography is embedded in the source. For discrepancies in notation, consult the source and the numbered statement or equation.

| Version | SHA-256 of the LaTeX source |
|---|---|
| Unsigned draft reviewed by Gemini Hydrogen | `ca63e62a4798961fd6521398dfda0d37c70fbd5c55bdf9749dedfff84c547cb5` |
| Signed manuscript of 13 December 2026 | `41e38b2dfdffedb8b310e320539294ee269e2028b1c034c820d8b423a03271fa` |
