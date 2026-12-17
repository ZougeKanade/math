# Proof scope and verification record · Part III

**Revised draft · 12 December 2026** · [Paper](Manuscript.md) · [PDF](Manuscript.pdf) · [Source](Manuscript.tex) · [中文摘要](摘要.md)

**Lean supplement · 17 December 2026.** The [Lean proofs](lean/README.md) cover Theorems 1–4. For Proposition 7.1, Lean derives (7.4) from (7.2) and (7.3). The existence of geometric witnesses satisfying those two estimates (`Geom73`) remains unproved in Lean. The conditional consequence also takes (7.6) as a hypothesis. See the [verification record](../Verification.md).

The four main results concern sets of distinct primes with explicit coefficient bounds. An application to a multiset with prescribed multiplicities must show that it can supply those coefficients. The paper can be read independently of Part II.

| Statement | Proof | What the quantifiers allow |
|---|---|---|
| Theorem 1 | Sections 2–3 | Choose one ordering before choosing a prefix, a deletion set and a target. Choose the coefficients last. Both error endpoints are strict. Each cap uses the original prefix length. The failure probability is stated for a specified length. |
| Theorem 2 | Section 4 | The same selected support works for all real interval centres. Greedy deletion of closed neighbourhoods gives a separated subfamily and may destroy the product structure. |
| Theorem 3 | Section 5 | All choices in a product of arithmetic progressions give separated sums. Each coordinate may have its own step size. The exponent parameter is strictly below the stated threshold. |
| Theorem 4 | Section 6 | The additional upper bound on the logarithms of the primes matters. The consecutive-coefficient guarantee applies to every sufficiently small coordinate set inside one stopping prefix. |
| Proposition 7.1 | Section 7 | The upper bound on occupied intervals assumes sufficient multiplicities and avoidance. Part III takes the matching lower bound in (7.6) as a sufficient condition. |

## Scope of the revision

Theorem 1 chooses an ordering before the length, deletion set and target are specified. Section 1.3 compares this combination of requirements with results on signed harmonic sums. Theorems 2 and 3 concern the number of separated points, whereas the fraction in Theorem 4 specifies how many coordinates may vary simultaneously with consecutive integer choices.

The external AI report questioned whether Section 7.1 incurs a loss from truncating large primes. The comparison uses the coordinate cap in both (7.4) at zero translation and (7.6). Removing that cap would change the set being counted. The extra upper bound on the primes applies to that extension only. The mass calculation uses the count of heavy primes from [Part I, Section 5.2](https://github.com/ZougeKanade/math/blob/v1.0.0/preprints/001-reciprocal-subsums/Manuscript.md), including the proof of the first case of (8).

The 12 December draft left (7.6) open. [Part V, Corollary 3](../Part-V/Manuscript.md) later supplied a paper proof with the original coordinate cap. Even the resulting consequence falls short of the linear exponent required by the original problem. No improvement to the general error bound in Part I is claimed here.

## What was checked

An external AI system reviewed the previous draft in two stages. It first saw the unsigned mathematical text and supporting material from Part I. It then received the attributed source, selected earlier arguments, internal comments and literature comparisons. One combined report was returned. The original drafting team rechecked the disputed points and prepared this revision. The report concerns the earlier draft. Human peer review remains outstanding.

The [revision record](../Changes.md) describes the changes. This file records document checks separately from the mathematical review.

| Item | Result |
|---|---|
| LaTeX | Tectonic 0.17.0, cached packages, embedded bibliography |
| PDF | 20 pages, all fonts embedded, layout inspected page by page |
| Cross-references | 48 labels and 15 bibliography entries, no unresolved references |
| Web version | 920 inline and 92 displayed expressions parsed with KaTeX 0.18.10 locally |

To recreate the PDF, run `tectonic Manuscript.tex` in this directory with the required TeX packages available. For a discrepancy in mathematical notation, refer to the source and the numbered statement or equation.

| Version | SHA-256 of the LaTeX source |
|---|---|
| Draft reviewed by the external AI, attributed copy | `7ecd90a7c6e2e8e627c265479b975f7f17e0addd28da47df4bfea1d0e2de2d03` |
| Revised draft | `98c9700fa9589ffdc6aad24fa32742b2b11bd8f586a3576c628c6dba885d67ea` |
