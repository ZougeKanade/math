# Proof scope and verification record · Part II

**Revised draft · 12 December 2026** · [Paper](Manuscript.md) · [PDF](Manuscript.pdf) · [Source](Manuscript.tex) · [中文摘要](摘要.md)

**Lean supplement · 17 December 2026.** The [Lean proofs](lean/README.md) cover all three statements below, including the failure-sequence equivalence in Corollary 1.2. See the [verification record](../Verification.md). References in the paper to the status of formalization describe the 12 December draft.

The table maps the paper proofs to their precise scope. The earlier [001 release](https://github.com/ZougeKanade/math/tree/v1.0.0/preprints/001-reciprocal-subsums) documents its own verification scope.

| Statement | Where to check the proof | Scope |
|---|---|---|
| Theorem 1.1 | Sections 2–5 construct and shrink an integer table. Section 6 controls the growing number of iterations. | The bound concerns the mass of the prime tail. The cutoff applies to the logarithm of the prime and includes equality. Composite entries in the input contribute nothing to this sum. |
| Corollary 1.2 | Section 1 combines Theorem 1.1 with Theorem B of 001, revision 6. | The reduction preserves avoidance and removes at most a constant times the scale parameter in mass. The same bound permits passage to a sequence witnessing failure. The bound on the remaining interval is open. |
| Theorem 1.3 | Section 7 uses the table argument with a fixed iteration count. | The constants and the starting threshold may depend on the count. The upper endpoint is included. Substituting a growing count in this statement alone would lose uniformity. |

## Scope of the revision

The draft already cited [Neutron-ICEY's discussion](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9104). Section 1.1 compares the range of cutoffs, the scale of the remainder and the hypotheses on the compressed family. The separate claim there about composite denominators plays no role in the proof.

The argument in Section 5 applies the induction hypothesis to every eligible table after restriction. Section 6 compares the two losses with their respective budgets uniformly in the iteration level. Section 7 fixes the iteration count and gives a choice of constants in the required order. No numerical starting point is supplied. The absence of a quoted number does not establish ineffectivity.

The remaining question is a linear bound on the restricted range of primes in Corollary 1.2. The paper gives neither a proof of that bound nor a counterexample to Erdős problem 312.

## What was checked

An external AI system reviewed the previous draft in two stages. It first saw the unsigned mathematical text and supporting material from Part I. It then received the attributed source, selected earlier arguments, internal comments and literature comparisons. One combined report was returned. The original drafting team rechecked the disputed points and prepared this revision. The report concerns the earlier draft. Human peer review remains outstanding.

The [revision record](../Changes.md) describes the changes. This file records document checks separately from the mathematical review.

| Item | Result |
|---|---|
| LaTeX | Tectonic 0.17.0, cached packages, embedded bibliography |
| PDF | 13 pages, all fonts embedded, layout inspected page by page |
| Cross-references | 47 labels and 8 bibliography entries, no unresolved references |
| Web version | 548 inline and 65 displayed expressions parsed with KaTeX 0.18.10 locally |

To recreate the PDF, run `tectonic Manuscript.tex` in this directory with the required TeX packages available. For a discrepancy in mathematical notation, refer to the source and the numbered statement or equation.

| Version | SHA-256 of the LaTeX source |
|---|---|
| Draft reviewed by the external AI, attributed copy | `517a735d05f699aac447cc0d47e07c5635eb8528362773e7bdc472e59ce62255` |
| Revised draft | `ba3ab2a77d9803fe1a2578a48bd2a26b578022bb42d1c16013ce2e1fcb0ca222` |
