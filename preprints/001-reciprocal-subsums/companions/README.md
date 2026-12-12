# Erdős problem 312 · Two companion papers

**ZougeKanade · Zouge Mathematics**

Revised manuscripts · 12 December 2026 · [中文研究说明](研究说明.md) · [Revision record](Changes.md)

[Part I, revision 6](https://github.com/ZougeKanade/math/tree/v1.0.0/preprints/001-reciprocal-subsums) gives the general approximation bound and a reduction to prime denominators. Its proof archive and formal evidence remain associated with that version.

## Part II · A Sharper Reduction of Erdős Problem 312 to Prime Denominators

A linear mass bound for a prime tail narrows the interval left by Part I, Theorem B. The reduction works in both directions and preserves failure witnesses whose mass divided by the scale tends to infinity. A separate theorem treats a fixed number of iterations on a range of cutoffs.

[Paper](Part-II/Manuscript.md) · [PDF](Part-II/Manuscript.pdf) · [Source](Part-II/Manuscript.tex) · [中文摘要](Part-II/摘要.md) · [Proof scope](Part-II/Evidence.md)

## Part III · Robust Approximation and Separation of Reciprocal Subsums over Primes

One ordering works simultaneously for a range of prefix lengths, every allowed deletion set and every target in a compact interval. The paper also gives a uniform concentration bound, a separated product of arithmetic progressions and a simultaneous guarantee on small subsets of coordinates with consecutive coefficients. Section 7 identifies the missing lower bound for an application to the general approximation problem.

[Paper](Part-III/Manuscript.md) · [PDF](Part-III/Manuscript.pdf) · [Source](Part-III/Manuscript.tex) · [中文摘要](Part-III/摘要.md) · [Proof scope](Part-III/Evidence.md)

## What remains open

Both papers leave the original problem open. The general error guarantee in Part I is unchanged. In Part III, the lower bound (7.6) is a sufficient hypothesis for an intermediate improvement. It has yet to be proved for every eligible set of primes with the individual coordinate cap in force.

An external AI system read the submitted drafts in two stages. The authorship and verification sections describe its role and the subsequent revisions. The papers have no new Lean proofs and have not undergone human peer review.

Each LaTeX source file includes its own bibliography. Compile from its directory with `tectonic Manuscript.tex`. The two papers can be read separately. Their labels and equation numbers are local to each paper.
