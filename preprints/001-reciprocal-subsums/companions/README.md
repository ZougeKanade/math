# Erdős problem 312 · Companion papers II–VIIIII

**ZougeKanade · Zouge Mathematics**

[Release v1.2.2](https://github.com/ZougeKanade/math/releases/tag/v1.2.2) · [Reviews of Parts IV–V](Review-IV-V.md) · [中文研究说明](研究说明.md) · [Revisions to Parts II–III](Changes.md)

[Part I, revision 6](https://github.com/ZougeKanade/math/tree/v1.0.0/preprints/001-reciprocal-subsums) gives the general approximation bound and a reduction to prime denominators. Its proof archive and formal evidence remain associated with that version.

## Part II · A Sharper Reduction of Erdős Problem 312 to Prime Denominators

A linear mass bound for a prime tail narrows the interval left by Part I, Theorem B. The reduction works in both directions and preserves failure witnesses whose mass divided by the scale tends to infinity. A separate theorem treats a fixed number of iterations on a range of cutoffs.

[Paper](Part-II/Manuscript.md) · [PDF](Part-II/Manuscript.pdf) · [Source](Part-II/Manuscript.tex) · [中文摘要](Part-II/摘要.md) · [Proof scope](Part-II/Evidence.md) · [Lean](Part-II/lean/README.md)

## Part III · Robust Approximation and Separation of Reciprocal Subsums over Primes

One ordering works simultaneously for a range of prefix lengths, every allowed deletion set and every target in a compact interval. The paper also gives a uniform concentration bound, a separated product of arithmetic progressions and a simultaneous guarantee on small subsets of coordinates with consecutive coefficients. Section 7 posed the counting problem (7.6). Part V gives a proof under the original coordinate restriction.

[Paper](Part-III/Manuscript.md) · [PDF](Part-III/Manuscript.pdf) · [Source](Part-III/Manuscript.tex) · [中文摘要](Part-III/摘要.md) · [Proof scope](Part-III/Evidence.md) · [Lean](Part-III/lean/README.md)

## Part IV · A Power Improvement for Reciprocal Subsums Approaching One from Below

If the reciprocals of a finite list have sum greater than $`K>1`$, Theorem 1 gives a subsum in $`(1-\exp(-cK^{19/37}),1]`$. It applies to arbitrary lists with repetitions. Theorem 2 obtains $`15/29`$ using an extra result of Chen and Yuan. Each theorem states an open range of exponents.

[Paper](Part-IV/Manuscript.md) · [PDF](Part-IV/Manuscript.pdf) · [Source](Part-IV/Manuscript.tex) · [中文摘要](Part-IV/摘要.md) · [Proof scope](Part-IV/Evidence.md)

## Part V · Covering and separation for short samples of prime reciprocals

For every eligible pool of primes, a single successful sample supports simultaneous rounding on all the specified consecutive blocks. The integer vector can depend on the target. Corollary 3 proves the lower bound posed in [Part III, (7.6)](https://github.com/ZougeKanade/math/blob/v1.2.1/preprints/001-reciprocal-subsums/companions/Part-III/Manuscript.tex#L1441-L1468). It counts sums of small total mass. Approximating one with actual copies requires an additional multiplicity assumption.

[Paper](Part-V/Manuscript.md) · [PDF](Part-V/Manuscript.pdf) · [Source](Part-V/Manuscript.tex) · [中文摘要](Part-V/摘要.md) · [Proof scope](Part-V/Evidence.md)

## Part VI · Local rank growth and reciprocal subsums near one

Theorem 1.1 gives a **conditional** exponent of $`0.5295`$. Inputs 4.1, 4.2 and 4.4 remain hypotheses at the new parameters. Theorem 2.1 treats high-dimensional common-label tables under separate algebraic and lattice inputs. Appendix A examines the limits of reconstruction at one centre.

[Paper](Part-VI/Manuscript.md) · [PDF](Part-VI/Manuscript.pdf) · [Source](Part-VI/Manuscript.tex) · [中文摘要](Part-VI/摘要.md) · [Proof scope and checks](Part-VI/Evidence.md) · [Release v1.2.4](https://github.com/ZougeKanade/math/releases/tag/v1.2.4)

## Part VII · Mixed ranks and square projections for reciprocal subsums

Theorem 1.1 gives a **conditional** exponent of $`65/118`$ for general reciprocal lists. The hypotheses differ from Part VI. A mixed rank bound transfers to estimates for the original square projections. The reduction to compatible arithmetic data is open.

[Paper](Part-VII/Manuscript.md) · [PDF](Part-VII/Manuscript.pdf) · [Source](Part-VII/Manuscript.tex) · [中文摘要](Part-VII/摘要.md) · [Proof scope and checks](Part-VII/Evidence.md) · [Release v1.3.1](https://github.com/ZougeKanade/math/releases/tag/v1.3.1)

## What remains open

The full conjecture asks for a linear exponent in the total mass. Parts I–II reduce it to a uniform linear mass bound for avoiding families of prime reciprocals. Part IV still gives a superlinear mass bound. Part V needs enough distinct primes of sufficient size. Large mass by itself does not give the needed sample.

We welcome independent checks and further results from individuals and teams in [our discussion of problem 312](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10217). Please give the part, theorem or step and [release](https://github.com/ZougeKanade/math/releases) that your work builds on. See [citation and reuse](../../../LICENSE.md).

Each companion has its own bibliography and local numbering. Compile its source with `tectonic Manuscript.tex`. The [Lean supplements](Verification.md) cover the main results of Parts II and III. The geometric input to Part III, Proposition 7.1 remains to be formalized. Parts IV and V have paper proofs. Human peer review remains outstanding for all six companion papers. See the [original verification record for Part I](../lean/Verification.md).
