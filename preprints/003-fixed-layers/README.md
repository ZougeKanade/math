# Three Characterizations of the Divisibility Level for Prime Reweighting on Finitely Many Factor Layers

**[Read the PDF](Manuscript.pdf)** · [Web edition](Manuscript.md) · [LaTeX source](Manuscript.tex) · [中文摘要](摘要.md)

**Author**  ZougeKanade

**Project**  Zouge Mathematics

**AI research contributors**  OpenAI Codex and DeepSeek

**External AI reading of an earlier draft**  Gemini Hydrogen

Preprint · Revision 1 · 6 December 2026 · [Lean supplement v1.2.3](https://github.com/ZougeKanade/math/releases/tag/v1.2.3) · 15 December 2026

**Both main theorems have Lean 4 proofs.** [Read the two statements](lean/Paper003.lean) · [Inspect the verification record](lean/Verification.md) · [Reproduce the checks](lean/README.md). Human peer review remains pending.

[Manuscript](Manuscript.md) · [中文摘要](摘要.md) · [Evidence and scope](Evidence.md)

Fix an even target $N$. Suppose we assign weight zero to every prime $p$ for which $N-p$ is prime. Can nonnegative adjustments elsewhere conceal this deletion from counts of primes satisfying $d\mid N-p$? Each count may be restricted to an interval and to a residue class of small modulus. We sum the worst absolute changes over $d\le N^\theta$.

Only a fixed number of layers can be adjusted. Layer $j$ consists of complements with $j$ prime factors counted with multiplicity. Above the last adjustable layer the original unit weight is mandatory. We ask for a uniform weight bound and for errors smaller than any prescribed inverse power of a logarithm relative to the target scale, outside a correspondingly small exceptional set of even targets.

The manuscript identifies the supremum of the admissible levels in three settings. The first uses actual primes. The second imposes vanishing conditions on projections of measures on simplices. The third is a family of finite rational linear programs.

## Reading the argument

* For necessity, follow the passage from arbitrary bounded weights on the primes to signed measures supported away from the faces. The treatment of small prime factors comes before the removal of repeated factors.
* To compare the continuous and discrete problems, track the reference masses under multinomial sampling and Dirichlet smoothing. The lower bound on the signed density is what ensures nonnegative final weights.
* For sufficiency, track the loss in the exponent, the size of the grid as the target grows, and the transfer from small projected densities to errors on ordinary divisibility classes.

The three descriptions need only agree on the supremum. A single finite program generally does not decide feasibility at the endpoint. All changed weights are part of a test of what these statistics can detect. They cannot supply a counterexample involving unchanged primes.

## Reproduction

The [Lean guide](lean/README.md) covers the formal proofs and their external dependencies. To check the separate grid example, run the command below from this directory with Python 3.12 and assertions enabled. The [evidence record](Evidence.md) gives the expected values. [SHA256SUMS](SHA256SUMS) identifies the files in this edition using LF line endings.

~~~sh
python -B certificates/grid.py
~~~

## Suggested citation

ZougeKanade. *Three Characterizations of the Divisibility Level for Prime Reweighting on Finitely Many Factor Layers*. Zouge Mathematics, preprint 003, revision 1, 6 December 2026. [Lean supplement and updated verification notes, v1.2.3](https://github.com/ZougeKanade/math/releases/tag/v1.2.3), 15 December 2026.

For corrections, cite the equation, file and revision. See [contributions](../../ATTRIBUTION.md), [licenses](../../LICENSE.md) and the [catalogue](../../CONTENTS.md).

## Typeset edition

The mathematical revision remains 1. Compile the self-contained source with `tectonic Manuscript.tex` or run XeLaTeX until the contents and bookmarks stabilize. The distribution PDF was built with Tectonic 0.17.0.

The web edition uses vector images for displayed mathematics. The image descriptions contain the original TeX. For copying or searching equations, use the [paper source](Manuscript.tex) or the [display source](displays.tex), which includes the Chinese summary formulas at the end. To rebuild the images, compile `displays.tex` and run `python render.py` here with PyMuPDF and Pillow installed. Rendering versions can change binary hashes. Check the distributed files against [SHA256SUMS](SHA256SUMS) before rebuilding.
