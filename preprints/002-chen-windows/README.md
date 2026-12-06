# A roughness exponent of 0.27 in Chen’s theorem for fixed proportional intervals

**[Read the PDF](Manuscript.pdf)** · [Web edition](Manuscript.md) · [LaTeX source](Manuscript.tex) · [中文摘要](摘要.md)

**Author**  ZougeKanade

**Project**  Zouge Mathematics

**AI research contributor**  OpenAI Codex

**External AI reading of an earlier draft**  Gemini Hydrogen

Preprint · Revision 1 · 6 December 2026 · Paper proof with Python checks. Full Lean verification is pending. No human peer review has been reported.

[Manuscript](Manuscript.md) · [中文摘要](摘要.md) · [Evidence and scope](Evidence.md)

Let $N$ be even. How often can one choose a prime $p$ so that the complementary summand $m=N-p$ lies in a fixed interval inside $(0,N)$ and is either prime or a product of two distinct primes, with no prime factor at most $N^{0.27}$?

The manuscript gives a positive lower bound of the expected order for each sufficiently large even target. It gives larger lower bounds at two smaller exponents. We count $p$ once. We use the full binary singular series, including the leading factor two. At an even integer with no Goldbach representation, all the pairs counted by this result would have a semiprime complement. This leaves the binary Goldbach problem open.

## Reading the argument

The positive contribution comes from sieving the complement at the fourth root. Its factorization can then have at most three prime factors. To estimate the unwanted part, fix the factorization pattern and sieve the reflected integer for primality. Near the final cutoff, the difference between the two estimates is small. This makes it useful to check both the admissibility of each sieve level and the direction of each numerical bound.

The [evidence record](Evidence.md) separates this argument into claims that can be checked independently. The appendix on [small moduli](SmallModuli.md) treats uniformity in the roughness cutoff. The [two-variable](FreeVariables.md) and [positive-shift](MovingShift.md) appendices derive the distribution estimates used in the paper from other inputs. For shifts comparable to the main parameter, see the [alternative spectral argument](ComparableShift.md).

## Reproduction

Run from this directory with the Python 3.12 standard library, assertions enabled. The [evidence record](Evidence.md) gives expected values and explains which claims the calculations test. [SHA256SUMS](SHA256SUMS) identifies the files in this edition using LF line endings.

~~~sh
python -B certificates/check.py
python -B certificates/table_check.py
~~~

## Suggested citation

ZougeKanade. *A roughness exponent of 0.27 in Chen’s theorem for fixed proportional intervals*. Zouge Mathematics, preprint 002, revision 1, 6 December 2026. [Typeset collection v1.2.0](https://github.com/ZougeKanade/math/releases/tag/v1.2.0).

For corrections, cite the equation, file and revision. See [contributions](../../ATTRIBUTION.md), [licenses](../../LICENSE.md) and the [catalogue](../../CONTENTS.md).

## Typeset edition

The mathematical revision remains 1. The PDF includes the four supplements after the main references. Compile the self-contained source with `tectonic Manuscript.tex` or run XeLaTeX until the contents and bookmarks stabilize. The distribution PDF was built with Tectonic 0.17.0.

The web edition uses vector images for displayed mathematics. The image descriptions contain the original TeX. For copying or searching equations, use the [paper source](Manuscript.tex) or the [display source](displays.tex), which includes the Chinese summary formulas at the end. To rebuild the images, compile `displays.tex` and run `python render.py` here with PyMuPDF and Pillow installed. Rendering versions can change binary hashes. Check the distributed files against [SHA256SUMS](SHA256SUMS) before rebuilding.
