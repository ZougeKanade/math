# Approximating One by Reciprocal Subsums and a Reduction to Primes

[Part II · A sharper reduction](companions/Part-II/Manuscript.pdf) · [Part III · Approximation and separation](companions/Part-III/Manuscript.pdf) · [Companion files and scope](companions/README.md) · [中文研究说明](companions/研究说明.md)

[Part IV · A power improvement](companions/Part-IV/Manuscript.pdf) · [Part V · Short samples](companions/Part-V/Manuscript.pdf) · [Review and scope](companions/Review-IV-V.md) · [Continue the discussion](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10217)

[Part VI · Local rank growth (conditional)](companions/Part-VI/Manuscript.pdf) · [Hypotheses and numerical checks](companions/Part-VI/Evidence.md) · [中文摘要](companions/Part-VI/摘要.md)

[Part VII · Mixed ranks and square projections (conditional)](companions/Part-VII/Manuscript.pdf) · [Hypotheses and numerical checks](companions/Part-VII/Evidence.md) · [中文摘要](companions/Part-VII/摘要.md)

The citation, mathematical results and Lean evidence below refer to Part I. See the separate Lean supplements for [Part II](companions/Part-II/lean/README.md) and [Part III](companions/Part-III/lean/README.md) and their [verification record](companions/Verification.md).

**Author**  ZougeKanade

**Project**  Zouge Mathematics (project name only, no institutional affiliation implied)

**AI research contributors**  OpenAI Codex

**External AI reading of earlier material**  DeepSeek

Working manuscript · Revision 6 · 5 December 2026

[Human and AI contributions](Manuscript.md#human-and-ai-contributions) · [Configuration and review limits](Evidence.md)

## Suggested citation

ZougeKanade. *Approximating One by Reciprocal Subsums and a Reduction to Primes*. Zouge Mathematics, working manuscript, revision 6, 5 December 2026. Accompanying Lean sources, v1.

[PDF](Manuscript.pdf) · [Web manuscript](Manuscript.md) · [LaTeX](Manuscript.tex) · [Chinese summary](摘要.md) · [Claims and evidence](Evidence.md)

A improves the general deficit exponent in Korsky v2, Theorem 1, by a factor of order √(log K). B gives an exact restricted prime criterion and a sequence criterion for failure. The conjecture fails exactly when restricted families avoid the target interval along a sequence with both x and M/x tending to infinity. Whether such a sequence exists remains open. Problem 312 remains open. The paper identifies the methods borrowed and the arguments supplied here. The comparison establishes no claim of priority.

## Building the paper

Run the following in this directory with Tectonic 0.17 (XeTeX). The first run may download TeX packages. The source needs no figures, bibliography database or Lean installation.

~~~sh
tectonic Manuscript.tex
~~~

This writes Manuscript.pdf. The supplied PDF has clickable references and no chapter bookmarks. With a full TeX Live installation, XeLaTeX is an alternative (run twice). The PDF and web manuscript present revision 6 with the same equation numbers. Keep both sources in sync when editing.

## Reading and reproduction

Start with §1, then compare [the statements](lean/P312/Manuscript.lean) and [the verification record](lean/Verification.md). The frozen project refers to v4 by design. Revision 6 adds authorship and contribution details to v5. Both preserve the v4 statements and proofs. Earlier checks do not certify this editorial revision. AI assistance and review limits are described in the paper. Human peer review and reproduction on another machine remain outstanding.

Follow [the setup instructions](lean/README.md) for Python 3.11+, Git, Lean 4.36.0 and the pinned, built dependencies. Preserve LF and use a fresh output directory. From the lean directory, substitute your local paths and run

```sh
python verify.py --bin /path/to/toolchain/bin --packages /path/to/.lake/packages --out check-one --replay
```

Original text is available under CC BY 4.0 and original code under Apache 2.0. See the [repository licenses](../../LICENSE.md) and [upstream notices](lean/P312/NOTICE.md).
