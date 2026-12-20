# Proof scope and checks · Part VI

**Conditional preprint** · 21 December 2026 · [Paper](Manuscript.md) · [PDF](Manuscript.pdf) · [Source](Manuscript.tex) · [中文摘要](摘要.md)

Suggested citation — ZougeKanade. *Local rank growth and reciprocal subsums near one*. Zouge Mathematics 001, Part VI, [v1.2.4](https://github.com/ZougeKanade/math/releases/tag/v1.2.4), Theorem 1.1 (conditional).

## What follows from the hypotheses

For each fixed $`0<\gamma<364250000/687912301`$, Theorem 1.1 gives a reciprocal subsum in $`(1-\exp(-c_\gamma K^\gamma),1]`$ under the inputs listed there. The list has total reciprocal mass greater than $`K>1`$ and repetitions are allowed. In particular, $`\gamma=1059/2000=0.5295`$ is an admissible conditional choice. The constant may depend on the exponent. Neither the right endpoint nor the linear exponent follows from this argument. For the earlier bounds and their separate assumptions, see [Part IV](https://github.com/ZougeKanade/math/blob/v1.2.2/preprints/001-reciprocal-subsums/companions/Part-IV/Manuscript.md).

| Location in the PDF | Scope and outstanding checks |
|---|---|
| §1 and Appendix B, pp. 30–34 | Inputs 1.2 and 1.4 are kept explicit. Appendix B gives arguments for them. Independent checking of the mixed term, the two lattice changes and the exceptional primes in B.1 would be valuable. The bound concerns the radical. |
| Theorem 2.1, p. 3 | For the common-label tables in (2.1) with $`r=1`$ and $`7/4<a<2`$, the column bound is $`x^{11/2-2a+o(1)}`$. It uses the algebraic inputs, the dual rounding estimate in Part IV (19) and [Chen–Yuan, Theorem 1.2](https://arxiv.org/pdf/2611.28474v1#page=6). It is independent of the three §4 hypotheses. |
| §3 and Appendix A | Proposition 3.1 is a real-variable assertion. The two examples limit the information obtained from one centre. They give no avoiding lists of integers and leave simultaneous recovery across centres open. |
| Input 4.1, p. 16 | The reduction from an avoiding list to a table at the modified cutoffs, including the rank test on the full pool, is assumed. |
| Input 4.2, p. 17 | The earlier real rank tests must hold at the new widths, including the auxiliary width. |
| Input 4.4, p. 19 | Row 0 must be excluded. On rows 1–6 the very same surviving columns must satisfy the preparation and the initial fourth-moment estimate. Separate estimates on different sets do not suffice. |
| `5–6 | The descent uses these inputs. At the excluded endpoint three strict inequalities lose their margins. The numerical tests alone cannot prove an input. |

## Reproducing the checks

From this directory, use Python 3.10 or later with assertions enabled and Tectonic with its standard LaTeX resources.

```sh
python -I -B -X utf8 parameters.py --all
python -I -B -X utf8 independent.py
tectonic Manuscript.tex
```

[parameters.py](parameters.py) evaluates 3,136 rational comparisons per run at three values of $`\sigma`$, including the excluded endpoint. At $`\gamma=0.5295`$ the minima of $`P+c-\rho`$ and $`2P-c`$ are both $`873241/65658000000`$. The minimum of $`3P-\rho`$ is twice that. All three vanish at the endpoint.

[independent.py](independent.py) implements selected formulas separately. It tests ten parameter slices with 25 row evaluations per slice, including repeated boundary evaluations, then checks the growth obstruction just beyond the endpoint. It covers a subset of the first script's tests. The published web edition uses the PDF's labels and equation numbers. Use the PDF or LaTeX source for line breaks and long displays.

## Sources, authorship and review

This paper continues [Part IV](https://github.com/ZougeKanade/math/blob/v1.2.2/preprints/001-reciprocal-subsums/companions/Part-IV/Manuscript.md) and the [block-projection and sampling note](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10217#discussioncomment-20361568). We thank How-Tze for [temporary deletion and varying widths](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10217#discussioncomment-20362391) and [local reconstruction and two contractions](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10217#discussioncomment-20363018). We use those ideas without assuming either proposed exponent or implying endorsement.

ZougeKanade is the sole named author and directed the project. AI agents in OpenAI Codex performed substantial research, mathematical derivation, programming, internal checks, writing and typesetting. MiniMax M4 read an earlier draft in two stages and ran the supplied scripts. This was one model's review. The revision expanded Appendix B.1, specified the lattice inputs and clarified the angular count and numerical checks. The revised version has no claim of external certification, human peer review or Lean verification.

Please send corrections or ideas to the [original discussion](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10217), giving the version and statement number.
