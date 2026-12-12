# Parts IV and V · Review and revision record

13 December 2026 · ZougeKanade · [Release](https://github.com/ZougeKanade/math/releases/tag/v1.2.2) · [Reading guide](README.md)

## What was reviewed

Gemini Hydrogen returned one combined report describing a two-stage AI review of earlier drafts of both manuscripts. We prepared a first packet containing the problem, the unsigned manuscripts and the mathematical inputs. A second packet preserved those files and added the history of the arguments, source comparisons, internal checks and arithmetic tests. We have no separate first-stage report with which to verify the independence of the readings. The combined report identified no error invalidating the main conclusions. The external AI treated the cited lattice results as inputs. It did not independently prove those results. The signed papers incorporate subsequent editorial changes.

| Paper | SHA-256 of the earlier TeX submitted for review |
|---|---|
| IV | `6b7f6885a0078cd8441f69ad4a0a1f0cd37e50ca04152abeb039e82098c2fcf0` |
| V | `ca63e62a4798961fd6521398dfda0d37c70fbd5c55bdf9749dedfff84c547cb5` |

[Checksums of the released files](SHA256SUMS) identify the public versions. The earlier packets and the private report are not included.

## Part IV · Two exponent ranges

- Theorem 1 uses orthogonal direct sums. Its proof uses the lattice estimates cited from Reis and Rothvoss. It does not use the tensor product theorem of Chen and Yuan.
- Theorem 2 additionally invokes [Chen and Yuan, v1, Theorem 1.2](https://arxiv.org/pdf/2611.28474v1#page=6). The comparison also involves tensor products of two different lattices. Both ranges exclude their upper endpoints.
- Section 1 explains the covering-radius inference by recentering at an interior point. Section 5.5 gives the first-order Taylor subtraction and the prime-square divisibility. Section 8.5 checks eleven parameter margins. Those calculations verify particular numerical inequalities, leaving the mathematical steps to be checked from the proof.

[Part IV](Part-IV/Manuscript.md) · [Evidence](Part-IV/Evidence.md)

## Part V · Two different targets

One passage in the external report conflated the target used to count small sums with the target used to approximate one. We checked the distinction against the submitted text. The two arguments in the proof of Corollary 3 have different hypotheses.

1. To count occupied cells, Section 2.1 uses a grid of small targets. The resulting rows satisfy both the total mass restriction and the cap on each coordinate. Extending by zero preserves the two restrictions. This proves [Part III, (7.6)](https://github.com/ZougeKanade/math/blob/v1.2.1/preprints/001-reciprocal-subsums/companions/Part-III/Manuscript.tex#L1441-L1468).
2. To approach one, Corollary 3 uses a target just below one and assumes enough copies of each reciprocal. This construction does not furnish rows of small total mass.

The sample is drawn without replacement, conditionally on the history. The size requirements concern both the number of distinct primes and the smallest prime. A successful sample works simultaneously on its specified consecutive blocks.

[Part V](Part-V/Manuscript.md) · [Evidence](Part-V/Evidence.md)

## How to check the numerical margins

From the `companions` directory run the following commands with Python 3.10 or later. Both scripts use only the standard library.

```sh
python -I -B Part-IV/check_margins.py Part-IV/Manuscript.tex
python -I -B Part-V/check_short_samples.py Part-V/Manuscript.tex
```

Both scripts check the SHA-256 of the supplied LaTeX file. The [Part IV script](Part-IV/check_margins.py) recomputes the 55 table entries and 11 slopes and compares them with the text. The [Part V script](Part-V/check_short_samples.py) checks 102 strict comparisons and 19 identities using rational arithmetic. These tests do not establish the arguments that reduce the theorems to these inequalities.

## Attribution and limits

Both papers discuss the precedent for matrix scaling and the random-sign fourth moment in [Lakhani and Mukhopadhyay, revision 1, Section 3.1](https://eccc.weizmann.ac.il/report/2026/185/revision/1/download/#page=12). The papers give the mixed inner product argument for conditionally unbiased rounding. They also describe the coupling method drawn from [Letwin, Reis and Rothvoss, v2, Section 4.3](https://arxiv.org/pdf/2610.29238v2#page=17). We make no claim of priority for the individual steps.

Both papers remain preprints. Neither has undergone human peer review or Lean verification. The earlier [Lean snapshot](../lean/Verification.md) concerns Part I only. The linear exponent in [Erdős problem 312](https://www.erdosproblems.com/312) remains open.
