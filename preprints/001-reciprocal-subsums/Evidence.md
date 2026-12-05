# Reading the statements against the evidence

**Author**  ZougeKanade · **Project**  Zouge Mathematics (project identifier only)

**AI research contributors**  OpenAI Codex. The internal mathematical review assignment records a GPT-6.2 Astra configuration. GPT-6.2 Sol is listed in the scholarly communication role guide. Neither source identifies the model actually served on each request. DeepSeek read earlier material in a separate external review.

Revision 6 updates attribution. For citation use the sole author shown above and the wording in the [suggested citation](README.md#suggested-citation). See [Human and AI Contributions](Manuscript.md#human-and-ai-contributions).

[Paper](Manuscript.md) · [Reproduction](README.md)

## What to check

Read the namespace P312 in [Manuscript](lean/P312/Manuscript.lean) alongside §1. Constants are uniform. Equality at one counts as success. The lower endpoint of the target interval is excluded.

| Claim | Entry point | What it gives |
|---|---|---|
| A | theoremA | Strict deficit bound for every K > 1 |
| B | theoremB | Exponential ↔ PrimeEstimate, including sufficiency for arbitrary inputs |
| Failure | theoremB_failure, frozen_failure | Negation ↔ existence of a single escaping sequence, also for the indexed problem |
| Intermediate estimates | common_interval, composite_bound in [Results](lean/P312/Results.lean) | Interval control and the composite contribution |

In Results, compare general_positive and general_indexed, then reduction_positive, reduction and reduction_with_length. The indexed convention gives zero reciprocal weight to zero. See [Index](lean/P312/Index.lean), [Positive](lean/P312/Positive.lean) and [Basic](lean/P312/Basic.lean) for conventions and translations. Follow Results back through [Assembly](lean/P312/Assembly.lean) to see how the estimates are discharged. Failure is equivalent to the existence of restricted families avoiding the target interval at each scale, with both x and M/x tending to infinity. No such sequence is constructed.

## Where proofs diverge

The modules below share the directory of [Results](lean/P312/Results.lean).

* In §2 the paper removes a feasible submultiset of maximum reciprocal mass. [Compression](lean/P312/Compression.lean) removes one of maximum cardinality. In either case no further term can be added while keeping the sum at most one. This gives the denominator cutoff for the remainder. [Inversion](lean/P312/Inversion.lean) converts mass bounds into approximation statements.
* [Fourier](lean/P312/Fourier.lean) uses a triangular weight on a finite frequency band and a midpoint phase. The paper uses a triangular deficit test and Gaussian estimates. [Cover](lean/P312/Cover.lean) derives the common interval from the Fourier criterion.
* For the composite estimate, [Rough](lean/P312/Rough.lean) and [RoughCount](lean/P312/RoughCount.lean) use elementary product counting and harmonic bounds. [FactorTail](lean/P312/FactorTail.lean) controls large prime factors by their first moment, counting repetitions. These arguments replace sieve and Euler product estimates in the paper. [GroupFront](lean/P312/GroupFront.lean) combines groups with equal ratios so the interval cost is paid once per ratio. [RowSum](lean/P312/RowSum.lean) sums the row bounds.
* In the residue dimension estimate, [Dimension](lean/P312/Dimension.lean) uses fourth moments in place of the paper’s Hoeffding bound.

## What was checked

The v1 [record](lean/Verification.md) refers to v4. The paper’s §1 targets and §§2–6 proofs carry over unchanged. The indexed frozen definition was also compared by definitional equality. The formal statements cover every K > 1. Only the optional extension to 0 < K ≤ 1 lies outside that parameter range. The endpoint checks do not certify historical attribution or every intermediate paper argument.

A separate AI verifier rebuilt on the same Windows x86-64 machine with fresh outputs. All 59 input digests matched [the manifest](lean/SHA256SUMS). Both builds covered 56 modules without errors or warnings. The [15 selected queries](lean/P312/Audit.lean) report only propext, Classical.choice and Quot.sound in [the transcript](lean/audit-output.txt). Twelve further axiom checks in a separate test file returned the same three axioms. That file is outside this distribution. Replay covered all 56 modules relative to imports with the same Lean kernel. The toolchain and imported dependency binaries remain trusted. No alternative kernel or second machine was tested.

Lean commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 and mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 are the reproduction anchors. See the [dependency lock](lean/lake-manifest.json).

One external DeepSeek AI review of earlier material had two stages, first reading the mathematical material and then comparing contextual records. The available first-stage report is an edited account. The stages share a review history. They supply neither a new Lean run nor a full independent comparison with Korsky v2. No human peer review, priority determination or platform ruling is claimed.
