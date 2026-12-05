# Reciprocal subsums near one

Lean 4 formalization of two partial results for [Erdős problem 312](https://www.erdosproblems.com/312). **The original conjecture remains open in this work. This AI-assisted work has not undergone external peer review.** The proofs were developed in Codex. Compilation and kernel checks concern the mathematical statements below. They do not establish priority.

## Statements

For a finite multiset of positive integers, let $M$ be its sum of reciprocals. Let $\epsilon$ be one minus the largest subsum at most one. Each occurrence can be used at most once.

* [Theorem A](P312/Manuscript.lean) gives an absolute $c>0$. For every real $K>1$, if $M>K$, then $0\le\epsilon<\exp(-c\sqrt K\log K)$.
* [Theorem B](P312/Manuscript.lean) characterizes the analogous assertion with exponent $cK$. It is equivalent to the existence of $C,X>0$ such that for every real $x\ge X$, the following families have $M\le Cx$. They avoid all subsums in $(1-e^{-x},1]$. Every denominator is a prime $x\log x<p<e^{\sqrt x}$, with multiplicity $m_p$ satisfying $(\log x)/x<m_p/p<1$.
* Failure of the exponential estimate is equivalent to a sequence of these avoiding families along which both $x$ and $M/x$ tend to infinity. Existence of such a sequence is unresolved.

| Lean declaration | Meaning |
| --- | --- |
| `P312.theoremA` | Strict deficit bound, positive denominators |
| `P312.theoremB` | Equivalence with a positive threshold |
| `P312.theoremB_failure` | Escaping sequence equivalence |
| `P312.general_indexed` | Indexed bound, any length, zero reciprocals allowed |
| `P312.reduction` | Equivalence for the frozen indexed problem with a length threshold |
| `P312.frozen_failure` | Negation for that same problem |
| `P312.reduction_with_length` | Positive denominators with a length threshold |

See [the definitions](P312/Basic.lean), [indexed equivalences](P312/Index.lean), [positive padding](P312/Positive.lean), [unconditional assembly](P312/Results.lean) and [the audit commands](P312/Audit.lean). The unrestricted real threshold in `LinearBound` can always be increased to a positive one.

## Proof guide

Compression and the Fourier approach build on [Korsky, version 2](https://arxiv.org/pdf/2607.04157v2). The formal proof derives the estimates it needs. No theorem from the preprint is postulated.

1. [Compression](P312/Compression.lean) removes a feasible submultiset of maximum cardinality, then merges equal denominators. All resulting subsums lift. [Inversion](P312/Inversion.lean) transfers uniform bounds on avoiding mass to strict approximation guarantees.
2. [Fourier](P312/Fourier.lean) uses a triangular weight on a finite frequency interval, centred in phase at the midpoint of the forbidden interval. This replaces the manuscript's Gaussian comparison. [Cover](P312/Cover.lean) obtains one common interval of multiples. [Light](P312/Light.lean) sums the low-multiplicity prime classes.
3. [GroupFront](P312/GroupFront.lean) pays the additive cost once per ratio. [Small](P312/Small.lean), [Large](P312/Large.lean), [Divisor](P312/Divisor.lean) and [RowSum](P312/RowSum.lean) bound the composite part of the compressed family. The proof uses an injective harmonic estimate and a first moment counting prime factors with repetitions. See [Rough](P312/Rough.lean), [RoughCount](P312/RoughCount.lean) and [FactorTail](P312/FactorTail.lean).
4. [MeasureCount](P312/MeasureCount.lean) constructs a finite cover for simultaneous near multiples. [Dimension](P312/Dimension.lean) uses a fourth moment in the no-wrap argument. [Packing](P312/Packing.lean) compares volumes in the sampled span. [Scales](P312/Scales.lean) combines independent blocks with the last layer supplying the remaining mean.
5. [Assembly](P312/Assembly.lean) identifies the inputs explicitly. [Results](P312/Results.lean) supplies every input and [Manuscript](P312/Manuscript.lean) proves the stated deficit and sequence formulations. The formalization verifies the main conclusions using the indicated alternative arguments. It does not certify every line of the exposition, historical comparisons or attribution.

## Reproduction

Use Lean 4.36.0 at commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and the exact dependency revisions in [lake-manifest.json](lake-manifest.json). Mathlib is pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. [SHA256SUMS](SHA256SUMS) covers all 56 Lean modules, the toolchain file, the Lake configuration and the dependency lock. Keep LF line endings.

The direct compiler workflow requires Python 3.11 or later, Git, the installed toolchain and a prebuilt Lake packages directory with the listed Git checkouts. Run from this directory. Substitute the two local paths and choose a new output directory each time.

```text
python verify.py --bin /path/to/toolchain/bin --packages /path/to/.lake/packages --out check-one --replay
```

The script checks input digests, dependency heads and compiler version. It compiles the complete local import graph serially with a fresh output path. It checks the axiom reports for 15 declarations against `propext`, `Classical.choice` and `Quot.sound`. With `--replay` it also runs the Lean distribution's `leanchecker` on each project module relative to its imports. This reuses the dependency cache and the same Lean kernel. Logs are written under the output directory. No network access is needed for this workflow.

A Lake configuration is also provided for a conventional installation. With the pinned dependencies available, the intended target is `lake build P312.Audit`. The recorded local runs use the direct workflow. The local Windows resource guard is optional outside the research workspace.

See [source notices](P312/NOTICE.md). The included Apache license accompanies the identified upstream material.
