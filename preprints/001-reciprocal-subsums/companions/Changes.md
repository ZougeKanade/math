# Revision record · 12 December 2026

The two papers circulated together for an external AI reading in two stages. A single report covered both. It lists DeepSeek Harness as the environment and `google/gemini-4-hydrogen-default` as the model configuration. The serving model was not independently verified. The drafting team checked the points below against the circulated LaTeX sources. The original statements of the main theorems have been retained. The revised manuscripts have not undergone human peer review.

## Part II · A Sharper Reduction of Erdős Problem 312 to Prime Denominators

- **Section 1.1.** The earlier draft already cited [Neutron-ICEY's public estimates](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9104). The revision makes the comparison at the cutoff of Theorem 1.1 explicit. A larger upper bound there gives no lower bound for the actual tail.
- **Sections 5–6.** The induction now spells out why the lower bound applies after columns are deleted. The two costs of the growing iteration are each compared with the corresponding allowance, uniformly in the level.
- **Section 7.** The choices of constants for a fixed iteration count are given in order. This part allows constants depending on the count. The theorem with a growing count has its own argument.
- **Scope.** We give no numerical starting point. The report suggested a possible dependence on an ineffective estimate. The cited proof steps did not support that attribution.

[Paper](Part-II/Manuscript.md) · [Verification record](Part-II/Evidence.md)

## Part III · Robust Approximation and Separation of Reciprocal Subsums over Primes

- **Section 1.** The comparison identifies the role of arbitrary primes, a single ordering, deletion tolerance and a one-sided error bound. The earlier draft already discussed signed sums in work by Bettin, Molteni and Sanna, by Gambini, Tonon and Zaccagnini, and by Klurman, Munsch and Sun. The introduction distinguishes the growth rate of the number of sums from the proportion of coordinates on which all consecutive choices work simultaneously.
- **Proposition 7.1.** The paper now names two sets of signed sums. Both have a total mass bound. Only the smaller set has a bound on each coordinate. Removing this latter bound uses the extra upper cutoff on the primes. When the proof records exceptional coordinates, it keeps the original set of primes and puts zeros in those positions.
- **Section 7.1.** The review raised an objection about the cost of discarding large primes. Both (7.4) at zero translation and the proposed (7.6) concern the smaller set. Their comparison requires no such discard. We spell out how to count primes with high multiplicity using the proof in Part I and how to bound the mass in each remaining group.
- **Open step.** The uniform lower bound (7.6) is unproved. A lower bound for the larger set alone would not give the required comparison. The conditional consequence has therefore been kept explicitly conditional.

[Paper](Part-III/Manuscript.md) · [Verification record](Part-III/Evidence.md)

## Earlier version and formal evidence

The [first paper and its Lean snapshot](https://github.com/ZougeKanade/math/tree/v1.0.0/preprints/001-reciprocal-subsums) remain unchanged. The 12 December manuscripts predate the [Lean supplements](Verification.md). The external report assessed the preceding drafts. It supplies no priority certification or proof of the original problem.
