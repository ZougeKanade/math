# Sources and adaptations

ZougeKanade is the author of preprint 003. OpenAI Codex assisted with the mathematics, Lean proofs and internal review. DeepSeek performed the main compilation, dependency integration and initial replay. See [project credits](../../../ATTRIBUTION.md) and [licensing terms](../../../LICENSE.md).

## Included sources

The adapted analytic files in [FixedLayers](FixedLayers) carry source notices. The [original notice](NOTICE.upstream) identifies contributions from SaladDay, DFQDZZ and OpenAI and the upstream revisions used. See the [upstream license](LICENSE.upstream) and the [Apache 2.0 license](Apache-2.0.txt). The two bridge files record their own source identifiers.

[ReferenceCount.lean](ReferenceCount.lean) adapts the modulus-one estimates from [BalancedRoughSmallFactorException](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/bc079c289aeb68e72d51cefb41f71dac3a6fd677/lean/Conjectures/Goldbach/BalancedRoughSmallFactorException.lean) and the passage to real dyadic scales from [BalancedInput](FixedLayers/BalancedInput.lean). The adapted argument recovers the explicit one-eighth bound.

## External proof inputs

[verify.py](verify.py) reads 810 source blobs from a local copy of [CGandGameEngineLearner/goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/bc079c289aeb68e72d51cefb41f71dac3a6fd677). Upstream authors retain credit for their work under the applicable terms. The external development includes the [GRH library](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/bc079c289aeb68e72d51cefb41f71dac3a6fd677/lean/Migrated/lsernau/grh-lean/grh_show_term/src), whose Main file credits Levent Alpöge and Claude. The reference to this development describes a dependency of the formal proof. It makes no claim to that work.

* The main external theorem and its imports use commit `bc079c289aeb68e72d51cefb41f71dac3a6fd677`. The original [CentralSieveUpper](PositiveFromRepository.lean) citation is to `7ff1f73a8d6b9089013ddb1ccc56f57ffdef4d96`. Its blob `3ceb43b96b2f3b949b538dc366a1b5487426b517` is identical at both commits.
* To fit the memory limit, the local adaptation of [FitTwistsExist](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/bc079c289aeb68e72d51cefb41f71dac3a6fd677/lean/Migrated/lsernau/grh-lean/grh_show_term/src/New/Congruences/FitTwistsExist.lean) separates the final construction into two intermediate proofs and moves earlier declarations into three predecessor modules. The final theorem keeps its name and statement. The script verifies both the original file hash and all four output hashes. It writes the reconstructed version only to the requested output directory.

The Lean distribution, Mathlib and its dependencies remain subject to their own licenses. Citations carry no implication of endorsement.
