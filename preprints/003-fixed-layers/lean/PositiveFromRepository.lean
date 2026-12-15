import FixedLayers.PositiveDensity
import Conjectures.Goldbach.CentralSieveUpper

/-!
# Optional bridge for the positive-proportion result

The required source is CGandGameEngineLearner/goldbach-proofs,
revision 7ff1f73a8d6b9089013ddb1ccc56f57ffdef4d96,
lean/Conjectures/Goldbach/CentralSieveUpper.lean,
blob 3ceb43b96b2f3b949b538dc366a1b5487426b517. The original contribution
is by muxkin (PR #1712), incorporating material from OpenAI,
openai/math, revision 3344da59991ed94f9ba711217b29c1d760badfa6.
The upstream source imports Mathlib. This bridge requires that source
to be built and checked separately.
-/

namespace FixedLayers.Density

theorem sieve_from_repository : SieveUpper :=
  Conjectures.Goldbach.CentralSieveUpper

theorem positive_proportion {K : ℕ} {θ C : ℝ} (hk : 0 < K)
    (hθ : cutoff (Continuum K) < θ) (hu : θ < 1) (hc : 0 < C) :
    PositiveLoss K θ C :=
  positive_of_sieve sieve_from_repository hk hθ hu hc

end FixedLayers.Density

#check FixedLayers.Density.positive_proportion
#print axioms Conjectures.Goldbach.CentralSieveUpper
#print axioms FixedLayers.Density.positive_proportion
