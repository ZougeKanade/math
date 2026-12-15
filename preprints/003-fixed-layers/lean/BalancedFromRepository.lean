import FixedLayers.Main
import FixedLayers.BalancedInput
import Conjectures.Goldbach.BalancedRoughSmallFactorException

/-!
# Optional end-to-end check against the exact external theorem

Requires the separately built CGandGameEngineLearner/goldbach-proofs
revision bc079c289aeb68e72d51cefb41f71dac3a6fd677 and its full import tree.
The repository maps the root module Main to its GRH library. The module
FixedLayers.Main has a different name. Verify both source trees, all
imported objects and licenses before considering a distribution.
-/

namespace FixedLayers

theorem balanced_from_repository : Balanced.Input :=
  Conjectures.Goldbach.BalancedRoughSmallFactorException

theorem fixed_layers_quantitative (K : ℕ) (hK : 0 < K) :
    QuantitativeObstruction K :=
  Balanced.quantitative_of_input hK (arc_estimates hK) balanced_from_repository

end FixedLayers

#check FixedLayers.fixed_layers_quantitative
#print axioms Conjectures.Goldbach.BalancedRoughSmallFactorException
#print axioms FixedLayers.balanced_from_repository
#print axioms FixedLayers.fixed_layers_quantitative
