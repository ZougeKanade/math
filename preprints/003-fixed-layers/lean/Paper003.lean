import FixedLayers.Paper
import KTwoArithmetic
import BalancedFromRepository
import PositiveFromRepository
import FixedLayers.RoughTwo
import FinalWitness

/-!
The two main claims of paper 003, with the strict ordinary-row discrepancy
in (9) and with the quantifier over the exceptional-set exponent inside the
choice of the positive lower bound. This file adds no analytic hypothesis.
-/
open Filter

namespace FixedLayers

theorem paper003_eq9 (K : ℕ) (hK : 0 < K) (θ : ℝ)
    (hθ : cutoff (Continuum K) < θ) (hu : θ < 1) (C : ℝ) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ J : ℝ, 0 < J →
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ Y : ℝ in atTop, ∃ S : Finset ℕ,
        (S.card : ℝ) ≤ A * Y / Real.log Y ^ J ∧
        ∀ N ∈ targets Y, N ∉ S → ∀ w : ℕ → ℝ, Admissible K N C w →
          c * goldbachScale N < discrepancy N (level N θ) 1 w := by
  obtain ⟨c, hc, h⟩ := fixed_layers_quantitative K hK θ hθ hu C hC
  refine ⟨c, hc, ?_⟩
  intro J hJ
  obtain ⟨A, hA, ht⟩ := h J hJ
  refine ⟨A, hA, ?_⟩
  filter_upwards [ht] with Y hY
  obtain ⟨S, hS, hgood⟩ := hY
  exact ⟨S, hS, fun N hN hns w hw => failure_iff_strict.mp (hgood N hN hns w hw)⟩

theorem paper003 (K : ℕ) (hK : 0 < K) :
    MainResult K ∧ QuantitativeObstruction K :=
  ⟨fixed_layers K hK, fixed_layers_quantitative K hK⟩

end FixedLayers

#check FixedLayers.paper003
#check FixedLayers.paper003_eq9
#print axioms FixedLayers.paper003
#print axioms FixedLayers.paper003_eq9
#print axioms FixedLayers.continuum_grid_exp
#print axioms FixedLayers.fixed_layers_programs
#print axioms FixedLayers.prescribed_below
#print axioms FixedLayers.main_one
#print axioms FixedLayers.main_two_endpoint_full
#print axioms FixedLayers.full_lower_from_repository
#print axioms FixedLayers.Density.positive_proportion
#print axioms Conjectures.Goldbach.BalancedRoughSmallFactorException
#print axioms New.grh

