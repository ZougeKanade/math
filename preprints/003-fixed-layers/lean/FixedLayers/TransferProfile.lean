module

public import FixedLayers.Chart
public import FixedLayers.TransferMarginal

/-! # Profiles for the arithmetic construction -/

@[expose] public section
noncomputable section
open Finset Filter
namespace FixedLayers

/-- The cutoff may have a jump. The Lipschitz estimate is only imposed on
the closed core where all coordinates are at least the fixed cutoff. -/
structure AnalyticProfile (K : ℕ) (b C γ : ℝ) (F : ℝ → Factors) : Prop where
  cutoff_pos : 0 < b
  bound_pos : 0 < C
  shape : ∀ᶠ Y : ℝ in atTop, Shape K b C (F Y)
  marginal_small : ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop,
    ∀ r < K, ∀ y : Vec r, (∀ i, 0 < y i) → (∑ i, y i) ≤ γ →
      |marginal K (F Y) y| ≤ c / Real.log Y ^ T
  regular : ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ Y : ℝ in atTop,
    ∀ j, 1 ≤ j → j ≤ K → ∀ x ∈ simplex j, ∀ z ∈ simplex j,
      (∀ i, b ≤ x i) → (∀ i, b ≤ z i) →
        |F Y j x - F Y j z| ≤ c * Real.log Y ^ D * ∑ i, |x i - z i|

end FixedLayers

