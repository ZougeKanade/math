module

public import FixedLayers.RealModel

/-! # Constraints and additive phases for the arithmetic construction -/

@[expose] public section
noncomputable section
namespace FixedLayers

/-- Constraints on the change in weight as a function of the reflected integer. -/
def ChangeAt (K L : ℕ) (C : ℝ) (F : ℕ → ℝ) : Prop :=
  F 0 = 0 ∧ ∀ m < L,
    -1 ≤ F m ∧ F m ≤ C ∧ (m.Prime → F m = -1) ∧
    (K < m.primeFactorsList.length → F m = 0)

/-- Real frequency formulation of the marked product sum. -/
def Transfer.exponential (ξ : ℝ) (u : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * u)

end FixedLayers

