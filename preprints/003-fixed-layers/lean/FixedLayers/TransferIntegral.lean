module

public import FixedLayers.TransferArcs

/-! # Main integrals in logarithmic prime coordinates -/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter
namespace FixedLayers.Transfer

def markLogs {r : ℕ} (a : Fin r → ℕ) : Vec r := fun i => Real.log (a i)

def logRegion (A B : ℝ) {j : ℕ} : Set (Vec j) :=
  {z | (∑ i, z i) ∈ Set.Ioc A B ∧ ∀ i, 0 < z i}

def logRatios {r j : ℕ} (a : Vec r) (z : Vec j) : Vec (r+j) :=
  fun i => Fin.append a z i / ((∑ k, a k) + ∑ k, z k)

def logIntegrand (F : Factors) {r j : ℕ} (a : Vec r) (A B : ℝ)
    (phase : ℝ → ℂ) : Vec j → ℂ :=
  (logRegion A B).indicator fun z =>
    phase (∑ i, z i) *
      ((Real.exp (∑ i, z i) * F (r+j) (logRatios a z) /
        ((j.factorial : ℝ) * ∏ i, z i) : ℝ) : ℂ)

def logMain (K : ℕ) (F : Factors) {r : ℕ} (a : Vec r) (A B : ℝ)
    (phase : ℝ → ℂ) : ℂ :=
  ∑ j ∈ range (K-r), ∫ z : Vec (j+1), logIntegrand F a A B phase z

/-- The remaining discrete estimate on the major arcs, before applying
the pointwise bounds for the normalized marginals. -/
def MajorComparison (K : ℕ) (θ : ℝ) (F : ℝ → Factors) : Prop :=
  ∀ T L : ℝ, 0 < T → 0 < L → ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop,
    ∀ d ∈ Icc 1 (level ⌈2*Y⌉₊ θ), Squarefree d →
    ∀ r < K, ∀ a : Fin r → ℕ, Marks d a →
    ∀ ξ : ℝ, ∀ s : ℤ, ∀ q : ℕ, 0 < q → Nat.Coprime s.natAbs q →
    (q : ℝ) ≤ Real.log Y ^ L →
    |ξ - (s : ℝ)/q| ≤ 2 * Real.log Y ^ L / (q * (2*Y/d)) →
    ∃ (w : ℂ) (phase : ℝ → ℂ), ‖w‖ ≤ 1 ∧ Continuous phase ∧ (∀ t, ‖phase t‖ ≤ 1) ∧
      ‖orderedSum K (F Y) d (lowerCut Y T d) (upperCut Y d) a ξ -
        w * logMain K (F Y) (markLogs a) (Real.log (lowerCut Y T d))
          (Real.log (upperCut Y d)) phase‖ ≤ c * (2*Y/d) / Real.log Y ^ T

end FixedLayers.Transfer

