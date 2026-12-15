module

public import FixedLayers.Main
public import FixedLayers.CanonicalRows
public import FixedLayers.FiniteProgram
public import FixedLayers.RowMaximum

/-! # The finite programs and one choice of the change before all exponents

This presentation makes the finite maximum and the order of choices explicit.
The ordinary feasibility problem itself allows different weights for each
choice of exponents.
-/

@[expose] public section
noncomputable section
open Filter
namespace FixedLayers
open Transfer

def Programs (K : ℕ) (θ : ℝ) : Prop :=
  θ ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ η C : ℚ, 0 < η ∧ 0 < C ∧
    ∃ᶠ n : ℕ in atTop, 0 < n ∧ Program.feasible K n η C θ

theorem programs_eq_grid {K : ℕ} (hK : 0 < K) : Programs K = Grid K :=
  funext fun θ => propext (Program.grid_iff_programs hK θ).symm

/-- A single function of the reflected integer is chosen at each scale.
It is admissible for every target once the scale is large. Only the
discrepancy estimate uses an exceptional set. -/
def Prescribed (K : ℕ) (θ : ℝ) : Prop :=
  ∃ W : ℝ, 0 < W ∧ ∃ G : ℝ → ℕ → ℝ,
    (∀ᶠ Y : ℝ in atTop, ∀ N ∈ targets Y, Admissible K N W (shifted N (G Y))) ∧
    ∀ A B J : ℝ, 0 < A → 0 < B → 0 < J →
      Typically J (fun Y N =>
        discrepancy N (level N θ) (period N B) (shifted N (G Y)) ≤
          (2 * (1 + 7 * W)) * Y / Real.log Y ^ A)

theorem prescribed_below {K : ℕ} (hK : 0 < K) {θ : ℝ}
    (hp : 0 < θ) (hlt : θ < cutoff (Continuum K)) : Prescribed K θ := by
  obtain ⟨α,hθα,hα⟩ := exists_between hlt
  obtain ⟨γ,hθγ,hγα⟩ := exists_between hθα
  have hcont := (both_below (hp.trans hθα) hα).1
  obtain ⟨b,C,F,hf⟩ := continuum_profile hK hcont (hp.trans hθγ) hγα
  have hC := hf.bound_pos
  refine ⟨C+1,by positivity,fun Y => FixedLayers.change K (F Y),?_,?_⟩
  · filter_upwards [hf.shape] with Y hy
    intro N hn
    have hn' := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    exact changed_admissible hn' (hy.changeAt hK hC.le _)
  · intro A B J hA hB hJ
    apply (canonical_rows hK (arc_estimates hK) hp hθγ (hγα.trans hcont.1.2)
      hf hA hB hJ).weaken
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hy
    intro N hn h
    obtain ⟨hnL,_,hyn,_⟩ := Finset.mem_filter.mp hn
    obtain ⟨hd,hq⟩ := cutoffs (Finset.mem_range.mp hnL) (hy.trans hyn) hp hB
    exact rowsAt_iff.mp (h.2 _ hd _ hq)

/-- The three cutoffs, strict ranges, and transfers with the finite
coordinate programs substituted for bounded arbitrary grid tests. -/
theorem fixed_layers_programs (K : ℕ) (hK : 0 < K) :
    Below (Arithmetic K) (Continuum K) ∧
    (∀ θ, Programs K θ → Continuum K θ) ∧
    Below (Continuum K) (Programs K) ∧ Below (Continuum K) (Arithmetic K) ∧
    cutoff (Arithmetic K) = cutoff (Continuum K) ∧
    cutoff (Programs K) = cutoff (Continuum K) ∧
    (∀ θ, 0 < θ → θ < cutoff (Continuum K) →
      Arithmetic K θ ∧ Programs K θ ∧ Continuum K θ) ∧
    (∀ θ, cutoff (Continuum K) < θ → θ < 1 →
      ¬ Arithmetic K θ ∧ ¬ Programs K θ ∧ ¬ Continuum K θ) := by
  rw [programs_eq_grid hK]
  exact fixed_layers K hK

end FixedLayers
