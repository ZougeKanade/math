module

public import FixedLayers.BernsteinEstimate
public import FixedLayers.Compactness

/-! # From arbitrarily fine feasible grids to a single continuum witness -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter
open scoped Topology
namespace FixedLayers
open Reconstruction

/-- The cutoff is independent of both the test and the requested precision. -/
theorem grid_approx {K : ℕ} {η C θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hη : 0 < η) (hC : 0 < C)
    (h : ∃ᶠ n : ℕ in atTop, 0 < n ∧ ∃ z, GridData K n η C θ (1 / (n : ℝ)) z) :
    ∃ b : ℝ, 0 < b ∧ ∀ ε : ℝ, 0 < ε → ∃ g, Approx K b C θ ε g := by
  let b := min (η/2) (1/2)
  have hb : 0 < b := by unfold b; positivity
  have hbη : b ≤ η/2 := min_le_left _ _
  have hb1 : b ≤ 1/2 := min_le_right _ _
  refine ⟨b, hb, fun ε hε => ?_⟩
  let δ := min b (min θ ε)
  have hδ : 0 < δ := lt_min hb (lt_min hθ.1 hε)
  have hdb : δ ≤ b := min_le_left _ _
  have hdt : δ ≤ θ := (min_le_right _ _).trans (min_le_left _ _)
  have hde : δ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  have ha : ∀ᶠ n : ℕ in atTop, 4 ≤ (n : ℝ) * δ :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hδ).eventually (eventually_ge_atTop _)
  have he : ∀ᶠ n : ℕ in atTop, ∀ r ∈ range K, lossBound K r n C δ + 1/(n : ℝ) < δ :=
    (eventually_all_finset _).mpr fun r _ => (loss_limit K r C hδ).eventually (gt_mem_nhds hδ)
  obtain ⟨n, ⟨hn,z,hz⟩, hnδ, hne⟩ := (h.and_eventually (ha.and he)).exists
  refine ⟨post n z b, approx_mono ?_ hde⟩
  refine ⟨post_shape hn (by linarith) hC hz, ?_⟩
  intro r hr f hf ht
  have hg := row_gap hn hC hz hf ht hθ.2.le hb.le hδ hdt
    (by linarith) (by linarith) hnδ
  have hp := hz.2.2 r hr _ (pull_test n θ ht)
  refine le_trans ?_ (hne r (mem_range.mpr hr)).le
  have ht' := abs_sub_le (continuousRow K (post n z b) f) (gridRow K n z (pull n θ f)) 0
  rw [sub_zero, sub_zero] at ht'
  exact ht'.trans (add_le_add hg hp)

/-- Reverse implication at the original threshold, including empty tuples. -/
theorem grid_continuum {K : ℕ} {θ : ℝ} (_hK : 0 < K) (h : Grid K θ) :
    Continuum K θ := by
  obtain ⟨hθ,η,C,hη,hC,h⟩ := h
  have hη' : 0 < (η : ℝ) := by exact_mod_cast hη
  have hC' : 0 < (C : ℝ) := by exact_mod_cast hC
  obtain ⟨b,hb,ha⟩ := grid_approx hθ hη' hC' h
  exact continuum_of_approx hθ hb hC' ha

end FixedLayers
