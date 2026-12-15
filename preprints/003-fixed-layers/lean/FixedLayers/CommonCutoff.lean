module

public import FixedLayers.Threshold
public import FixedLayers.BernsteinReverse

/-! # The common cutoff of the measure problem and the finite programs -/

@[expose] public section
noncomputable section
namespace FixedLayers

theorem grid_below (K : ℕ) : Below (Continuum K) (Grid K) :=
  fun _ _ hc hb hlt => continuum_grid hc hb hlt

theorem continuum_grid_cutoff {K : ℕ} (hK : 0 < K) :
    cutoff (Grid K) = cutoff (Continuum K) := by
  have hgc : Below (Grid K) (Continuum K) :=
    fun _ _ hg => continuum_below_self K (grid_continuum hK hg)
  exact le_antisymm
    (cutoff_mono_below (fun _ h => h.1) hgc)
    (cutoff_mono_below (fun _ h => h.1) (grid_below K))

theorem both_below {K : ℕ} {θ : ℝ} (hp : 0 < θ) (hlt : θ < cutoff (Continuum K)) :
    Continuum K θ ∧ Grid K θ :=
  ⟨of_lt_cutoff (continuum_below_self K) hp hlt, of_lt_cutoff (grid_below K) hp hlt⟩

theorem neither_above {K : ℕ} (hK : 0 < K) {θ : ℝ} (hlt : cutoff (Continuum K) < θ) :
    ¬ Continuum K θ ∧ ¬ Grid K θ := by
  have h : ¬ Continuum K θ :=
    fun hc => hlt.not_ge (le_cutoff (fun _ h => h.1) hc)
  exact ⟨h, fun hg => h (grid_continuum hK hg)⟩

/-- Only the two arithmetic transfers remain as hypotheses in this assembly. -/
theorem of_arithmetic_transfers {K : ℕ} (hK : 0 < K)
    (necessary : Below (Arithmetic K) (Grid K))
    (sufficient : Below (Continuum K) (Arithmetic K)) : MainResult K :=
  assemble (fun _ _ ha hp hlt => grid_continuum hK (necessary ha hp hlt))
    (fun _ => grid_continuum hK) (grid_below K) sufficient

end FixedLayers
