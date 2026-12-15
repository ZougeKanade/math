module

public import FixedLayers.CommonCutoff
public import FixedLayers.Necessary
public import FixedLayers.ExclusionAsymptotic

/-! # Necessity on the full source of primes -/

@[expose] public section
noncomputable section
open Filter Finset
namespace FixedLayers

theorem product_window {K : ℕ} (hK : 0 < K) (η : ℝ) (hp : 0 < η) (hu : η ≤ 1) :
    Empirical.ProductWindow K η := by
  refine ⟨Exclusion.reference_total_bound hK hp hu, Exclusion.reference_one hK hu, ?_⟩
  intro j hj hjK n k hk o ε hε
  obtain ⟨hs,hpos⟩ := Sampling.mem_gridPoints.mp hk
  exact Exclusion.reference_upper hp hj hjK hpos hs o hε

theorem arithmetic_grid {K : ℕ} (hK : 0 < K) : Below (Arithmetic K) (Grid K) :=
  fun _ _ => Empirical.arithmetic_to_grid_of_window hK (product_window hK)

theorem arithmetic_continuum {K : ℕ} (hK : 0 < K) :
    Below (Arithmetic K) (Continuum K) :=
  fun _ _ ha hp hlt => grid_continuum hK (arithmetic_grid hK ha hp hlt)

theorem arithmetic_cutoff_le {K : ℕ} (hK : 0 < K) :
    cutoff (Arithmetic K) ≤ cutoff (Continuum K) :=
  cutoff_mono_below (fun _ h => h.1) (arithmetic_continuum hK)

theorem impossible_above {K : ℕ} (hK : 0 < K) {θ : ℝ}
    (h : cutoff (Continuum K) < θ) : ¬ Arithmetic K θ :=
  fun ha => h.not_ge ((le_cutoff (P := Arithmetic K) (fun _ v => v.1) ha).trans
    (arithmetic_cutoff_le hK))

/-- The degenerate case has no feasible positive level. -/
theorem no_grid_one (θ : ℝ) : ¬ Grid 1 θ := by
  rintro ⟨ht,η,C,_,_,h⟩
  obtain ⟨n,⟨hn,z,hz⟩,hn'⟩ := (h.and_eventually (eventually_gt_atTop 1)).exists
  have he := hz.2.2 0 (by decide) (fun _ => 1)
    ⟨fun _ => by simp, fun x hx => False.elim (ht.1.not_ge (by simpa using hx))⟩
  have hu : Fintype.card (Fin 0 ↪ Fin 1) = 1 := by simp [Fintype.card_embedding_eq]
  simp only [gridRow, sum_range_one, zero_add, Reconstruction.grid_one hn, sum_singleton,
    hz.1, projects, sum_const, card_univ, hu, one_smul, mul_one, abs_neg, abs_one] at he
  exact ((div_lt_one (by positivity : (0:ℝ) < n)).mpr
    (by exact_mod_cast hn' : (1 : ℝ) < n)).not_ge he

theorem no_continuum_one (θ : ℝ) : ¬ Continuum 1 θ := by
  intro h
  obtain ⟨β,hp,hlt⟩ := exists_between h.1.1
  exact no_grid_one β (continuum_grid h hp hlt)

theorem main_one : MainResult 1 :=
  of_arithmetic_transfers one_pos (arithmetic_grid one_pos)
    (fun θ _ h => False.elim (no_continuum_one θ h))

end FixedLayers
