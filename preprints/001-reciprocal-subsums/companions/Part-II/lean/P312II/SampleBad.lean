module

public import P312II.Flight

@[expose] public section

open scoped BigOperators Classical

namespace P312II

noncomputable section

set_option linter.style.haveILetI false

lemma sampleFS_two_pi_eq (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (S : Fin m ↪ PCols P) (t : ℝ) (hpos : ∀ p ∈ P, 0 < p) :
    sampleFS P x T m J S (2 * Real.pi * t) =
      (∏ p : PCols P, Complex.normSq (osc (sampleH0 x T p.val) (t / (p.val : ℝ))) ^ J) *
        ∏ i : Fin m, Complex.normSq (osc (sampleH1 m (S i).val) (t / (S i).val)) := by
  have hb : sampleBase P x T J (2 * Real.pi * t) =
      ∏ p : PCols P, Complex.normSq (osc (sampleH0 x T p.val) (t / (p.val : ℝ))) ^ J := by
    unfold sampleBase
    apply Finset.prod_congr rfl
    intro p hp
    have hpv : (p.val : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.pos_iff_ne_zero.mp (hpos p.val p.property))
    have harg : (2 * Real.pi * t) / (2 * Real.pi * (p.val : ℝ)) = t / (p.val : ℝ) := by
      field_simp [Real.pi_ne_zero]
    rw [harg]
  have he : (∏ i : Fin m, sampleExtra m (2 * Real.pi * t) (S i).val) =
      ∏ i : Fin m, Complex.normSq (osc (sampleH1 m (S i).val) (t / (S i).val)) := by
    apply Finset.prod_congr rfl
    intro i hi
    unfold sampleExtra
    have hpv : ((S i).val : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.pos_iff_ne_zero.mp (hpos (S i).val (S i).property))
    have harg : (2 * Real.pi * t) / (2 * Real.pi * ((S i).val : ℝ)) =
        t / ((S i).val : ℝ) := by
      field_simp [Real.pi_ne_zero]
    rw [harg]
  rw [sampleFS, hb, he]

lemma sampleFS_le_pow_of_bad {P : Finset ℕ} {x : ℝ} {T m J U : ℕ} {t : ℝ}
    (hD : 0 < sampleD x T) (hpos : ∀ p ∈ P, 0 < p)
    (hU2 : ∀ p ∈ P, 2 * U < p)
    (hDU : (sampleD x T : ℝ) ≤ (U : ℝ) - 1) (ht0 : 0 ≤ t)
    (hbad : ∃ p ∈ P, U < (ZMod.valMinAbs ((Nat.floor t : ℕ) : ZMod p)).natAbs)
    (S : Fin m ↪ PCols P) :
    sampleFS P x T m J S (2 * Real.pi * t) ≤ (1 / 4 : ℝ) ^ J := by
  obtain ⟨p, hpP, hval⟩ := hbad
  have hppos : 0 < p := hpos p hpP
  have hdist := floor_distance_gt_of_valMinAbs_gt hppos (hU2 p hpP) ht0 hval
  have hδ : (sampleD x T : ℝ) ≤
      |t - ((round (t / (p : ℝ)) : ℤ) : ℝ) * (p : ℝ)| := by linarith
  have hnhalf := norm_osc_sampleH0_le_half hD hppos t hδ
  have hsq : Complex.normSq (osc (sampleH0 x T p) (t / (p : ℝ))) ≤ (1 / 4 : ℝ) := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [hnhalf, norm_nonneg (osc (sampleH0 x T p) (t / (p : ℝ)))]
  let p0 : PCols P := ⟨p, hpP⟩
  let f : PCols P → ℝ := fun r =>
    Complex.normSq (osc (sampleH0 x T r.val) (t / (r.val : ℝ))) ^ J
  have hf0 : ∀ r ∈ (Finset.univ : Finset (PCols P)), 0 ≤ f r := by
    intro r hr
    exact pow_nonneg (Complex.normSq_nonneg _) _
  have hf1 : ∀ r ∈ (Finset.univ : Finset (PCols P)), f r ≤ 1 := by
    intro r hr
    exact pow_le_one₀ (Complex.normSq_nonneg _) (norm_sq_osc_le_one _ _)
  have hp0eq : f p0 ≤ (1 / 4 : ℝ) ^ J := by
    exact pow_le_pow_left₀ (Complex.normSq_nonneg _) (by simpa [p0] using hsq) J
  have hrest := prod_le_one_of_nonneg_le_one (Finset.univ.erase p0) f
    (fun r hr => hf0 r (Finset.mem_of_mem_erase hr))
    (fun r hr => hf1 r (Finset.mem_of_mem_erase hr))
  have hrest0 : 0 ≤ ∏ r ∈ (Finset.univ : Finset (PCols P)).erase p0, f r :=
    Finset.prod_nonneg (fun r hr => hf0 r (Finset.mem_of_mem_erase hr))
  have hb : (∏ r : PCols P, f r) ≤ (1 / 4 : ℝ) ^ J := by
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (PCols P)) f (Finset.mem_univ p0)]
    calc f p0 * (∏ r ∈ (Finset.univ : Finset (PCols P)).erase p0, f r)
        ≤ (1 / 4 : ℝ) ^ J * 1 := by
          exact mul_le_mul hp0eq hrest hrest0 (by positivity)
      _ = (1 / 4 : ℝ) ^ J := by ring
  rw [sampleFS_two_pi_eq P x T m J S t hpos]
  have he0 : 0 ≤ ∏ i : Fin m, Complex.normSq (osc (sampleH1 m (S i).val) (t / (S i).val)) := by
    exact Finset.prod_nonneg (fun i hi => Complex.normSq_nonneg _)
  have he1 : (∏ i : Fin m, Complex.normSq (osc (sampleH1 m (S i).val) (t / (S i).val))) ≤ 1 := by
    exact prod_le_one_of_nonneg_le_one Finset.univ (fun i : Fin m =>
      Complex.normSq (osc (sampleH1 m (S i).val) (t / (S i).val)))
      (fun i hi => Complex.normSq_nonneg _)
      (fun i hi => norm_sq_osc_le_one _ _)
  calc (∏ r : PCols P, f r) *
      (∏ i : Fin m, Complex.normSq (osc (sampleH1 m (S i).val) (t / (S i).val)))
      ≤ (1 / 4 : ℝ) ^ J * 1 := by
        exact mul_le_mul hb he1 he0 (by positivity)
    _ = (1 / 4 : ℝ) ^ J := by ring

end

end P312II
