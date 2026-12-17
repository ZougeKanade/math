import P312III.Thm1SmallConds

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

@[expose] public section

namespace P312III

open Filter Finset

noncomputable section

/-- For every fixed `C0 ≥ 1` and sufficiently large `Λ`, eventually every
small-scale eligible-frequency set is at most `exp(1000 (m/Λ)(1+j))`. -/
lemma small_eligible_eventually (C0 Λ : ℝ) (hC0 : 1 ≤ C0)
    (hΛ : 10 ^ 30 * C0 ^ 2 ≤ Λ) :
    ∀ᶠ m : ℕ in atTop,
      ∀ P : ℕ, 2 ≤ P → (m : ℝ) ^ 2 / C0 ^ 2 ≤ (P : ℝ) →
      ∀ E : Finset ℕ, (∀ p ∈ E, p.Prime) → (∀ p ∈ E, P ≤ p) →
      (m : ℝ) ^ 2 / C0 ^ 2 ≤ (E.card : ℝ) →
      ∀ j : ℕ, (2 : ℝ) ^ j ≤ (m : ℝ) ^ ((1 : ℝ) / 100) →
        ((eligibleFin E (Hsmall m j) (Usmall Λ P m) (rhoSmall j)).card : ℝ) ≤
          Real.exp (1000 * ((m : ℝ) / Λ) * (1 + (j : ℝ))) := by
  have hΛpos : 0 < Λ := by nlinarith
  have hΛ1 : (1 : ℝ) ≤ Λ := by nlinarith [hC0, hΛ]
  have hdivE := small_hdiv_eventually C0 Λ hC0 hΛ
  have hdimE := small_hdim_eventually C0 Λ hC0 hΛ
  have hineqE := small_hineq_eventually C0 Λ hC0 hΛ
  have hlogE : ∀ᶠ m : ℕ in atTop,
      Real.log (m : ℝ) ≤ ((1 / 4 : ℝ) / Λ) * (m : ℝ) := by
    have h := eventually_log_le_mul (c := (1 / 4 : ℝ) / Λ) (by positivity)
    have ht : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h' := ht.eventually h
    filter_upwards [h'] with m hm
    simpa [L] using hm
  have hmGE : ∀ᶠ m : ℕ in atTop, (m : ℝ) ≥ Λ ∧ (m : ℝ) ≥ (1024 : ℝ) ^ 2 ∧
      (m : ℝ) ≥ 2 ^ (100 : ℕ) := by
    have h1 : ∀ᶠ m : ℕ in atTop, Λ ≤ (m : ℝ) := eventually_nat_cast_ge Λ
    have h2 : ∀ᶠ m : ℕ in atTop, (1024 : ℝ) ^ 2 ≤ (m : ℝ) := eventually_nat_cast_ge _
    have h3 : ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ (100 : ℕ) ≤ (m : ℝ) := eventually_nat_cast_ge _
    filter_upwards [h1, h2, h3] with m h1m h2m h3m
    exact ⟨h1m, h2m, h3m⟩
  have h4ΛE : ∀ᶠ m : ℕ in atTop, 4 * Λ ≤ (m : ℝ) :=
    eventually_nat_cast_ge (4 * Λ)
  filter_upwards [hdivE, hdimE, hineqE, hlogE, hmGE, h4ΛE] with m hdiv hdim hineq hlog hmGE h4Λ
  intro P hP2 hPbig E hprime hPle hNbig j hzm
  have hmΛ : Λ ≤ (m : ℝ) := hmGE.1
  have hm1024 : (1024 : ℝ) ^ 2 ≤ (m : ℝ) := hmGE.2.1
  have hm1 : 1 ≤ (m : ℝ) := by nlinarith [hm1024]
  have hm1Nat : 1 ≤ m := by exact_mod_cast hm1
  have hmpos : 0 < (m : ℝ) := by linarith
  have hu_ge1 : 1 ≤ (m : ℝ) / Λ := by
    rw [le_div_iff₀ hΛpos]; simpa using hmΛ
  have hm2Λ : 2 * Λ ≤ (m : ℝ) := by nlinarith [h4Λ, hΛpos]
  have hC0pos : 0 < C0 := by linarith
  have hP_ge32 : (32 : ℝ) ≤ (P : ℝ) := by
    have hm64 : 64 * C0 ≤ (m : ℝ) := by nlinarith [hC0, hmΛ, hΛ]
    have hbase : 4096 ≤ (m : ℝ) ^ 2 / C0 ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hC0pos)]
      nlinarith [hm64, hC0pos]
    linarith [hPbig, hbase]
  have hP2R : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP2
  have hPpos : 0 < (P : ℝ) := by linarith
  have hEpos : 0 < E.card := by
    have hm2pos : 0 < (m : ℝ) ^ 2 / C0 ^ 2 := by positivity
    have hNposR : 0 < (E.card : ℝ) := lt_of_lt_of_le hm2pos hNbig
    exact_mod_cast hNposR
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h; exact h
  have hlogm_half : Real.log (m : ℝ) ≤ ((1 / 4 : ℝ) / Λ) * (m : ℝ) := hlog
  have hlog2m : Real.log (2 * (m : ℝ)) ≤ (m : ℝ) / Λ := by
    rw [Real.log_mul (by norm_num) hmpos.ne']
    have hm4 : (m : ℝ) / (4 * Λ) ≥ 1 := by
      rw [ge_iff_le, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Λ)]
      simpa using h4Λ
    have hlog2m_le : Real.log 2 ≤ (m : ℝ) / (4 * Λ) := le_trans hlog2_le1 hm4
    have hlogm_le : Real.log (m : ℝ) ≤ (m : ℝ) / (4 * Λ) := by
      have := hlogm_half
      field_simp [hΛpos.ne'] at this ⊢
      linarith
    calc
      Real.log 2 + Real.log (m : ℝ) ≤ (m : ℝ) / (4 * Λ) + (m : ℝ) / (4 * Λ) :=
        add_le_add hlog2m_le hlogm_le
      _ = (m : ℝ) / (2 * Λ) := by field_simp; ring
      _ ≤ (m : ℝ) / Λ := by
            rw [div_le_div_iff₀ (by positivity) hΛpos]
            nlinarith
  have hz1 : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hz_le_m : (2 : ℝ) ^ j ≤ (m : ℝ) := by
    have h := hzm.trans (Real.rpow_le_rpow_of_exponent_le hm1
      (by norm_num : ((1 : ℝ) / 100) ≤ 1))
    simpa using h
  have hs1 : 1 ≤ ssmall m j := one_le_ssmall_of_rpow hm1024 hzm
  have hdim' := hdim P hP_ge32 hPbig E hprime hPle j hzm
  have hdiv' := hdiv.2.2 P hP2 hPbig E hprime hPle j hzm
  have hineq' := hineq.2.2 E hNbig j hzm
  exact small_eligible_bound_of_conditions m P j Λ E hΛpos hu_ge1 hEpos (by omega) hz_le_m hm1Nat hs1 hlog2m hdim' hdiv' hineq'

end

end P312III