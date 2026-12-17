import P312III.APFourier

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

@[expose] public section

namespace P312III

open Finset

noncomputable section

lemma cres_abs_abs_real {p : ℕ} (hp : 0 < p) (z : ℤ) :
    |(cres p (|z|) : ℝ)| = |(cres p z : ℝ)| := by
  by_cases hz : 0 ≤ z
  · have h : |z| = z := abs_of_nonneg hz
    rw [h]
  · push Not at hz
    have h : |z| = -z := abs_of_neg hz
    rw [h, cres_neg_abs_real hp z]

/-- Elementary two-level bound used after the subset-average estimate. -/
lemma subset_avg_two_level_le {N k m : ℕ} {B ρ : ℝ}
    (hB0 : 0 ≤ B) (hBle : B ≤ 2 * ρ * (N : ℝ)) (hρ0 : 0 ≤ ρ)
    (hkm : k ≤ m) (h2m : 2 * m ≤ N) (hN : 0 < N) :
    B ^ k * (N : ℝ) ^ (m - k) / ((N.descFactorial m : ℕ) : ℝ) ≤
      (2 * ρ) ^ k * 2 ^ m := by
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hρN_nonneg : 0 ≤ 2 * ρ * (N : ℝ) := by positivity
  have hpowB : B ^ k ≤ (2 * ρ * (N : ℝ)) ^ k :=
    pow_le_pow_left₀ hB0 hBle k
  have h2ρ_nonneg : 0 ≤ 2 * ρ := by positivity
  have hNpow : (N : ℝ) ^ (m - k) * (N : ℝ) ^ k = (N : ℝ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hkm]
  have hnum_le : B ^ k * (N : ℝ) ^ (m - k) ≤
      (2 * ρ) ^ k * (N : ℝ) ^ m := by
    calc
      B ^ k * (N : ℝ) ^ (m - k)
          ≤ (2 * ρ * (N : ℝ)) ^ k * (N : ℝ) ^ (m - k) :=
            mul_le_mul_of_nonneg_right hpowB (by positivity)
      _ = (2 * ρ) ^ k * ((N : ℝ) ^ k * (N : ℝ) ^ (m - k)) := by
            rw [mul_pow]
            ring
      _ = (2 * ρ) ^ k * (N : ℝ) ^ m := by rw [mul_comm ((N : ℝ) ^ k), hNpow]
  have hdesc : ((N + 1 - m) ^ m : ℕ) ≤ N.descFactorial m :=
    Nat.pow_sub_le_descFactorial N m
  have hdescR : ((N + 1 - m : ℕ) : ℝ) ^ m ≤ (N.descFactorial m : ℝ) := by
    exact_mod_cast hdesc
  have hbase_ge : (N : ℝ) / 2 ≤ ((N + 1 - m : ℕ) : ℝ) := by
    have hleNat : N ≤ 2 * (N + 1 - m) := by omega
    have hcast : (N : ℝ) ≤ 2 * ((N + 1 - m : ℕ) : ℝ) := by exact_mod_cast hleNat
    linarith
  have hbase_pos : 0 < ((N + 1 - m : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hbase_ge
  have hNbase : (N : ℝ) / ((N + 1 - m : ℕ) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hbase_pos]
    have := hbase_ge
    linarith
  have hratio : (N : ℝ) ^ m / (((N + 1 - m : ℕ) : ℝ) ^ m) ≤ 2 ^ m := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (by positivity) hNbase m
  have hnum_nonneg : 0 ≤ (2 * ρ) ^ k * (N : ℝ) ^ m := by positivity
  have hdesc_pos : 0 < ((N.descFactorial m : ℕ) : ℝ) := by
    have hnatpos : 0 < N.descFactorial m := by
      have : 0 < (N + 1 - m) ^ m := by
        have : 0 < (N + 1 - m : ℕ) := by
          have := hbase_pos
          exact_mod_cast this
        positivity
      exact lt_of_lt_of_le this hdesc
    exact_mod_cast hnatpos
  calc
    B ^ k * (N : ℝ) ^ (m - k) / ((N.descFactorial m : ℕ) : ℝ)
        ≤ (2 * ρ) ^ k * (N : ℝ) ^ m / ((N.descFactorial m : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnum_le hdesc_pos.le
    _ ≤ (2 * ρ) ^ k * (N : ℝ) ^ m / (((N + 1 - m : ℕ) : ℝ) ^ m) := by
          apply div_le_div_of_nonneg_left hnum_nonneg (by positivity) hdescR
    _ = (2 * ρ) ^ k * ((N : ℝ) ^ m / (((N + 1 - m : ℕ) : ℝ) ^ m)) := by ring
    _ ≤ (2 * ρ) ^ k * 2 ^ m := mul_le_mul_of_nonneg_left hratio (by positivity)

/-- Per-frequency averaged product bound for a nonzero multiplier `j`. -/
lemma avg_ap_prod_freq_le
    (x : ℝ) (m Q : ℕ) {E : Finset ℕ}
    (d : Fin m → ℤ) (j : ℤ) (P : Finset (Fin m)) (n : ℤ)
    {ρ : ℝ}
    (hE : Config x E) (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hm : 0 < m) (h2m : 2 * m ≤ E.card)
    (hLpos : 0 < L x)
    (hj0 : j ≠ 0) (hjQ : |j| ≤ ((Q - 1 : ℕ) : ℤ))
    (hP : ∀ i, i ∈ P ↔ d i = j)
    (hKexp : |(n : ℝ)| ≤ Real.exp x)
    (hUbig : ∀ p ∈ E, 2 ≤ (p : ℝ) / ((m : ℝ) * (Q : ℝ) * (L x) ^ 2))
    (hstep_pos : ∀ p ∈ E, 0 < apStepCap x m Q p) :
    (1 / ((injSamples E m).card : ℝ)) *
        (∑ f ∈ injSamples E m,
          ∏ i : Fin m, ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖)
      ≤ if (|j * n| : ℤ) ∈ eligibleFin E ((m : ℝ) * (Q : ℝ) * (L x) ^ 2 / ρ)
            (((Q - 1 : ℕ) : ℝ) * Real.exp x) ρ
          then 1 else (2 * ρ) ^ P.card * 2 ^ m := by
  classical
  have hxpos : 0 < x := hE.hx
  have hprime : ∀ p ∈ E, p.Prime := Config.primes hE
  have hEpos : 0 < E.card := by
    have : 0 < 2 * m := by omega
    omega
  have hcardpos : 0 < (injSamples E m).card :=
    injSamples_card_pos_of_two_mul_le E m hEpos h2m
  have hcardRpos : (0 : ℝ) < (injSamples E m).card := by exact_mod_cast hcardpos
  let U : ℕ → ℕ := fun p => apStepCap x m Q p
  let H : ℝ := (m : ℝ) * (Q : ℝ) * (L x) ^ 2 / ρ
  let Ubig : ℝ := ((Q - 1 : ℕ) : ℝ) * Real.exp x
  let q : ℤ := |j * n|
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hQRpos : (0 : ℝ) < (Q - 1 : ℕ) := by
    have : 0 < Q - 1 := by omega
    exact_mod_cast this
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := by
    dsimp [q]
    have h := abs_nonneg (j * n)
    exact_mod_cast h
  have hq_le_Ubig : (q : ℝ) ≤ Ubig := by
    dsimp [q, Ubig]
    have hcast : ((|j * n| : ℤ) : ℝ) = |((j * n : ℤ) : ℝ)| := by
      simpa [Int.cast_abs] using
        (show ((|(j * n)| : ℤ) : ℝ) = ((|(j * n)| : ℤ) : ℝ) from rfl)
    rw [hcast]
    have hmul : ((j * n : ℤ) : ℝ) = (j : ℝ) * (n : ℝ) := by push_cast; ring
    rw [hmul, abs_mul]
    have hjR : |(j : ℝ)| ≤ ((Q - 1 : ℕ) : ℝ) := by
      have h := hjQ
      have hcastj : ((|j| : ℤ) : ℝ) = |(j : ℝ)| := by
        simpa [Int.cast_abs]
      rw [← hcastj]
      exact_mod_cast h
    exact mul_le_mul hjR hKexp (abs_nonneg _) (by positivity)
  by_cases hqmem : q ∈ eligibleFin E H Ubig ρ
  · have hmem_iff : ((|j * n| : ℤ) ∈ eligibleFin E
        ((m : ℝ) * (Q : ℝ) * (L x) ^ 2 / ρ)
        (((Q - 1 : ℕ) : ℝ) * Real.exp x) ρ) ↔ q ∈ eligibleFin E H Ubig ρ := by
      dsimp [q, H, Ubig]
      exact Iff.rfl
    have hcond : (|j * n| : ℤ) ∈ eligibleFin E
        ((m : ℝ) * (Q : ℝ) * (L x) ^ 2 / ρ)
        (((Q - 1 : ℕ) : ℝ) * Real.exp x) ρ := hmem_iff.mpr hqmem
    have hif : (if (|j * n| : ℤ) ∈ eligibleFin E
        ((m : ℝ) * (Q : ℝ) * (L x) ^ 2 / ρ)
        (((Q - 1 : ℕ) : ℝ) * Real.exp x) ρ then 1 else (2 * ρ) ^ P.card * 2 ^ m) = 1 := by
      rw [ite_eq_left hcond]
    rw [hif]
    have hprod_le_one : ∀ f ∈ injSamples E m,
        (∏ i : Fin m, ‖factorSum (f i) (U (f i)) (d i * n)‖) ≤ 1 := by
      intro f hf
      have hfE := (mem_injSamples_iff.mp hf).1
      calc
        (∏ i : Fin m, ‖factorSum (f i) (U (f i)) (d i * n)‖)
            ≤ ∏ _i : Fin m, (1 : ℝ) := by
              apply Finset.prod_le_prod₀
              · intro i hi
                exact norm_nonneg _
              · intro i hi
                have hp_pos : 0 < f i := (hprime _ (hfE i)).pos
                exact factorSum_norm_le_one _ _ _ hp_pos
        _ = 1 := by simp
    have hsum : (∑ f ∈ injSamples E m,
        ∏ i : Fin m, ‖factorSum (f i) (U (f i)) (d i * n)‖) ≤
        ((injSamples E m).card : ℝ) := by
      calc
        (∑ f ∈ injSamples E m,
            ∏ i : Fin m, ‖factorSum (f i) (U (f i)) (d i * n)‖)
            ≤ ∑ _f ∈ injSamples E m, (1 : ℝ) :=
              Finset.sum_le_sum (fun f hf => hprod_le_one f hf)
        _ = ((injSamples E m).card : ℝ) := by simp
    calc
      (1 / ((injSamples E m).card : ℝ)) *
          (∑ f ∈ injSamples E m,
            ∏ i : Fin m, ‖factorSum (f i) (U (f i)) (d i * n)‖)
          ≤ (1 / ((injSamples E m).card : ℝ)) * ((injSamples E m).card : ℝ) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := by field_simp [hcardRpos.ne']
  · have hmem_iff : ((|j * n| : ℤ) ∈ eligibleFin E
        ((m : ℝ) * (Q : ℝ) * (L x) ^ 2 / ρ)
        (((Q - 1 : ℕ) : ℝ) * Real.exp x) ρ) ↔ q ∈ eligibleFin E H Ubig ρ := by
      dsimp [q, H, Ubig]
      exact Iff.rfl
    have hcond : ¬ ((|j * n| : ℤ) ∈ eligibleFin E
        ((m : ℝ) * (Q : ℝ) * (L x) ^ 2 / ρ)
        (((Q - 1 : ℕ) : ℝ) * Real.exp x) ρ) := fun h => hqmem (hmem_iff.mp h)
    have hif : (if (|j * n| : ℤ) ∈ eligibleFin E
        ((m : ℝ) * (Q : ℝ) * (L x) ^ 2 / ρ)
        (((Q - 1 : ℕ) : ℝ) * Real.exp x) ρ then 1 else (2 * ρ) ^ P.card * 2 ^ m)
        = (2 * ρ) ^ P.card * 2 ^ m := by
      rw [ite_eq_right hcond]
    rw [hif]
    have hnotElig : ¬ Eligible E H Ubig ρ q := by
      intro hEl
      exact hqmem (mem_eligibleFin.mpr hEl)
    have hcount : ¬ (ρ * (E.card : ℝ) ≤
        ((E.filter fun p => |(cres p q : ℝ)| ≤ H + 1).card : ℝ)) := by
      intro hc
      apply hnotElig
      unfold Eligible
      exact ⟨hq_nonneg, hq_le_Ubig, hc⟩
    have hcountlt : ((E.filter fun p => |(cres p q : ℝ)| ≤ H + 1).card : ℝ) <
        ρ * (E.card : ℝ) := lt_of_not_ge hcount
    let near : Finset ℕ := E.filter fun p => |(cres p q : ℝ)| ≤ H + 1
    let w : ℕ → ℝ := fun p => ‖factorSum p (U p) (j * n)‖
    have hw_nonneg : ∀ p ∈ E, 0 ≤ w p := fun p hp => norm_nonneg _
    have hB : (∑ p ∈ E, w p) ≤ 2 * ρ * (E.card : ℝ) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (s := E)
        (p := fun p => |(cres p q : ℝ)| ≤ H + 1) (f := w)
      have hnear : (∑ p ∈ near, w p) ≤ (near.card : ℝ) := by
        calc
          (∑ p ∈ near, w p) ≤ ∑ _p ∈ near, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro p hp
            have hpE := (Finset.mem_filter.mp hp).1
            have hp_pos : 0 < p := (hprime p hpE).pos
            exact factorSum_norm_le_one _ _ _ hp_pos
          _ = (near.card : ℝ) := by simp
      have hfar : (∑ p ∈ E.filter (fun p => ¬ |(cres p q : ℝ)| ≤ H + 1), w p)
          ≤ (E.card : ℝ) * ρ := by
        calc
          (∑ p ∈ E.filter (fun p => ¬ |(cres p q : ℝ)| ≤ H + 1), w p)
              ≤ ∑ _p ∈ E.filter (fun p => ¬ |(cres p q : ℝ)| ≤ H + 1), ρ := by
                apply Finset.sum_le_sum
                intro p hp
                have hpE := (Finset.mem_filter.mp hp).1
                have hp_not : ¬ |(cres p q : ℝ)| ≤ H + 1 := (Finset.mem_filter.mp hp).2
                have hbig : H + 1 < |(cres p q : ℝ)| := lt_of_not_ge hp_not
                have hbig' : H + 1 < |(cres p (j * n) : ℝ)| := by
                  have habs := cres_abs_abs_real (hprime p hpE).pos (j * n)
                  calc
                    H + 1 < |(cres p q : ℝ)| := hbig
                    _ = |(cres p (|j * n|) : ℝ)| := by dsimp [q]
                    _ = |(cres p (j * n) : ℝ)| := habs
                have hp_pos : 0 < p := (hprime p hpE).pos
                have hres : (m : ℝ) * (Q : ℝ) * (L x) ^ 2 / ρ + 1 <
                    |(cres p (j * n) : ℝ)| := hbig'
                exact ap_factor_norm_le_rho x (hprime p hpE) hm (by omega) hLpos hρ0
                  (hUbig p hpE) (j * n) hres
          _ = ((E.filter (fun p => ¬ |(cres p q : ℝ)| ≤ H + 1)).card : ℝ) * ρ := by
                simp
          _ ≤ (E.card : ℝ) * ρ := by
                have hle : ((E.filter (fun p => ¬ |(cres p q : ℝ)| ≤ H + 1)).card : ℝ)
                    ≤ (E.card : ℝ) := by
                  exact_mod_cast Finset.card_filter_le _ _
                exact mul_le_mul_of_nonneg_right hle hρ0.le
      calc
        (∑ p ∈ E, w p)
            = (∑ p ∈ near, w p) +
                (∑ p ∈ E.filter (fun p => ¬ |(cres p q : ℝ)| ≤ H + 1), w p) := by
                  rw [hsplit]
        _ ≤ (near.card : ℝ) + (E.card : ℝ) * ρ := add_le_add hnear hfar
        _ ≤ ρ * (E.card : ℝ) + (E.card : ℝ) * ρ := by
              have : (near.card : ℝ) ≤ ρ * (E.card : ℝ) := le_of_lt hcountlt
              linarith
        _ = 2 * ρ * (E.card : ℝ) := by ring
    -- Compare the full product with the product over `P`.
    have hpoint : ∀ f ∈ injSamples E m,
        (∏ i : Fin m, ‖factorSum (f i) (U (f i)) (d i * n)‖) ≤
          ∏ i ∈ P, w (f i) := by
      intro f hf
      have hfE := (mem_injSamples_iff.mp hf).1
      calc
        (∏ i : Fin m, ‖factorSum (f i) (U (f i)) (d i * n)‖)
            ≤ ∏ i : Fin m, (if i ∈ P then w (f i) else (1 : ℝ)) := by
              apply Finset.prod_le_prod₀
              · intro i hi
                exact norm_nonneg _
              · intro i hi
                by_cases hmem : i ∈ P
                · have hdi : d i = j := (hP i).mp hmem
                  have hdi' : d i * n = j * n := by rw [hdi]
                  simp [hmem, w, hdi']
                · have hle1 : ‖factorSum (f i) (U (f i)) (d i * n)‖ ≤ 1 := by
                    have hp_pos : 0 < f i := (hprime _ (hfE i)).pos
                    exact factorSum_norm_le_one _ _ _ hp_pos
                  simp [hmem, hle1]
        _ = ∏ i ∈ P, w (f i) := Fintype.prod_ite_mem P (fun i => w (f i))
    have hsum_to_P : (1 / ((injSamples E m).card : ℝ)) *
        (∑ f ∈ injSamples E m,
          ∏ i : Fin m, ‖factorSum (f i) (U (f i)) (d i * n)‖)
        ≤ (1 / ((injSamples E m).card : ℝ)) *
            ∑ f ∈ injSamples E m, ∏ i ∈ P, w (f i) := by
      apply mul_le_mul_of_nonneg_left _
        (div_nonneg zero_le_one hcardRpos.le)
      apply Finset.sum_le_sum
      intro f hf
      exact hpoint f hf
    have hsubset := inj_avg_prod_subset_le E m P w hw_nonneg hEpos h2m
    have hBnonneg : 0 ≤ ∑ p ∈ E, w p := Finset.sum_nonneg hw_nonneg
    have hkm : P.card ≤ m := by
      calc P.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ P
        _ = m := by simp
    have htwo := subset_avg_two_level_le (N := E.card) (k := P.card) (m := m)
      (B := ∑ p ∈ E, w p) (ρ := ρ) hBnonneg hB hρ0.le hkm h2m hEpos
    have hcard_eq : ((injSamples E m).card : ℝ) = (E.card.descFactorial m : ℝ) := by
      have h := injSamples_card E m
      exact_mod_cast h
    calc
      (1 / ((injSamples E m).card : ℝ)) *
          (∑ f ∈ injSamples E m,
            ∏ i : Fin m, ‖factorSum (f i) (U (f i)) (d i * n)‖)
          ≤ (1 / ((injSamples E m).card : ℝ)) *
              ∑ f ∈ injSamples E m, ∏ i ∈ P, w (f i) := hsum_to_P
      _ ≤ (∑ p ∈ E, w p) ^ P.card * (E.card : ℝ) ^ (m - P.card) /
            ((E.card.descFactorial m : ℕ) : ℝ) := hsubset
      _ ≤ (2 * ρ) ^ P.card * 2 ^ m := htwo

end

end P312III
