import P312III.Thm2Aux
import P312III.Discrete41Main
import P312III.Statements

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

/-- Step box for the arithmetic-progression proof, indexed by `0 ≤ u i < U_i`
with actual step `w_i = u_i + 1 ∈ {1, …, U_i}`. -/
def wBox (x : ℝ) (m Q : ℕ) {k : ℕ} (f : Fin k → ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun i : Fin k => Finset.range (apStepCap x m Q (f i))

lemma wBox_card (x : ℝ) (m Q : ℕ) {k : ℕ} (f : Fin k → ℕ) :
    (wBox x m Q f).card = ∏ i : Fin k, apStepCap x m Q (f i) := by
  unfold wBox
  rw [Fintype.card_piFinset]
  simp

lemma wBox_card_pos (x : ℝ) (m Q : ℕ) {k : ℕ} (f : Fin k → ℕ)
    (hU : ∀ i, 0 < apStepCap x m Q (f i)) :
    0 < (wBox x m Q f).card := by
  rw [wBox_card]
  exact Finset.prod_pos (fun i _ => hU i)

/-- Signed linear combination of the actual steps `w_i = u_i + 1`. -/
def apDiffSum {k : ℕ} (f : Fin k → ℕ) (d : Fin k → ℤ) (u : Fin k → ℕ) : ℝ :=
  ∑ i : Fin k, (((d i * ((u i + 1 : ℕ) : ℤ) : ℤ) : ℝ) / (f i : ℝ))

lemma mem_wBox_iff {x : ℝ} {m Q k : ℕ} {f : Fin k → ℕ} {u : Fin k → ℕ} :
    u ∈ wBox x m Q f ↔ ∀ i, u i < apStepCap x m Q (f i) := by
  unfold wBox
  simp [Fintype.mem_piFinset]

/-- Auxiliary exponential sum over `v ∈ range U` for frequency `κ`. -/
def phaseRange (p U : ℕ) (κ : ℝ) : ℂ :=
  ∑ v ∈ Finset.range U, cphase ((κ * (v : ℝ)) / (p : ℝ))

lemma phaseRange_shift (p U : ℕ) (κ : ℝ) :
    (∑ v ∈ Finset.range U, cphase ((κ * ((v : ℝ) + 1)) / (p : ℝ))) =
      cphase (κ / (p : ℝ)) * phaseRange p U κ := by
  unfold phaseRange
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [← cphase_add]
  congr 1
  ring

/-- Norm of the averaged characteristic function over the step box factors into
single-prime Fourier factors. -/
lemma norm_avgChar_wBox (x : ℝ) (m Q : ℕ) {k : ℕ} (f : Fin k → ℕ)
    (d : Fin k → ℤ) (n : ℤ)
    (hp : ∀ i, 0 < f i) (hU : ∀ i, 0 < apStepCap x m Q (f i)) :
    ‖avgChar (wBox x m Q f) (apDiffSum f d) n‖ =
      ∏ i : Fin k, ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖ := by
  classical
  let U : Fin k → ℕ := fun i => apStepCap x m Q (f i)
  have hUpos : ∀ i, 0 < U i := hU
  have hcardpos : 0 < (wBox x m Q f).card := wBox_card_pos x m Q f hU
  have hcardRpos : (0 : ℝ) < ((wBox x m Q f).card : ℝ) := by exact_mod_cast hcardpos
  have hcardU : ((wBox x m Q f).card : ℝ) = ∏ i : Fin k, (U i : ℝ) := by
    rw [wBox_card]
    push_cast
    rfl
  let κ : Fin k → ℝ := fun i => ((d i * n : ℤ) : ℝ)
  -- Factor the unnormalised exponential sum over the product box.
  have hsum_eq : (∑ u ∈ wBox x m Q f, cphase ((n : ℝ) * apDiffSum f d u)) =
      ∏ i : Fin k, ∑ v ∈ Finset.range (U i),
        cphase ((κ i * ((v : ℝ) + 1)) / (f i : ℝ)) := by
    calc
      (∑ u ∈ wBox x m Q f, cphase ((n : ℝ) * apDiffSum f d u))
          = ∑ u ∈ Fintype.piFinset (fun i : Fin k => Finset.range (U i)),
              ∏ i : Fin k, cphase ((κ i * ((u i : ℝ) + 1)) / (f i : ℝ)) := by
                unfold wBox
                apply Finset.sum_congr rfl
                intro u hu
                unfold apDiffSum
                rw [Finset.mul_sum, cphase_sum]
                apply Finset.prod_congr rfl
                intro i hi
                congr 1
                dsimp [κ]
                push_cast
                ring
      _ = ∏ i : Fin k, ∑ v ∈ Finset.range (U i),
              cphase ((κ i * ((v : ℝ) + 1)) / (f i : ℝ)) := by
                exact (Finset.prod_univ_sum
                  (t := fun i : Fin k => Finset.range (U i))
                  (f := fun i v => cphase ((κ i * ((v : ℝ) + 1)) / (f i : ℝ)))).symm
  -- Each single-coordinate sum has norm `U i * ||factorSum||`.
  have hfac (i : Fin k) :
      ‖∑ v ∈ Finset.range (U i), cphase ((κ i * ((v : ℝ) + 1)) / (f i : ℝ))‖ =
        (U i : ℝ) * ‖factorSum (f i) (U i) (d i * n)‖ := by
    have hshift : (∑ v ∈ Finset.range (U i), cphase ((κ i * ((v : ℝ) + 1)) / (f i : ℝ))) =
        cphase (κ i / (f i : ℝ)) * phaseRange (f i) (U i) (κ i) := by
      dsimp [phaseRange]
      exact phaseRange_shift (f i) (U i) (κ i)
    rw [hshift, norm_mul, cphase_norm, one_mul]
    dsimp [phaseRange]
    have hS_eq : (∑ v ∈ Finset.range (U i), cphase ((κ i * (v : ℝ)) / (f i : ℝ))) =
        (((U i : ℝ) : ℂ)) * factorSum (f i) (U i) (d i * n) := by
      unfold factorSum
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      have hscalar : ((U i : ℝ) : ℂ) * (((1 : ℝ) / (U i : ℝ) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul]
        have hreal : (U i : ℝ) * (1 / (U i : ℝ)) = 1 := by
          field_simp [show (U i : ℝ) ≠ 0 by exact_mod_cast (ne_of_gt (hU i))]
        rw [hreal]
        norm_num
      rw [← mul_assoc, hscalar, one_mul]
    rw [hS_eq, norm_mul]
    have hUnorm : ‖(((U i : ℝ) : ℂ))‖ = (U i : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      positivity
    rw [hUnorm]
  -- Normalize and multiply out.
  unfold avgChar
  rw [norm_mul]
  have hconst_norm : ‖((((((wBox x m Q f).card : ℝ))⁻¹ : ℝ) : ℂ))‖ =
      ((wBox x m Q f).card : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    positivity
  rw [hconst_norm, hsum_eq, norm_prod]
  have hprod : (∏ i : Fin k, ‖∑ v ∈ Finset.range (U i),
        cphase ((κ i * ((v : ℝ) + 1)) / (f i : ℝ))‖) =
      (∏ i : Fin k, (U i : ℝ)) *
        ∏ i : Fin k, ‖factorSum (f i) (U i) (d i * n)‖ := by
    calc
      (∏ i : Fin k, ‖∑ v ∈ Finset.range (U i),
          cphase ((κ i * ((v : ℝ) + 1)) / (f i : ℝ))‖)
          = ∏ i : Fin k, ((U i : ℝ) * ‖factorSum (f i) (U i) (d i * n)‖) := by
              apply Finset.prod_congr rfl
              intro i hi
              exact hfac i
      _ = (∏ i : Fin k, (U i : ℝ)) *
            ∏ i : Fin k, ‖factorSum (f i) (U i) (d i * n)‖ := by
              rw [Finset.prod_mul_distrib]
  rw [hprod, hcardU]
  have hCpos : 0 < ∏ i : Fin k, (U i : ℝ) := by
    apply Finset.prod_pos
    intro i hi
    exact_mod_cast hU i
  have hCne : (∏ i : Fin k, (U i : ℝ)) ≠ 0 := hCpos.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hCne, one_mul]

/-- Fejér bound for the averaged collision probability of a fixed difference
vector over the random step box. -/
lemma ap_w_prob_le (x : ℝ) (m Q : ℕ) {k : ℕ} (f : Fin k → ℕ)
    (d : Fin k → ℤ)
    (hp : ∀ i, 0 < f i) (hU : ∀ i, 0 < apStepCap x m Q (f i))
    (h : ℝ) (hh : 0 ≤ h) {K : ℕ} (hK : 0 < K) (hKh : (K : ℝ) * h ≤ 1 / 32) :
    ((((wBox x m Q f).filter (fun u => |apDiffSum f d u| ≤ h)).card : ℝ) /
        ((wBox x m Q f).card : ℝ)) ≤
      (4 / (K : ℝ)) *
        ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          ∏ i : Fin k, ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖ := by
  classical
  have hcardpos : 0 < (wBox x m Q f).card := wBox_card_pos x m Q f hU
  have hbase := finite_fejer_prob_bound (Ω := wBox x m Q f) hcardpos
    (apDiffSum f d) h 0 hK hh hKh
  have hfilter : ((wBox x m Q f).filter fun u => |apDiffSum f d u| ≤ h) =
      ((wBox x m Q f).filter fun u => |apDiffSum f d u - 0| ≤ h) := by
    apply Finset.filter_congr
    intro u hu
    simp
  rw [hfilter]
  have hnorm (n : ℤ) :
      ‖avgChar (wBox x m Q f) (apDiffSum f d) n‖ =
        ∏ i : Fin k, ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖ :=
    norm_avgChar_wBox x m Q f d n hp hU
  have hsum_eq : (∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      ‖avgChar (wBox x m Q f) (apDiffSum f d) n‖) =
      ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        ∏ i : Fin k, ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖ := by
    apply Finset.sum_congr rfl
    intro n hn
    exact hnorm n
  simpa [hsum_eq] using hbase

/-- A prime with large centered residue contributes at most `ρ` to the
step-box Fourier factor when `H = m Q L² / ρ`. -/
lemma ap_factor_norm_le_rho (x : ℝ) {m Q p : ℕ} {ρ : ℝ}
    (hp : p.Prime) (hm : 0 < m) (hQ : 0 < Q) (hL : 0 < L x)
    (hρ : 0 < ρ)
    (hbigU : 2 ≤ (p : ℝ) / ((m : ℝ) * (Q : ℝ) * (L x) ^ 2))
    (n : ℤ)
    (hres : (m : ℝ) * (Q : ℝ) * (L x) ^ 2 / ρ + 1 < |(cres p n : ℝ)|) :
    ‖factorSum p (apStepCap x m Q p) n‖ ≤ ρ := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hQR : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hmQ : 0 < (m : ℝ) * (Q : ℝ) * (L x) ^ 2 := by positivity
  let a : ℝ := (p : ℝ) / ((m : ℝ) * (Q : ℝ) * (L x) ^ 2)
  let U : ℕ := apStepCap x m Q p
  have hUeq : (U : ℝ) = (⌊a⌋₊ : ℝ) := by rfl
  have ha2 : 2 ≤ a := hbigU
  have hlt_floor : a < (U : ℝ) + 1 := by
    rw [hUeq]
    exact Nat.lt_floor_add_one a
  have hUpos : 0 < U := by
    have hUge : 1 ≤ (U : ℝ) := by linarith
    exact_mod_cast hUge
  have hU_half : a / 2 ≤ (U : ℝ) := by linarith
  have hU_lower : (p : ℝ) / (2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2) ≤ (U : ℝ) := by
    have hhalf : a / 2 = (p : ℝ) / (2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2) := by
      dsimp [a]
      field_simp [hmQ.ne']
    linarith
  have hrespos : 0 < |(cres p n : ℝ)| := by
    have : 0 < (m : ℝ) * (Q : ℝ) * (L x) ^ 2 / ρ := by positivity
    linarith
  have hne : cres p n ≠ 0 := by
    intro h0
    rw [h0] at hrespos
    simp at hrespos
  have hbound := factorSum_norm_le_inv p U n hp.pos hUpos hne
  calc
    ‖factorSum p U n‖ ≤ (p : ℝ) / (2 * (U : ℝ) * |(cres p n : ℝ)|) := hbound
    _ ≤ (p : ℝ) / (2 * ((p : ℝ) / (2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2)) *
          |(cres p n : ℝ)|) := by
          apply div_le_div_of_nonneg_left hpR.le
          · positivity
          · apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            apply mul_le_mul_of_nonneg_left hU_lower (by norm_num)
    _ = ((m : ℝ) * (Q : ℝ) * (L x) ^ 2) / |(cres p n : ℝ)| := by
          field_simp [hpR.ne', abs_nonneg]
    _ ≤ ρ := by
          rw [div_le_iff₀ hrespos]
          have h1 : (m : ℝ) * (Q : ℝ) * (L x) ^ 2 / ρ < |(cres p n : ℝ)| := by linarith
          have := mul_lt_mul_of_pos_left h1 hρ
          field_simp [hρ.ne'] at this
          linarith

/-- Crude subset-product average bound over injective samples. -/
lemma inj_avg_prod_subset_le (E : Finset ℕ) (m : ℕ) (P : Finset (Fin m))
    (w : ℕ → ℝ) (hw : ∀ p ∈ E, 0 ≤ w p)
    (hE : 0 < E.card) (h2m : 2 * m ≤ E.card) :
    (1 / ((injSamples E m).card : ℝ)) *
        (∑ f ∈ injSamples E m, ∏ i ∈ P, w (f i)) ≤
      (∑ p ∈ E, w p) ^ P.card * (E.card : ℝ) ^ (m - P.card) /
        ((E.card.descFactorial m : ℕ) : ℝ) := by
  classical
  have hcardpos : 0 < (injSamples E m).card :=
    injSamples_card_pos_of_two_mul_le E m hE h2m
  have hcardRpos : (0 : ℝ) < (injSamples E m).card := by exact_mod_cast hcardpos
  -- Step 1: extend the sum from injective tuples to all tuples in `samples`.
  have hsum_le : (∑ f ∈ injSamples E m, ∏ i ∈ P, w (f i)) ≤
      ∑ f ∈ samples E m, ∏ i ∈ P, w (f i) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (injSamples_subset_samples E m) ?_
    intro f hf _
    have hmem := mem_samples_iff.mp hf
    exact Finset.prod_nonneg (fun i hi => hw (f i) (hmem i))
  -- Step 2: factor the sum over all tuples.
  have hprod_eq : (∑ f ∈ samples E m, ∏ i ∈ P, w (f i)) =
      (∑ p ∈ E, w p) ^ P.card * (E.card : ℝ) ^ (m - P.card) := by
    have h1 : (∑ f ∈ samples E m, ∏ i ∈ P, w (f i)) =
        ∑ f ∈ samples E m, ∏ i : Fin m, (if i ∈ P then w (f i) else (1 : ℝ)) := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [show (∏ i : Fin m, (if i ∈ P then w (f i) else (1 : ℝ))) =
          ∏ i ∈ P, w (f i) from
        (Fintype.prod_ite_mem P (fun i => w (f i)))]
    rw [h1]
    have hstep : (∑ f ∈ samples E m, ∏ i : Fin m, (if i ∈ P then w (f i) else (1 : ℝ))) =
        ∏ i : Fin m, ∑ p ∈ E, (if i ∈ P then w p else (1 : ℝ)) := by
      unfold samples
      exact (Finset.prod_univ_sum
        (t := fun _ : Fin m => E)
        (f := fun i p => if i ∈ P then w p else (1 : ℝ))).symm
    rw [hstep]
    have hfac (i : Fin m) :
        (∑ p ∈ E, (if i ∈ P then w p else (1 : ℝ))) =
          if i ∈ P then (∑ p ∈ E, w p) else (E.card : ℝ) := by
      by_cases hi : i ∈ P
      · simp [hi]
      · simp [hi]
    calc
      (∏ i : Fin m, ∑ p ∈ E, (if i ∈ P then w p else (1 : ℝ)))
          = ∏ i : Fin m, (if i ∈ P then (∑ p ∈ E, w p) else (E.card : ℝ)) := by
              apply Finset.prod_congr rfl
              intro i hi
              exact hfac i
      _ = (∏ i ∈ P, (∑ p ∈ E, w p)) *
            ∏ i ∈ (Finset.univ.filter fun i : Fin m => ¬ i ∈ P), (E.card : ℝ) := by
              have hsplit := Finset.prod_filter_mul_prod_filter_not
                (s := (Finset.univ : Finset (Fin m)))
                (p := fun i => i ∈ P)
                (f := fun i => if i ∈ P then (∑ p ∈ E, w p) else (E.card : ℝ))
              calc
                (∏ i : Fin m, if i ∈ P then (∑ p ∈ E, w p) else (E.card : ℝ))
                    = (∏ i ∈ (Finset.univ.filter fun i : Fin m => i ∈ P),
                          (if i ∈ P then (∑ p ∈ E, w p) else (E.card : ℝ))) *
                       ∏ i ∈ (Finset.univ.filter fun i : Fin m => ¬ i ∈ P),
                          (if i ∈ P then (∑ p ∈ E, w p) else (E.card : ℝ)) := hsplit.symm
                _ = (∏ i ∈ (Finset.univ.filter fun i : Fin m => i ∈ P),
                          (∑ p ∈ E, w p)) *
                       ∏ i ∈ (Finset.univ.filter fun i : Fin m => ¬ i ∈ P),
                          (E.card : ℝ) := by
                      congr 1
                      · apply Finset.prod_congr rfl
                        intro i hi
                        have hmem : i ∈ P := (Finset.mem_filter.mp hi).2
                        simp [hmem]
                      · apply Finset.prod_congr rfl
                        intro i hi
                        have hmem : ¬ i ∈ P := (Finset.mem_filter.mp hi).2
                        simp [hmem]
                _ = (∏ i ∈ P, (∑ p ∈ E, w p)) *
                       ∏ i ∈ (Finset.univ.filter fun i : Fin m => ¬ i ∈ P),
                          (E.card : ℝ) := by
                      have hfilterP : (Finset.univ.filter fun i : Fin m => i ∈ P) = P := by
                        ext i
                        simp
                      rw [hfilterP]
      _ = (∑ p ∈ E, w p) ^ P.card * (E.card : ℝ) ^ (m - P.card) := by
              have hcardNot : (Finset.univ.filter fun i : Fin m => ¬ i ∈ P).card =
                  m - P.card := by
                have hsum := Finset.card_filter_add_card_filter_not
                  (s := (Finset.univ : Finset (Fin m))) (p := fun i => i ∈ P)
                have hfilterP : (Finset.univ.filter fun i : Fin m => i ∈ P) = P := by
                  ext i
                  simp
                rw [hfilterP] at hsum
                simp only [Finset.card_univ, Fintype.card_fin] at hsum
                omega
              rw [Finset.prod_const, Finset.prod_const, hcardNot]
  have hcardpos : 0 < (injSamples E m).card :=
    injSamples_card_pos_of_two_mul_le E m hE h2m
  have hNatpos : 0 < E.card.descFactorial m := by
    rw [← injSamples_card]
    exact hcardpos
  have hdescposR : (0 : ℝ) < ((E.card.descFactorial m : ℕ) : ℝ) := by
    exact_mod_cast hNatpos
  have hmain : (∑ f ∈ injSamples E m, ∏ i ∈ P, w (f i)) ≤
      (∑ p ∈ E, w p) ^ P.card * (E.card : ℝ) ^ (m - P.card) :=
    hsum_le.trans_eq hprod_eq
  rw [injSamples_card]
  calc
    (1 / ((E.card.descFactorial m : ℕ) : ℝ)) *
        (∑ f ∈ injSamples E m, ∏ i ∈ P, w (f i))
        ≤ (1 / ((E.card.descFactorial m : ℕ) : ℝ)) *
            ((∑ p ∈ E, w p) ^ P.card * (E.card : ℝ) ^ (m - P.card)) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = (∑ p ∈ E, w p) ^ P.card * (E.card : ℝ) ^ (m - P.card) /
          ((E.card.descFactorial m : ℕ) : ℝ) := by ring

end

end P312III
