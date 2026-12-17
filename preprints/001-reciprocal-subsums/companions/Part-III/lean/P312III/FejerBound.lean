import P312III.BoxFourier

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

lemma conj_cphase (y : ℝ) : starRingEnd ℂ (cphase y) = cphase (-y) := by
  unfold cphase
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Double-sum expansion of the Fejér kernel. -/
lemma fejerK_expand (K : ℕ) (y : ℝ) :
    fejerK K y = (1 / (K : ℝ)) *
      ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K,
        (cphase (((a : ℝ) - (b : ℝ)) * y)).re := by
  let z : ℂ := cphase y
  have hw : geomSum (cphase y) K =
      ∑ a ∈ Finset.range K, cphase ((a : ℝ) * y) := by
    unfold geomSum
    apply sum_congr rfl
    intro a ha
    rw [cphase_nat_mul]
  have hconj : starRingEnd ℂ (geomSum (cphase y) K) =
      ∑ b ∈ Finset.range K, cphase (-((b : ℝ) * y)) := by
    rw [hw, map_sum (starRingEnd ℂ)]
    apply sum_congr rfl
    intro b hb
    rw [conj_cphase]
  have hmul : geomSum (cphase y) K * starRingEnd ℂ (geomSum (cphase y) K) =
      ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K,
        cphase (((a : ℝ) - (b : ℝ)) * y) := by
    rw [hconj, hw, Finset.sum_mul_sum]
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    rw [← cphase_add]
    congr 1
    ring
  have hnorm : ‖geomSum (cphase y) K‖ ^ 2 =
      ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K,
        (cphase (((a : ℝ) - (b : ℝ)) * y)).re := by
    have hmc := Complex.mul_conj' (geomSum (cphase y) K)
    have hreal : ‖geomSum (cphase y) K‖ ^ 2 =
        (geomSum (cphase y) K * starRingEnd ℂ (geomSum (cphase y) K)).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [hreal, hmul]
    simp [Complex.re_sum]
  unfold fejerK
  rw [hnorm]

/-- Real average over the product box. -/
def boxAvgR (x a : ℝ) (S : Finset ℕ) (f : (S → ℕ) → ℝ) : ℝ :=
  (((box x a S).card : ℝ)⁻¹) * ∑ u ∈ box x a S, f u

lemma box_re_sum_complex {α : Type} (s : Finset α) (f : α → ℂ) :
    (∑ u ∈ s, f u).re = ∑ u ∈ s, (f u).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha, Complex.add_re, ih]

lemma box_re_mul_sum {α : Type} (s : Finset α) (w : ℂ) (g : α → ℂ) :
    ∑ u ∈ s, (w * g u).re = (w * ∑ u ∈ s, g u).re := by
  rw [Finset.mul_sum, box_re_sum_complex]

lemma boxAvgC_eq_char (x a : ℝ) (S : Finset ℕ) (n : ℤ) :
    boxAvgC x a S (fun u => cphase ((n : ℝ) * boxSum S u)) = boxChar x a S n :=
  box_avg_phase x a S n

/-- Fejér average bound by the sum of box characteristic values. -/
lemma box_fejer_avg_le_charSum (x a z : ℝ) (S : Finset ℕ) {K : ℕ} (hK : 0 < K) :
    boxAvgR x a S (fun u => fejerK K (boxSum S u - z)) ≤
      ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖boxChar x a S n‖ := by
  classical
  let T : ℕ → ℕ → ℝ := fun i j => (i : ℝ) - (j : ℝ)
  let N : ℕ → ℕ → ℤ := fun i j => (i : ℤ) - (j : ℤ)
  let C : ℝ := ((box x a S).card : ℝ)
  have hCpos : 0 < C := by
    dsimp [C]
    exact_mod_cast box_card_pos_fourier x a S
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast hK
  -- The averaged Fejér kernel expanded as a double sum.
  have hfejer_avg : boxAvgR x a S (fun u => fejerK K (boxSum S u - z)) =
      (1 / (K : ℝ)) * ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
        (cphase (-(T i j * z)) * boxChar x a S (N i j)).re := by
    have hCsum (n : ℤ) :
        (∑ u ∈ box x a S, cphase ((n : ℝ) * boxSum S u)) =
          C * boxChar x a S n := by
      have h := boxAvgC_eq_char x a S n
      unfold boxAvgC at h
      let Cc : ℂ := (C : ℂ)
      have hCne : Cc ≠ 0 := by
        dsimp [Cc]
        exact Complex.ofReal_ne_zero.mpr hCpos.ne'
      have hmul := congrArg (fun w => Cc * w) h
      rw [← mul_assoc] at hmul
      have hcancel : Cc * (((C⁻¹ : ℝ) : ℂ)) = 1 := by
        dsimp [Cc]
        rw [← Complex.ofReal_mul]
        have : C * C⁻¹ = (1 : ℝ) := mul_inv_cancel₀ hCpos.ne'
        rw [this]
        norm_num
      rw [hcancel, one_mul] at hmul
      exact hmul
    have hstep (u : S → ℕ) :
        fejerK K (boxSum S u - z) =
          (1 / (K : ℝ)) * ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
            (cphase (-(T i j * z)) * cphase (T i j * boxSum S u)).re := by
      rw [fejerK_expand K (boxSum S u - z)]
      congr 1
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      have harg : T i j * (boxSum S u - z) =
          T i j * boxSum S u + (-(T i j * z)) := by ring
      rw [harg, cphase_add]
      congr 1
      ring
    have hinner (i j : ℕ) :
        C⁻¹ * (∑ u ∈ box x a S,
            (cphase (-(T i j * z)) * cphase (T i j * boxSum S u)).re) =
          (cphase (-(T i j * z)) * boxChar x a S (N i j)).re := by
      have hNcast : ((N i j : ℤ) : ℝ) = T i j := by simp [N, T]
      have hsum_c :
          (∑ u ∈ box x a S, cphase (T i j * boxSum S u)) =
            C * boxChar x a S (N i j) := by
        have h := hCsum (N i j)
        simpa [hNcast] using h
      have hre := box_re_mul_sum (box x a S)
        (cphase (-(T i j * z))) (fun u => cphase (T i j * boxSum S u))
      rw [hre, hsum_c]
      have hcomm : cphase (-(T i j * z)) * (C * boxChar x a S (N i j)) =
          C * (cphase (-(T i j * z)) * boxChar x a S (N i j)) := by ring
      rw [hcomm]
      have hreC : (C * (cphase (-(T i j * z)) * boxChar x a S (N i j))).re =
          C * (cphase (-(T i j * z)) * boxChar x a S (N i j)).re := by
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, C]
      rw [hreC]
      field_simp [hCpos.ne']
    unfold boxAvgR
    calc
      C⁻¹ * ∑ u ∈ box x a S, fejerK K (boxSum S u - z)
          = C⁻¹ * ∑ u ∈ box x a S,
              (1 / (K : ℝ)) * ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
                (cphase (-(T i j * z)) * cphase (T i j * boxSum S u)).re := by
            congr 1
            apply sum_congr rfl
            intro u hu
            exact hstep u
      _ = C⁻¹ * ((1 / (K : ℝ)) * ∑ u ∈ box x a S,
              ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
                (cphase (-(T i j * z)) * cphase (T i j * boxSum S u)).re) := by
            congr 1
            rw [Finset.mul_sum]
      _ = (1 / (K : ℝ)) * (C⁻¹ * ∑ u ∈ box x a S,
              ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
                (cphase (-(T i j * z)) * cphase (T i j * boxSum S u)).re) := by ring
      _ = (1 / (K : ℝ)) * ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
              (cphase (-(T i j * z)) * boxChar x a S (N i j)).re := by
            congr 1
            have hswap : (∑ u ∈ box x a S,
                ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
                  (cphase (-(T i j * z)) * cphase (T i j * boxSum S u)).re) =
                ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
                  ∑ u ∈ box x a S,
                    (cphase (-(T i j * z)) * cphase (T i j * boxSum S u)).re := by
              rw [Finset.sum_comm]
              apply sum_congr rfl
              intro i hi
              rw [Finset.sum_comm]
            rw [hswap, Finset.mul_sum]
            apply sum_congr rfl
            intro i hi
            rw [Finset.mul_sum]
            apply sum_congr rfl
            intro j hj
            exact hinner i j
  -- Drop real parts and use symmetry of the character.
  have hre_le (i j : ℕ) :
      (cphase (-(T i j * z)) * boxChar x a S (N i j)).re ≤
        ‖boxChar x a S (N i j)‖ := by
    calc
      (cphase (-(T i j * z)) * boxChar x a S (N i j)).re
          ≤ ‖cphase (-(T i j * z)) * boxChar x a S (N i j)‖ := Complex.re_le_norm _
      _ = ‖boxChar x a S (N i j)‖ := by rw [norm_mul, cphase_norm, one_mul]
  have hbound1 :
      boxAvgR x a S (fun u => fejerK K (boxSum S u - z)) ≤
        (1 / (K : ℝ)) * ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
          ‖boxChar x a S (N i j)‖ := by
    rw [hfejer_avg]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    exact hre_le i j
  -- Difference indices lie in `[-K,K]`, and each has at most `K` preimages.
  have hdiff_le (i : ℕ) (hi : i ∈ Finset.range K) :
      (∑ j ∈ Finset.range K, ‖boxChar x a S (N i j)‖) ≤
        ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖boxChar x a S n‖ := by
    have hiK : i < K := Finset.mem_range.mp hi
    let f : ℕ → ℤ := fun j => N i j
    have hinj : Set.InjOn f (Finset.range K : Set ℕ) := by
      intro a ha b hb hab
      dsimp [f, N] at hab
      omega
    have himage_sub : (Finset.range K).image f ⊆ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
      intro n hn
      rw [Finset.mem_image] at hn
      obtain ⟨j, hj, rfl⟩ := hn
      have hjK : (j : ℤ) < (K : ℤ) := by exact_mod_cast Finset.mem_range.mp hj
      rw [Finset.mem_Icc]
      dsimp [f, N]
      constructor <;> omega
    have hsum_image : (∑ j ∈ Finset.range K, ‖boxChar x a S (f j)‖) =
        ∑ n ∈ (Finset.range K).image f, ‖boxChar x a S n‖ := by
      rw [Finset.sum_image hinj]
    rw [hsum_image]
    apply sum_le_sum_of_subset_of_nonneg himage_sub
    intro n hn _
    exact norm_nonneg _
  have hbound2 :
      (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
          ‖boxChar x a S (N i j)‖) ≤
        (K : ℝ) * ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖boxChar x a S n‖ := by
    calc
      (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
          ‖boxChar x a S (N i j)‖)
          ≤ ∑ _i ∈ Finset.range K,
              ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖boxChar x a S n‖ := by
            apply sum_le_sum
            intro i hi
            exact hdiff_le i hi
      _ = (K : ℝ) * ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖boxChar x a S n‖ := by
            simp
  have hfinal : (1 / (K : ℝ)) *
      (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
        ‖boxChar x a S (N i j)‖) ≤
      ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖boxChar x a S n‖ := by
    calc
      (1 / (K : ℝ)) * (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
          ‖boxChar x a S (N i j)‖)
          ≤ (1 / (K : ℝ)) * ((K : ℝ) *
              ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖boxChar x a S n‖) :=
            mul_le_mul_of_nonneg_left hbound2 (by positivity)
      _ = ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖boxChar x a S n‖ := by
            field_simp [hKpos.ne']
  exact hbound1.trans hfinal

lemma boxProb_eq_boxAvgR_indicator (x a h z : ℝ) (S : Finset ℕ) :
    boxProb x a S h z =
      boxAvgR x a S (fun u => if |boxSum S u - z| ≤ h then (1 : ℝ) else 0) := by
  classical
  unfold boxProb boxAvgR
  rw [Finset.sum_boole]
  ring

lemma boxProb_le_fejer_avg (x a h z : ℝ) (S : Finset ℕ) {K : ℕ} (hK : 0 < K)
    (hh : 0 ≤ h) (hKh : (K : ℝ) * h ≤ 1 / 32) :
    boxProb x a S h z ≤
      (4 / (K : ℝ)) * boxAvgR x a S (fun u => fejerK K (boxSum S u - z)) := by
  classical
  rw [boxProb_eq_boxAvgR_indicator]
  simp only [boxAvgR]
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast hK
  have hcardpos : 0 < (box x a S).card := box_card_pos_fourier x a S
  have hcardR : 0 < ((box x a S).card : ℝ) := by exact_mod_cast hcardpos
  have hpt (u : S → ℕ) (hu : u ∈ box x a S) :
      (if |boxSum S u - z| ≤ h then (1 : ℝ) else 0) ≤
        (4 / (K : ℝ)) * fejerK K (boxSum S u - z) := by
    by_cases hle : |boxSum S u - z| ≤ h
    · have hif : (if |boxSum S u - z| ≤ h then (1 : ℝ) else 0) = 1 := by simp [hle]
      rw [hif]
      have hf := fejerK_lower hK hle hh hKh
      have h1 : (4 / (K : ℝ)) * ((K : ℝ) / 4) ≤
          (4 / (K : ℝ)) * fejerK K (boxSum S u - z) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
      have h2 : (4 / (K : ℝ)) * ((K : ℝ) / 4) = 1 := by
        field_simp [hKpos.ne']
      linarith
    · have hif : (if |boxSum S u - z| ≤ h then (1 : ℝ) else 0) = 0 := by simp [hle]
      rw [hif]
      exact mul_nonneg (by positivity) (fejerK_nonneg K _)
  have hsum := sum_le_sum hpt
  calc
    (((box x a S).card : ℝ)⁻¹) *
        ∑ u ∈ box x a S, (if |boxSum S u - z| ≤ h then (1 : ℝ) else 0)
        ≤ (((box x a S).card : ℝ)⁻¹) *
            ∑ u ∈ box x a S, (4 / (K : ℝ)) * fejerK K (boxSum S u - z) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (4 / (K : ℝ)) * ((((box x a S).card : ℝ)⁻¹) *
            ∑ u ∈ box x a S, fejerK K (boxSum S u - z)) := by
          rw [← Finset.mul_sum]
          ring

/-- Combined Fejér bound: the box concentration probability is bounded by
`4/K` times the sum of absolute characteristic values on `[-K,K]`. -/
lemma boxProb_le_fourierSum (x a h z : ℝ) (S : Finset ℕ) {K : ℕ} (hK : 0 < K)
    (hh : 0 ≤ h) (hKh : (K : ℝ) * h ≤ 1 / 32) :
    boxProb x a S h z ≤
      (4 / (K : ℝ)) *
        ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖boxChar x a S n‖ := by
  have h1 := boxProb_le_fejer_avg x a h z S hK hh hKh
  have h2 := box_fejer_avg_le_charSum x a z S hK
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 / (K : ℝ))
  exact h1.trans h3

end

end P312III
