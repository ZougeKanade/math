import P312III.FejerBound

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

/-- Average characteristic value on an arbitrary finite sample space. -/
def avgChar {α : Type} (Ω : Finset α) (X : α → ℝ) (n : ℤ) : ℂ :=
  ((((Ω.card : ℝ)⁻¹ : ℝ) : ℂ)) * ∑ u ∈ Ω, cphase ((n : ℝ) * X u)

/-- Real average over an arbitrary finite sample space. -/
def empAvgR {α : Type} (Ω : Finset α) (f : α → ℝ) : ℝ :=
  (((Ω.card : ℝ)⁻¹)) * ∑ u ∈ Ω, f u

lemma avgChar_card_eq {α : Type} (Ω : Finset α) (X : α → ℝ) (n : ℤ)
    (hC : 0 < Ω.card) :
    (∑ u ∈ Ω, cphase ((n : ℝ) * X u)) =
      ((Ω.card : ℝ) : ℂ) * avgChar Ω X n := by
  unfold avgChar
  let Cc : ℂ := ((Ω.card : ℝ) : ℂ)
  have hCpos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hC
  have hne : Cc ≠ 0 := by
    dsimp [Cc]
    exact Complex.ofReal_ne_zero.mpr hCpos.ne'
  have hcancel : Cc * ((((Ω.card : ℝ)⁻¹ : ℝ) : ℂ)) = 1 := by
    calc
      Cc * ((((Ω.card : ℝ)⁻¹ : ℝ) : ℂ))
          = (((Ω.card : ℝ) : ℂ)) * ((((Ω.card : ℝ)⁻¹ : ℝ) : ℂ)) := rfl
      _ = (((Ω.card : ℝ) * (Ω.card : ℝ)⁻¹ : ℝ) : ℂ) := (Complex.ofReal_mul _ _).symm
      _ = 1 := by
            have hreal : (Ω.card : ℝ) * (Ω.card : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hCpos.ne'
            rw [hreal]
            norm_num
  rw [show ((((Ω.card : ℝ)⁻¹ : ℝ) : ℂ)) * ∑ u ∈ Ω, cphase ((n : ℝ) * X u) =
      ((((Ω.card : ℝ)⁻¹ : ℝ) : ℂ)) * ∑ u ∈ Ω, cphase ((n : ℝ) * X u) from rfl]
  calc
    (∑ u ∈ Ω, cphase ((n : ℝ) * X u)) = 1 * ∑ u ∈ Ω, cphase ((n : ℝ) * X u) := by ring
    _ = (Cc * ((((Ω.card : ℝ)⁻¹ : ℝ) : ℂ))) * ∑ u ∈ Ω, cphase ((n : ℝ) * X u) := by
          rw [hcancel]
    _ = Cc * (((((Ω.card : ℝ)⁻¹ : ℝ) : ℂ)) * ∑ u ∈ Ω, cphase ((n : ℝ) * X u)) := by ring

/-- Finite Fejér concentration bound for any finite real-valued sample space. -/
lemma finite_fejer_prob_bound {α : Type} [DecidableEq α] (Ω : Finset α)
    (hC : 0 < Ω.card) (X : α → ℝ) (h z : ℝ) {K : ℕ} (hK : 0 < K)
    (hh : 0 ≤ h) (hKh : (K : ℝ) * h ≤ 1 / 32) :
    (((Ω.filter fun u => |X u - z| ≤ h).card : ℝ) / (Ω.card : ℝ)) ≤
      (4 / (K : ℝ)) * ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖avgChar Ω X n‖ := by
  classical
  have hCpos : 0 < (Ω.card : ℝ) := by exact_mod_cast hC
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast hK
  -- Step 1: probability is bounded by the average of the Fejér kernel.
  have hprob : (((Ω.filter fun u => |X u - z| ≤ h).card : ℝ) / (Ω.card : ℝ)) ≤
      (4 / (K : ℝ)) * empAvgR Ω (fun u => fejerK K (X u - z)) := by
    have hcard_sum : ((Ω.filter fun u => |X u - z| ≤ h).card : ℝ) =
        ∑ u ∈ Ω, (if |X u - z| ≤ h then (1 : ℝ) else 0) := by
      rw [Finset.sum_boole]
    rw [hcard_sum]
    unfold empAvgR
    have hpt (u : α) (hu : u ∈ Ω) :
        (if |X u - z| ≤ h then (1 : ℝ) else 0) ≤
          (4 / (K : ℝ)) * fejerK K (X u - z) := by
      by_cases hle : |X u - z| ≤ h
      · have hif : (if |X u - z| ≤ h then (1 : ℝ) else 0) = 1 := by simp [hle]
        rw [hif]
        have hf := fejerK_lower hK hle hh hKh
        have h1 : (4 / (K : ℝ)) * ((K : ℝ) / 4) ≤
            (4 / (K : ℝ)) * fejerK K (X u - z) :=
          mul_le_mul_of_nonneg_left hf (by positivity)
        have h2 : (4 / (K : ℝ)) * ((K : ℝ) / 4) = 1 := by
          field_simp [hKpos.ne']
        linarith
      · have hif : (if |X u - z| ≤ h then (1 : ℝ) else 0) = 0 := by simp [hle]
        rw [hif]
        exact mul_nonneg (by positivity) (fejerK_nonneg K _)
    have hsum := sum_le_sum hpt
    calc
      (∑ u ∈ Ω, (if |X u - z| ≤ h then (1 : ℝ) else 0)) / (Ω.card : ℝ)
          = ((Ω.card : ℝ)⁻¹) * ∑ u ∈ Ω,
              (if |X u - z| ≤ h then (1 : ℝ) else 0) := by
            rw [div_eq_mul_inv, mul_comm]
      _ ≤ ((Ω.card : ℝ)⁻¹) * ∑ u ∈ Ω,
              (4 / (K : ℝ)) * fejerK K (X u - z) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (4 / (K : ℝ)) * (((Ω.card : ℝ)⁻¹) *
              ∑ u ∈ Ω, fejerK K (X u - z)) := by
            rw [← Finset.mul_sum]
            ring
  -- Step 2: average Fejér kernel bounded by characteristic sum.
  have havg : empAvgR Ω (fun u => fejerK K (X u - z)) ≤
      ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖avgChar Ω X n‖ := by
    let T : ℕ → ℕ → ℝ := fun i j => (i : ℝ) - (j : ℝ)
    let N : ℕ → ℕ → ℤ := fun i j => (i : ℤ) - (j : ℤ)
    let C : ℝ := (Ω.card : ℝ)
    have hCsum (n : ℤ) :
        (∑ u ∈ Ω, cphase ((n : ℝ) * X u)) = C * avgChar Ω X n := by
      dsimp [C]
      exact avgChar_card_eq Ω X n hC
    have hstep (u : α) :
        fejerK K (X u - z) =
          (1 / (K : ℝ)) * ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
            (cphase (-(T i j * z)) * cphase (T i j * X u)).re := by
      rw [fejerK_expand K (X u - z)]
      congr 1
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      have harg : T i j * (X u - z) = T i j * X u + (-(T i j * z)) := by ring
      rw [harg, cphase_add]
      congr 1
      ring
    have hinner (i j : ℕ) :
        C⁻¹ * (∑ u ∈ Ω, (cphase (-(T i j * z)) *
            cphase (T i j * X u)).re) =
          (cphase (-(T i j * z)) * avgChar Ω X (N i j)).re := by
      have hNcast : ((N i j : ℤ) : ℝ) = T i j := by simp [N, T]
      have hsum_c : (∑ u ∈ Ω, cphase (T i j * X u)) =
          C * avgChar Ω X (N i j) := by
        have h := hCsum (N i j)
        simpa [hNcast] using h
      have hre := box_re_mul_sum Ω (cphase (-(T i j * z)))
        (fun u => cphase (T i j * X u))
      rw [hre, hsum_c]
      have hcomm : cphase (-(T i j * z)) * (C * avgChar Ω X (N i j)) =
          C * (cphase (-(T i j * z)) * avgChar Ω X (N i j)) := by ring
      rw [hcomm]
      have hreC : (C * (cphase (-(T i j * z)) * avgChar Ω X (N i j))).re =
          C * (cphase (-(T i j * z)) * avgChar Ω X (N i j)).re := by
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, C]
      rw [hreC]
      dsimp [C]
      field_simp [hCpos.ne']
    have hexpand : empAvgR Ω (fun u => fejerK K (X u - z)) =
        (1 / (K : ℝ)) * ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
          (cphase (-(T i j * z)) * avgChar Ω X (N i j)).re := by
      dsimp [empAvgR, C] at hinner ⊢
      calc
        (Ω.card : ℝ)⁻¹ * ∑ u ∈ Ω, fejerK K (X u - z)
            = (Ω.card : ℝ)⁻¹ * ∑ u ∈ Ω,
                (1 / (K : ℝ)) * ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
                  (cphase (-(T i j * z)) * cphase (T i j * X u)).re := by
              congr 1
              apply sum_congr rfl
              intro u hu
              exact hstep u
        _ = (1 / (K : ℝ)) * ((Ω.card : ℝ)⁻¹ * ∑ u ∈ Ω,
                ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
                  (cphase (-(T i j * z)) * cphase (T i j * X u)).re) := by
              rw [← Finset.mul_sum]
              ring
        _ = (1 / (K : ℝ)) * ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
                (cphase (-(T i j * z)) * avgChar Ω X (N i j)).re := by
              congr 1
              have hswap : (∑ u ∈ Ω, ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
                  (cphase (-(T i j * z)) * cphase (T i j * X u)).re) =
                  ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
                    ∑ u ∈ Ω, (cphase (-(T i j * z)) *
                      cphase (T i j * X u)).re := by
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
    have hbound1 :
        empAvgR Ω (fun u => fejerK K (X u - z)) ≤
          (1 / (K : ℝ)) * ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
            ‖avgChar Ω X (N i j)‖ := by
      rw [hexpand]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      calc
        (cphase (-(T i j * z)) * avgChar Ω X (N i j)).re
            ≤ ‖cphase (-(T i j * z)) * avgChar Ω X (N i j)‖ := Complex.re_le_norm _
        _ = ‖avgChar Ω X (N i j)‖ := by rw [norm_mul, cphase_norm, one_mul]
    have hdiff_le (i : ℕ) (hi : i ∈ Finset.range K) :
        (∑ j ∈ Finset.range K, ‖avgChar Ω X (N i j)‖) ≤
          ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖avgChar Ω X n‖ := by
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
      have hsum_image : (∑ j ∈ Finset.range K, ‖avgChar Ω X (f j)‖) =
          ∑ n ∈ (Finset.range K).image f, ‖avgChar Ω X n‖ := by
        rw [Finset.sum_image hinj]
      rw [hsum_image]
      apply sum_le_sum_of_subset_of_nonneg himage_sub
      intro n hn _
      exact norm_nonneg _
    have hbound2 :
        (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
            ‖avgChar Ω X (N i j)‖) ≤
          (K : ℝ) * ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖avgChar Ω X n‖ := by
      calc
        (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
            ‖avgChar Ω X (N i j)‖)
            ≤ ∑ _i ∈ Finset.range K,
                ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖avgChar Ω X n‖ := by
              apply sum_le_sum
              intro i hi
              exact hdiff_le i hi
        _ = (K : ℝ) * ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖avgChar Ω X n‖ := by
              simp
    have hfinal : (1 / (K : ℝ)) *
        (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
          ‖avgChar Ω X (N i j)‖) ≤
        ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖avgChar Ω X n‖ := by
      calc
        (1 / (K : ℝ)) * (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
            ‖avgChar Ω X (N i j)‖)
            ≤ (1 / (K : ℝ)) * ((K : ℝ) *
                ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖avgChar Ω X n‖) :=
              mul_le_mul_of_nonneg_left hbound2 (by positivity)
        _ = ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖avgChar Ω X n‖ := by
              field_simp [hKpos.ne']
    exact hbound1.trans hfinal
  exact hprob.trans (mul_le_mul_of_nonneg_left havg (by positivity))

end

end P312III
