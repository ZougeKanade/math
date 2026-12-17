module

public import P312II.TailLinearBounds

/-! Remaining elementary estimates for the rank-iteration ratio in Thm 1.1. -/

@[expose] public section
open scoped BigOperators
namespace P312II
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

lemma iterDeg_le_Y_mul_exp_neg_ten {x : ℝ} (hbig : (200 : ℝ) ^ 4 ≤ L x)
    {i : ℕ} (hi : i ≤ tailIt x) :
    (iterDeg x i : ℝ) ≤ Y x * Real.exp (-(10 : ℝ) * (tailIt x : ℝ)) := by
  have hlog := log_iterDeg_tailIt_le_sub hbig hi
  have hLpos : 0 < L x := by nlinarith [hbig]
  have hd : 0 < (iterDeg x i : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one (iterDeg_pos hLpos i))
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hd] at hexp
  have hsplit : Real.exp (B x - 10 * (tailIt x : ℝ)) =
      Y x * Real.exp (-(10 : ℝ) * (tailIt x : ℝ)) := by
    rw [Y, ← Real.exp_add]
    congr 1
    ring
  rw [hsplit] at hexp
  exact hexp

lemma exp_two_tailIt_mul_thousand_le_Y {x : ℝ} (hbig : (200 : ℝ) ^ 4 ≤ L x)
    (hL1000 : 1000 ≤ L x) :
    (1000 : ℝ) * Real.exp (2 * (tailIt x : ℝ)) ≤ Y x := by
  obtain ⟨hk4, _hkell, _hkexp, _hkq, hB20⟩ := floor_k_basic' (x := x) hbig
  have hk4R : (4 : ℝ) ≤ (tailIt x : ℝ) := by exact_mod_cast hk4
  have hBnonneg : 0 ≤ B x := Real.sqrt_nonneg _
  have h2k : 2 * (tailIt x : ℝ) ≤ B x / 2 := by nlinarith [hB20, hk4R]
  have hexp_le : Real.exp (2 * (tailIt x : ℝ)) ≤ Real.exp (B x / 2) :=
    Real.exp_le_exp.mpr h2k
  have hsquare : Real.exp (B x / 2) * Real.exp (B x / 2) = Y x := by
    rw [← Real.exp_add, Y]
    congr 1
    ring
  have hlog1000 : Real.log 1000 ≤ (7 : ℝ) := by
    have hle : (1000 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1000) hle
    rw [Real.log_pow] at h
    norm_num at h ⊢
    nlinarith [log_two_bounds.1]
  have hBge7 : (7 : ℝ) ≤ B x / 2 := by nlinarith [hB20, hk4R]
  have hEge : (1000 : ℝ) ≤ Real.exp (B x / 2) := by
    have h := Real.exp_le_exp.mpr (hlog1000.trans hBge7)
    simpa [Real.exp_log (by norm_num : (0 : ℝ) < 1000)] using h
  have hmul := mul_le_mul hEge hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
  calc (1000 : ℝ) * Real.exp (2 * (tailIt x : ℝ))
      ≤ Real.exp (B x / 2) * Real.exp (B x / 2) := hmul
    _ = Y x := hsquare

lemma hratio_second_aux {x : ℝ} (hbig : (200 : ℝ) ^ 4 ≤ L x) (hL1000 : 1000 ≤ L x)
    {g : ℝ} (hg1 : 1 ≤ g) (hgdef : g = x / Y x) {i : ℕ} (hi : i < tailIt x) :
    40 * (Nat.ceil (10 * L x) : ℝ) *
        (Nat.ceil (7 * (iterDeg x i : ℝ) * g) : ℝ) *
        (1 + tailRatio x (Y x) (tailIt x) i) <
      128 * g * Y x / (2 : ℝ) ^ tailIt x := by
  set k : ℕ := tailIt x with hk
  obtain ⟨hk4, hkell, hkexp, hkq, hB20⟩ := floor_k_basic' (x := x) hbig
  have hLpos : 0 < L x := by nlinarith [hbig]
  have hL1 : 1 ≤ L x := by nlinarith [hbig]
  have hYpos : (0 : ℝ) < Y x := by rw [Y]; positivity
  have hP2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdpos : (0 : ℝ) < (iterDeg x i : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one (iterDeg_pos hLpos i))
  have hd1 : (1 : ℝ) ≤ (iterDeg x i : ℝ) := by exact_mod_cast iterDeg_pos hLpos i
  have hP2one : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hg0 : (0 : ℝ) ≤ g := by linarith
  have hNnonneg : (0 : ℝ) ≤ (Nat.ceil (10 * L x) : ℝ) := by positivity
  have hNle : (Nat.ceil (10 * L x) : ℝ) ≤ 11 * L x := by
    have hc := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 10 * L x)
    nlinarith
  have hn_nonneg : (0 : ℝ) ≤ (Nat.ceil (7 * (iterDeg x i : ℝ) * g) : ℝ) := by positivity
  have hn_upper : (Nat.ceil (7 * (iterDeg x i : ℝ) * g) : ℝ) ≤
      7 * (iterDeg x i : ℝ) * g + 1 := by
    have hc := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 7 * (iterDeg x i : ℝ) * g)
    linarith
  have hd_exp := iterDeg_le_Y_mul_exp_neg_ten (x := x) hbig (le_of_lt hi)
  have hP2exp := two_pow_le_exp_tailIt x
  have hNP : (Nat.ceil (10 * L x) : ℝ) * (2 : ℝ) ^ k ≤
      11 * L x * Real.exp (k : ℝ) := by
    exact mul_le_mul hNle hP2exp (by positivity) (by positivity)
  have hsimp : Real.exp (k : ℝ) * Real.exp (k : ℝ) * Real.exp (-(10 : ℝ) * (k : ℝ)) =
      Real.exp (-(8 : ℝ) * (k : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hneg8 : Real.exp (-(8 : ℝ) * (k : ℝ)) ≤ 1 / 1000 := by
    simpa [k] using exp_neg_eight_mul_le hk4
  have hNPd : 40 * (Nat.ceil (10 * L x) : ℝ) * (2 : ℝ) ^ k * (iterDeg x i : ℝ) ≤
      440 * (Y x / 1000) := by
    calc 40 * (Nat.ceil (10 * L x) : ℝ) * (2 : ℝ) ^ k * (iterDeg x i : ℝ)
        = 40 * ((Nat.ceil (10 * L x) : ℝ) * (2 : ℝ) ^ k) * (iterDeg x i : ℝ) := by ring
      _ ≤ 40 * (11 * L x * Real.exp (k : ℝ)) * (iterDeg x i : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNP (by norm_num)) hdpos.le
      _ = 440 * L x * Real.exp (k : ℝ) * (iterDeg x i : ℝ) := by ring
      _ ≤ 440 * Real.exp (k : ℝ) * Real.exp (k : ℝ) * (iterDeg x i : ℝ) := by gcongr
      _ ≤ 440 * Real.exp (k : ℝ) * Real.exp (k : ℝ) *
          (Y x * Real.exp (-(10 : ℝ) * (k : ℝ))) := by gcongr
      _ = 440 * (Real.exp (k : ℝ) * Real.exp (k : ℝ) *
          Real.exp (-(10 : ℝ) * (k : ℝ))) * Y x := by ring
      _ = 440 * Real.exp (-(8 : ℝ) * (k : ℝ)) * Y x := by rw [hsimp]
      _ ≤ 440 * (1 / 1000) * Y x := by gcongr
      _ = 440 * (Y x / 1000) := by ring
  have hNP2 : 40 * (Nat.ceil (10 * L x) : ℝ) * (2 : ℝ) ^ k ≤ 440 * (Y x / 1000) := by
    calc 40 * (Nat.ceil (10 * L x) : ℝ) * (2 : ℝ) ^ k =
        40 * ((Nat.ceil (10 * L x) : ℝ) * (2 : ℝ) ^ k) := by ring
      _ ≤ 40 * (11 * L x * Real.exp (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hNP (by norm_num)
      _ = 440 * L x * Real.exp (k : ℝ) := by ring
      _ ≤ 440 * Real.exp (k : ℝ) * Real.exp (k : ℝ) := by gcongr
      _ = 440 * Real.exp (2 * (k : ℝ)) := by
          rw [show 2 * (k : ℝ) = (k : ℝ) + (k : ℝ) by ring, Real.exp_add]
          ring
      _ ≤ 440 * (Y x / 1000) := by
          have h1000 := exp_two_tailIt_mul_thousand_le_Y (x := x) hbig hL1000
          nlinarith
  have hpart0 : 40 * (Nat.ceil (10 * L x) : ℝ) *
      (Nat.ceil (7 * (iterDeg x i : ℝ) * g) : ℝ) * (2 : ℝ) ^ k ≤ 4 * g * Y x := by
    have hbase : 40 * (Nat.ceil (10 * L x) : ℝ) * (7 * (iterDeg x i : ℝ) * g) *
        (2 : ℝ) ^ k = 7 * g * (40 * (Nat.ceil (10 * L x) : ℝ) * (2 : ℝ) ^ k *
          (iterDeg x i : ℝ)) := by ring
    have hA : 40 * (Nat.ceil (10 * L x) : ℝ) * (7 * (iterDeg x i : ℝ) * g) *
        (2 : ℝ) ^ k ≤ 7 * g * (440 * (Y x / 1000)) := by
      rw [hbase]
      exact mul_le_mul_of_nonneg_left hNPd (by positivity)
    have hBstep : 7 * g * (440 * (Y x / 1000)) = 3080 * g * Y x / 1000 := by ring
    have hstep : 40 * (Nat.ceil (10 * L x) : ℝ) *
        (Nat.ceil (7 * (iterDeg x i : ℝ) * g) : ℝ) * (2 : ℝ) ^ k ≤
        40 * (Nat.ceil (10 * L x) : ℝ) * (7 * (iterDeg x i : ℝ) * g + 1) *
          (2 : ℝ) ^ k := by gcongr
    have hexpand : 40 * (Nat.ceil (10 * L x) : ℝ) * (7 * (iterDeg x i : ℝ) * g + 1) *
        (2 : ℝ) ^ k =
        40 * (Nat.ceil (10 * L x) : ℝ) * (7 * (iterDeg x i : ℝ) * g) * (2 : ℝ) ^ k +
          40 * (Nat.ceil (10 * L x) : ℝ) * (2 : ℝ) ^ k := by ring
    rw [hexpand] at hstep
    have hYle : Y x ≤ g * Y x := by
      calc Y x = 1 * Y x := by ring
        _ ≤ g * Y x := mul_le_mul_of_nonneg_right hg1 hYpos.le
    have hA2 : 40 * (Nat.ceil (10 * L x) : ℝ) * (7 * (iterDeg x i : ℝ) * g) *
        (2 : ℝ) ^ k ≤ 3080 * g * Y x / 1000 := hA.trans_eq hBstep
    linarith [hA2, hNP2, hstep, hYle, hg1]
  have hPr : (2 : ℝ) ^ k * tailRatio x (Y x) k i =
      Y x / ((iterDeg x i : ℝ) * (L x) ^ 3 * (2 : ℝ) ^ k) := by
    dsimp [tailRatio]
    field_simp [hdpos.ne', hLpos.ne', hP2pos.ne']
    ring
  have hPr_le : (2 : ℝ) ^ k * tailRatio x (Y x) k i ≤ Y x / (L x) ^ 3 := by
    rw [hPr]
    have hdenge : L x ^ 3 ≤ (iterDeg x i : ℝ) * L x ^ 3 * (2 : ℝ) ^ k := by
      calc L x ^ 3 = 1 * L x ^ 3 * 1 := by ring
        _ ≤ (iterDeg x i : ℝ) * L x ^ 3 * (2 : ℝ) ^ k := by gcongr
    have hposden : 0 < (iterDeg x i : ℝ) * L x ^ 3 * (2 : ℝ) ^ k := by positivity
    have hinv0 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < L x ^ 3) hdenge
    have hinv : ((iterDeg x i : ℝ) * L x ^ 3 * (2 : ℝ) ^ k)⁻¹ ≤ (L x ^ 3)⁻¹ := by
      simpa [one_div] using hinv0
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv hYpos.le
  have hrpos : 0 < tailRatio x (Y x) k i := tailRatio_pos (x := x) (y := Y x) (k := k) (i := i) hYpos hLpos
  have hpart1 : 40 * (Nat.ceil (10 * L x) : ℝ) *
      (Nat.ceil (7 * (iterDeg x i : ℝ) * g) : ℝ) *
      ((2 : ℝ) ^ k * tailRatio x (Y x) k i) ≤ g * Y x := by
    have hEq1 : 40 * (Nat.ceil (10 * L x) : ℝ) *
        (Nat.ceil (7 * (iterDeg x i : ℝ) * g) : ℝ) *
        ((2 : ℝ) ^ k * tailRatio x (Y x) k i) =
        40 * (Nat.ceil (10 * L x) : ℝ) *
          ((Nat.ceil (7 * (iterDeg x i : ℝ) * g) : ℝ) / (iterDeg x i : ℝ)) *
          (Y x / ((L x) ^ 3 * (2 : ℝ) ^ k)) := by
      rw [hPr]
      field_simp [hdpos.ne', hLpos.ne', hP2pos.ne']
    have hindiv : 1 / (iterDeg x i : ℝ) ≤ 1 := by
      rw [div_le_one hdpos]
      exact hd1
    have hndiv : (Nat.ceil (7 * (iterDeg x i : ℝ) * g) : ℝ) / (iterDeg x i : ℝ) ≤
        7 * g + 1 := by
      have h1 := div_le_div_of_nonneg_right hn_upper hdpos.le
      have h2 : (7 * (iterDeg x i : ℝ) * g + 1) / (iterDeg x i : ℝ) =
          7 * g + 1 / (iterDeg x i : ℝ) := by
        field_simp [hdpos.ne']
      rw [h2] at h1
      linarith
    have hvaroy : Y x / ((L x) ^ 3 * (2 : ℝ) ^ k) ≤ Y x / (L x) ^ 3 := by
      have hdenle : (L x) ^ 3 ≤ (L x) ^ 3 * (2 : ℝ) ^ k := by
        calc (L x) ^ 3 = (L x) ^ 3 * 1 := by ring
          _ ≤ (L x) ^ 3 * (2 : ℝ) ^ k := by gcongr
      have hxi := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (L x) ^ 3) hdenle
      have hxi' : ((L x) ^ 3 * (2 : ℝ) ^ k)⁻¹ ≤ ((L x) ^ 3)⁻¹ := by
        simpa [one_div] using hxi
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hxi' hYpos.le
    have hc1 : 40 * (Nat.ceil (10 * L x) : ℝ) *
        ((Nat.ceil (7 * (iterDeg x i : ℝ) * g) : ℝ) / (iterDeg x i : ℝ)) *
        (Y x / ((L x) ^ 3 * (2 : ℝ) ^ k)) ≤
        40 * (Nat.ceil (10 * L x) : ℝ) *
          (7 * g + 1) *
          (Y x / ((L x) ^ 3 * (2 : ℝ) ^ k)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hndiv (by positivity)) (by positivity)
    have hc2 : 40 * (Nat.ceil (10 * L x) : ℝ) * (7 * g + 1) *
        (Y x / ((L x) ^ 3 * (2 : ℝ) ^ k)) ≤
        40 * (Nat.ceil (10 * L x) : ℝ) * (7 * g + 1) *
          (Y x / (L x) ^ 3) := by
      exact mul_le_mul_of_nonneg_left hvaroy (by positivity)
    have h7 : 7 * g + 1 ≤ 8 * g := by linarith [hg1]
    have hcoeff : 40 * (Nat.ceil (10 * L x) : ℝ) * (7 * g + 1) ≤
        40 * (11 * L x) * (8 * g) := by
      have hm := mul_le_mul hNle h7 (by positivity) (by positivity)
      calc 40 * (Nat.ceil (10 * L x) : ℝ) * (7 * g + 1) =
          40 * ((Nat.ceil (10 * L x) : ℝ) * (7 * g + 1)) := by ring
        _ ≤ 40 * ((11 * L x) * (8 * g)) := mul_le_mul_of_nonneg_left hm (by norm_num)
        _ = 40 * (11 * L x) * (8 * g) := by ring
    have hc3 : 40 * (Nat.ceil (10 * L x) : ℝ) * (7 * g + 1) *
        (Y x / (L x) ^ 3) ≤
        40 * (11 * L x) * (8 * g) * (Y x / (L x) ^ 3) := by
      exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    have hsimp2 : 40 * (11 * L x) * (8 * g) * (Y x / (L x) ^ 3) =
        ((3520 : ℝ) / (L x) ^ 2) * (g * Y x) := by
      field_simp [hLpos.ne']
      ring
    have hcoefle : ((3520 : ℝ) / (L x) ^ 2) ≤ 1 := by
      have hL2pos : (0 : ℝ) < (L x) ^ 2 := by positivity
      have hLsq : (1000 : ℝ) ^ 2 ≤ (L x) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hL1000 2
      rw [div_le_one hL2pos]
      norm_num at hLsq ⊢
      linarith
    calc 40 * (Nat.ceil (10 * L x) : ℝ) *
          (Nat.ceil (7 * (iterDeg x i : ℝ) * g) : ℝ) *
          ((2 : ℝ) ^ k * tailRatio x (Y x) k i)
        = 40 * (Nat.ceil (10 * L x) : ℝ) *
            ((Nat.ceil (7 * (iterDeg x i : ℝ) * g) : ℝ) / (iterDeg x i : ℝ)) *
            (Y x / ((L x) ^ 3 * (2 : ℝ) ^ k)) := hEq1
      _ ≤ 40 * (Nat.ceil (10 * L x) : ℝ) * (7 * g + 1) *
            (Y x / ((L x) ^ 3 * (2 : ℝ) ^ k)) := hc1
      _ ≤ 40 * (Nat.ceil (10 * L x) : ℝ) * (7 * g + 1) *
            (Y x / (L x) ^ 3) := hc2
      _ ≤ 40 * (11 * L x) * (8 * g) * (Y x / (L x) ^ 3) := hc3
      _ = ((3520 : ℝ) / (L x) ^ 2) * (g * Y x) := hsimp2
      _ ≤ 1 * (g * Y x) := by
        exact mul_le_mul_of_nonneg_right hcoefle (by positivity)
      _ = g * Y x := by ring
  have hsum : 40 * (Nat.ceil (10 * L x) : ℝ) *
      (Nat.ceil (7 * (iterDeg x i : ℝ) * g) : ℝ) *
      (1 + tailRatio x (Y x) k i) * (2 : ℝ) ^ k =
      40 * (Nat.ceil (10 * L x) : ℝ) *
        (Nat.ceil (7 * (iterDeg x i : ℝ) * g) : ℝ) * (2 : ℝ) ^ k +
      40 * (Nat.ceil (10 * L x) : ℝ) *
        (Nat.ceil (7 * (iterDeg x i : ℝ) * g) : ℝ) *
        ((2 : ℝ) ^ k * tailRatio x (Y x) k i) := by ring
  rw [lt_div_iff₀ hP2pos, hsum]
  have h5 : 40 * (Nat.ceil (10 * L x) : ℝ) *
      (Nat.ceil (7 * (iterDeg x i : ℝ) * g) : ℝ) * (2 : ℝ) ^ k +
      40 * (Nat.ceil (10 * L x) : ℝ) *
      (Nat.ceil (7 * (iterDeg x i : ℝ) * g) : ℝ) *
      ((2 : ℝ) ^ k * tailRatio x (Y x) k i) ≤ 5 * g * Y x := by linarith
  have hlt : 5 * g * Y x < 128 * g * Y x := by nlinarith [hYpos, hg1]
  exact lt_of_le_of_lt h5 hlt

end
end P312II