import P312III.Thm4Setup6

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.deprecated false

@[expose] public section

namespace P312III

open Finset Filter

noncomputable section

lemma qhiR_cast {r : ℕ} : (qhiR r : ℝ) = (2 : ℝ) ^ (r + 1) := by
  unfold qhiR
  push_cast
  rfl

lemma log_Q_bound {x : ℝ} {p0 l r : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ))
    (hγlo : 2 - delta ≤ gammaOf x p0) (hγhi : gammaOf x p0 ≤ 2.34)
    (hl_n : (l : ℝ) ≤ (beta + sigma61) * (nSample x p0 : ℝ))
    (hR4 : 4 ≤ rEnd x p0 l) (hrR : r ≤ rEnd x p0 l) :
    Real.log (2 * (qhiR r : ℝ) * (Tzero x : ℝ) + 1) ≤ x := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hLbig := hs.hL_big
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hγpos : 0 < gammaOf x p0 := by
    have h := hγlo; unfold delta at h; norm_num at h; linarith
  have hK := rEnd_bounds hs hp0 hR4
  have hKge1 : 1 ≤ coeffK x p0 l := hK.1
  have h2R := hK.2
  -- qhiR r ≤ 8K
  -- cast K relation
  have hKpos := coeffK_pos (x := x) (p0 := p0) (l := l) hs hp0
  have hqhi_le_K : (qhiR r : ℝ) ≤ 8 * coeffK x p0 l := by
    have hcastpow : ((2 ^ rEnd x p0 l : ℕ) : ℝ) = (2 : ℝ) ^ rEnd x p0 l := by
      push_cast; rfl
    calc (qhiR r : ℝ) = (2 : ℝ) ^ (r + 1) := qhiR_cast
      _ ≤ (2 : ℝ) ^ (rEnd x p0 l + 1) :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ = 2 * (2 : ℝ) ^ rEnd x p0 l := by rw [pow_succ]; ring
      _ = 2 * ((2 ^ rEnd x p0 l : ℕ) : ℝ) := by rw [hcastpow]
      _ ≤ 2 * (4 * coeffK x p0 l) := by nlinarith [h2R]
      _ = 8 * coeffK x p0 l := by ring
  -- Tzero bounds
  have hTlog := log_Tzero_bounds hs
  have hTpos : (0 : ℝ) < (Tzero x : ℝ) := by
    exact_mod_cast Tzero_pos hx0
  have hTge1 : (1 : ℝ) ≤ (Tzero x : ℝ) := by
    exact_mod_cast Tzero_ge_one x hs.x_ge_one
  -- K upper log
  have hlogK := coeffK_log_eq (x := x) (p0 := p0) (l := l) hs hp0
  have hyb := sample_y_le_max hs hp0 hγlo hγhi hl_n
  have hYmax_le : (beta + 2 * sigma61) * (2 + 2 * delta) ≤ 3 / 2 := by
    unfold beta sigma61 delta; norm_num
  have hlogK_le : Real.log (coeffK x p0 l) ≤ (3 / 5 : ℝ) * x := by
    have hl_le : (l : ℝ) ≤ 2 * x / L x := sample_l_le hs hp0 hγhi hl_n
    have hllog2_le : (l : ℝ) * Real.log 2 ≤ 2 * (1 / 1000000000 : ℝ) * x := by
      have h1 : (l : ℝ) * Real.log 2 ≤ (l : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog2le (by positivity)
      have h2 : (l : ℝ) * 1 ≤ 2 * x / L x := by simpa using hl_le
      have hxL_le : x / L x ≤ (1 / 1000000000 : ℝ) * x := by
        calc x / L x = x * (1 / L x) := by ring
          _ ≤ x * (1 / 1000000000) :=
              mul_le_mul_of_nonneg_left (inv_L_le hs) (le_of_lt hx0)
          _ = (1 / 1000000000 : ℝ) * x := by ring
      have h3 : 2 * x / L x = 2 * (x / L x) := by ring
      have h4 : 2 * (x / L x) ≤ 2 * ((1 / 1000000000 : ℝ) * x) :=
        mul_le_mul_of_nonneg_left hxL_le (by norm_num)
      linarith
    have hepsL_le : epsStar * L x ≤ (1 / 1000000000000 : ℝ) * x := by
      have heps : epsStar = 1 / 1000000 := rfl
      rw [heps]
      have hL_le_x : L x ≤ (4 / 1000000000 : ℝ) * x := by
        have h := L_div_x_le hs
        have hm := mul_le_mul_of_nonneg_right h (le_of_lt hx0)
        have heq : (L x / x) * x = L x := by field_simp [ne_of_gt hx0]
        rwa [heq] at hm
      have := mul_le_mul_of_nonneg_left hL_le_x (by norm_num : (0 : ℝ) ≤ 1 / 1000000)
      norm_num at this ⊢
      linarith
    rw [hlogK]
    have hcoef : (l : ℝ) * gammaOf x p0 * L x / x ≤ 3 / 2 := le_trans hyb hYmax_le
    have hyx : (l : ℝ) * gammaOf x p0 * L x ≤ (3 / 2) * x := by
      have h := mul_le_mul_of_nonneg_right hcoef (le_of_lt hx0)
      have h2 : ((l : ℝ) * gammaOf x p0 * L x / x) * x =
          (l : ℝ) * gammaOf x p0 * L x := by field_simp [ne_of_gt hx0]
      rw [h2] at h
      linarith
    have hepsLsmall : epsStar * L x ≤ (1 / 1000 : ℝ) * x := by
      calc epsStar * L x ≤ (1 / 1000000000000 : ℝ) * x := hepsL_le
        _ ≤ (1 / 1000 : ℝ) * x := by
            apply mul_le_mul_of_nonneg_right _ (le_of_lt hx0)
            norm_num
    nlinarith [hyx, hllog2_le, hepsLsmall]
  -- log T upper
  have hlogT_le : Real.log (Tzero x : ℝ) ≤ (1 / 2 : ℝ) * L x + 1 := by
    have h := hTlog.2
    have hA : ((1 - delta) / 2) * L x ≤ (1 / 2 : ℝ) * L x := by
      have hd : 0 ≤ delta := le_of_lt delta_pos
      nlinarith [hLpos]
    have hlog2le1 := hlog2le
    linarith
  have hL_le_x : L x ≤ (4 / 1000000000 : ℝ) * x := by
    have h := L_div_x_le hs
    have hm := mul_le_mul_of_nonneg_right h (le_of_lt hx0)
    have heq : (L x / x) * x = L x := by field_simp [ne_of_gt hx0]
    rwa [heq] at hm
  -- combine product bound
  have hKpos := coeffK_pos (x := x) (p0 := p0) (l := l) hs hp0
  have hKT_ge1 : 1 ≤ coeffK x p0 l * (Tzero x : ℝ) := by
    have : 1 ≤ (Tzero x : ℝ) := hTge1
    nlinarith [hKge1, hTge1]
  have harg_le : 2 * (qhiR r : ℝ) * (Tzero x : ℝ) + 1 ≤
      32 * (coeffK x p0 l * (Tzero x : ℝ)) := by
    have hqT : (qhiR r : ℝ) * (Tzero x : ℝ) ≤
        8 * (coeffK x p0 l * (Tzero x : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hqhi_le_K (le_of_lt hTpos)
      nlinarith
    nlinarith [hqT, hKT_ge1]
  have harg_pos : 0 < 2 * (qhiR r : ℝ) * (Tzero x : ℝ) + 1 := by
    have hqnn : (0 : ℝ) ≤ (qhiR r : ℝ) := by positivity
    nlinarith [hTpos, hqnn]
  have hRHS_pos : 0 < 32 * (coeffK x p0 l * (Tzero x : ℝ)) := by positivity
  have hlogmono := Real.log_le_log harg_pos harg_le
  have hlogRHS : Real.log (32 * (coeffK x p0 l * (Tzero x : ℝ))) =
      Real.log 32 + Real.log (coeffK x p0 l) + Real.log (Tzero x : ℝ) := by
    rw [Real.log_mul (by norm_num : (32 : ℝ) ≠ 0) (by positivity)]
    rw [Real.log_mul (ne_of_gt hKpos) (ne_of_gt hTpos)]
    ring
  have hlog32_le : Real.log 32 ≤ 5 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, Real.log_pow]
    push_cast; nlinarith [hlog2le]
  have hTsmall : ((1 - delta) / 2) * L x + 1 ≤ (1 / 2 : ℝ) * L x + 1 := by
    have hA : ((1 - delta) / 2) * L x ≤ (1 / 2 : ℝ) * L x := by
      have hd : 0 ≤ delta := le_of_lt delta_pos
      nlinarith [hLpos]
    linarith
  have hlin : (1 / 2 : ℝ) * L x + 1 ≤ 5 * (1 / 1000000000 : ℝ) * x := by
    have h1 : (1 / 2 : ℝ) * L x ≤ (2 / 1000000000 : ℝ) * x := by
      have := mul_le_mul_of_nonneg_left hL_le_x (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith
    have h2 : (1 : ℝ) ≤ 1 * (1 / 1000000000 : ℝ) * x := by
      have hx := hs.x_ge_billion
      nlinarith
    linarith
  have hxbig := hs.x_ge_billion
  have hsum : Real.log 32 + Real.log (coeffK x p0 l) + Real.log (Tzero x : ℝ) ≤ x := by
    linarith [hlog32_le, hlogK_le, hlogT_le, hTsmall, hlin, hxbig]
  linarith [hlogmono, hlogRHS, hsum]

end

end P312III
