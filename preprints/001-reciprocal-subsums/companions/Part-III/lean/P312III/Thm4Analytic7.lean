import P312III.Thm4Analytic6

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

lemma extra_eps_bound {x y z γ : ℝ} (hx0 : 0 < x) (hγpos : 0 < γ)
    (hγlo : 2 - delta ≤ γ) (hγhi : γ ≤ 2.34)
    (hy0 : 99 / 100 ≤ y) (hy1 : y ≤ (beta + 2 * sigma61) * γ / (γ - 1))
    (hz0 : 0 ≤ z) (hz20 : z ≤ 3 / 20) :
    (y * epsStar / (2 * γ)) * x + (4 * epsStar * z / γ) * x ≤
      (errBudget / 10) * x := by
  have hy_le2 : y ≤ 2 := y_le_two_of_hyp hγlo hγhi hγpos hy1
  have hepspos : 0 < epsStar := by unfold epsStar; norm_num
  have h1a : y * epsStar / (2 * γ) ≤ 2 * epsStar / (2 * γ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right hy_le2 (le_of_lt hepspos)
  have h1 := mul_le_mul_of_nonneg_right h1a (le_of_lt hx0)
  have hnum2 : 4 * epsStar * z ≤ 4 * epsStar * (3 / 20) :=
    mul_le_mul_of_nonneg_left hz20 (by positivity)
  have h2a : 4 * epsStar * z / γ ≤ 4 * epsStar * (3 / 20) / γ :=
    div_le_div_of_nonneg_right hnum2 (le_of_lt hγpos)
  have h2 := mul_le_mul_of_nonneg_right h2a (le_of_lt hx0)
  have hγ_ge : (39 / 20 : ℝ) ≤ γ := by
    have h := hγlo; unfold delta at h; norm_num at h; linarith
  have hsumcoef : (2 * epsStar / (2 * γ)) +
      (4 * epsStar * (3 / 20) / γ) ≤ errBudget / 10 := by
    have hlnum : (2 * epsStar / (2 * γ)) +
        (4 * epsStar * (3 / 20) / γ) =
        (8 / 5 : ℝ) * epsStar / γ := by ring
    rw [hlnum]
    have hrat : (8 / 5 : ℝ) * epsStar ≤ (39 / 20 : ℝ) * (errBudget / 10) := by
      unfold epsStar errBudget; norm_num
    have hA : (8 / 5 : ℝ) * epsStar / γ ≤
        ((39 / 20 : ℝ) * (errBudget / 10)) / γ :=
      div_le_div_of_nonneg_right hrat (le_of_lt hγpos)
    have hratio : (39 / 20 : ℝ) / γ ≤ 1 := by
      rw [div_le_one hγpos]; exact hγ_ge
    have hD := mul_le_mul_of_nonneg_left hratio
      (by unfold errBudget; positivity : (0 : ℝ) ≤ errBudget / 10)
    have hB : ((39 / 20 : ℝ) * (errBudget / 10)) / γ =
        (errBudget / 10) * ((39 / 20 : ℝ) / γ) := by ring
    rw [hB] at hA
    have hEq2 : (errBudget / 10) * ((39 / 20 : ℝ) / γ) ≤
        (errBudget / 10) * 1 := hD
    linarith
  have hsum_mul := mul_le_mul_of_nonneg_right hsumcoef (le_of_lt hx0)
  have hEq : (2 * epsStar / (2 * γ)) * x +
      (4 * epsStar * (3 / 20) / γ) * x =
      ((2 * epsStar / (2 * γ)) +
        (4 * epsStar * (3 / 20) / γ)) * x := by ring
  linarith [h1, h2, hsum_mul, hEq]

lemma extra_deltaC_bound {x : ℝ} {l : ℕ} {γ y C : ℝ}
    (hs : AnalyticSmall x)
    (hγpos : 0 < γ) (hγlo : 2 - delta ≤ γ) (hγhi : γ ≤ 2.34)
    (hl1 : 1 ≤ l) (hfl : frontSize x l ≤ l)
    (hy_def : y = (l : ℝ) * γ * L x / x)
    (hC_def : C = (frontSize x l : ℝ) * γ * L x / x)
    (hy0 : 99 / 100 ≤ y) (hy1 : y ≤ (beta + 2 * sigma61) * γ / (γ - 1))
    (hCge : y / 2 ≤ C) :
    ((C - y / 2) * (γ - 1 + (1 - delta) / 2 + epsStar) / γ) * x ≤
      (errBudget / 100) * x := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hL1 := hs.L_ge_one
  have hLbig := hs.hL_big
  have hxL_le : x / L x ≤ (1 / 1000000000 : ℝ) * x := by
    calc x / L x = x * (1 / L x) := by ring
      _ ≤ x * (1 / 1000000000) :=
          mul_le_mul_of_nonneg_left (inv_L_le hs) (le_of_lt hx0)
      _ = (1 / 1000000000 : ℝ) * x := by ring
  have hL_le_x : L x ≤ (4 / 1000000000 : ℝ) * x := by
    have h := L_div_x_le hs
    have hm := mul_le_mul_of_nonneg_right h (le_of_lt hx0)
    have heq : (L x / x) * x = L x := by field_simp [ne_of_gt hx0]
    rwa [heq] at hm
  have hy_le2 : y ≤ 2 := y_le_two_of_hyp hγlo hγhi hγpos hy1
  have hfloor_le : ((l / 2 : ℕ) : ℝ) ≤ (l : ℝ) / 2 := by
    have h := Nat.div_add_mod l 2
    have hcast_nat : 2 * (l / 2) + l % 2 = l := by
      have h' := h
      omega
    have hcast : 2 * ((l / 2 : ℕ) : ℝ) + ((l % 2 : ℕ) : ℝ) = (l : ℝ) := by
      exact_mod_cast hcast_nat
    have hmod : (0 : ℝ) ≤ ((l % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hceil_lt : (Nat.ceil ((l : ℝ) / L x) : ℝ) < (l : ℝ) / L x + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hdiff_le : (frontSize x l : ℝ) - (l : ℝ) / 2 ≤ (l : ℝ) / L x + 1 := by
    unfold frontSize
    push_cast
    linarith
  have hdeltaC_le : C - y / 2 ≤ y / L x + γ * L x / x := by
    have hfl_eq : C - y / 2 =
        ((frontSize x l : ℝ) - (l : ℝ) / 2) * γ * L x / x := by
      rw [hC_def, hy_def]
      field_simp [ne_of_gt hx0]
    rw [hfl_eq]
    have hfactor_nn : 0 ≤ γ * L x / x := by positivity
    have hmul := mul_le_mul_of_nonneg_right hdiff_le hfactor_nn
    have hmul2 : ((frontSize x l : ℝ) - (l : ℝ) / 2) *
        (γ * L x / x) =
        ((frontSize x l : ℝ) - (l : ℝ) / 2) * γ * L x / x := by ring
    have hmul3 : ((l : ℝ) / L x + 1) * (γ * L x / x) =
        (l : ℝ) * γ / x + γ * L x / x := by
      field_simp [ne_of_gt hx0, ne_of_gt hLpos]
    have hly : (l : ℝ) * γ / x = y / L x := by
      rw [hy_def]
      field_simp [ne_of_gt hx0, ne_of_gt hLpos]
    rw [← hmul2]
    calc ((frontSize x l : ℝ) - (l : ℝ) / 2) * (γ * L x / x)
        ≤ ((l : ℝ) / L x + 1) * (γ * L x / x) := hmul
      _ = (l : ℝ) * γ / x + γ * L x / x := hmul3
      _ = y / L x + γ * L x / x := by rw [hly]
  have hXfactor : (γ - 1 + (1 - delta) / 2 + epsStar) / γ ≤ 1 := by
    rw [div_le_one hγpos]
    have hA : (1 - delta) / 2 + epsStar ≤ 1 := by unfold delta epsStar; norm_num
    linarith
  have hdelta_nn : 0 ≤ C - y / 2 := by linarith [hCge]
  have hterm_le : ((C - y / 2) * (γ - 1 + (1 - delta) / 2 + epsStar) / γ) * x ≤
      (C - y / 2) * x := by
    have h1 : (C - y / 2) * ((γ - 1 + (1 - delta) / 2 + epsStar) / γ) ≤
        (C - y / 2) * 1 :=
      mul_le_mul_of_nonneg_left hXfactor hdelta_nn
    have hEq : ((C - y / 2) * (γ - 1 + (1 - delta) / 2 + epsStar) / γ) * x =
        ((C - y / 2) * ((γ - 1 + (1 - delta) / 2 + epsStar) / γ)) * x := by ring
    have h1x := mul_le_mul_of_nonneg_right h1 (le_of_lt hx0)
    have hrhs : ((C - y / 2) * 1) * x = (C - y / 2) * x := by ring
    calc ((C - y / 2) * (γ - 1 + (1 - delta) / 2 + epsStar) / γ) * x
        = ((C - y / 2) * ((γ - 1 + (1 - delta) / 2 + epsStar) / γ)) * x := hEq
      _ ≤ ((C - y / 2) * 1) * x := h1x
      _ = (C - y / 2) * x := hrhs
  have hdx : (C - y / 2) * x ≤ (y / L x + γ * L x / x) * x :=
    mul_le_mul_of_nonneg_right hdeltaC_le (le_of_lt hx0)
  have hdx2 : (y / L x + γ * L x / x) * x = y * (x / L x) + γ * L x := by
    field_simp [ne_of_gt hLpos]
  have hy_le2' : 0 ≤ y := by linarith [hy0]
  have hyxL : y * (x / L x) ≤ 2 * ((1 / 1000000000 : ℝ) * x) :=
    mul_le_mul hy_le2 hxL_le (by positivity) (by norm_num)
  have hγL_le : γ * L x ≤ 2.34 * L x :=
    mul_le_mul_of_nonneg_right hγhi (le_of_lt hLpos)
  have hγL_le2 : γ * L x ≤ 2.34 * ((4 / 1000000000 : ℝ) * x) := by
    calc γ * L x ≤ 2.34 * L x := hγL_le
      _ ≤ 2.34 * ((4 / 1000000000 : ℝ) * x) :=
          mul_le_mul_of_nonneg_left hL_le_x (by norm_num)
  have hsum : y * (x / L x) + γ * L x ≤ (errBudget / 100) * x := by
    have hconst : (2 * (1 / 1000000000 : ℝ) + 2.34 * (4 / 1000000000)) * x ≤
        (errBudget / 100) * x := by
      apply mul_le_mul_of_nonneg_right _ (le_of_lt hx0)
      unfold errBudget; norm_num
    linarith
  calc ((C - y / 2) * (γ - 1 + (1 - delta) / 2 + epsStar) / γ) * x
      ≤ (C - y / 2) * x := hterm_le
    _ ≤ (y / L x + γ * L x / x) * x := hdx
    _ = y * (x / L x) + γ * L x := hdx2
    _ ≤ (errBudget / 100) * x := hsum

lemma Emult_bound {x : ℝ} {l : ℕ} (hs : AnalyticSmall x) (hl1 : 1 ≤ l)
    (hl_le : (l : ℝ) ≤ 2 * x / L x) :
    (l : ℝ) * Real.log 2 + epsStar * L x + Real.log 5 +
      (1 / 1000000 : ℝ) * x ≤ (errBudget / 8) * x := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hL1 := hs.L_ge_one
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hxL_le : x / L x ≤ (1 / 1000000000 : ℝ) * x := by
    calc x / L x = x * (1 / L x) := by ring
      _ ≤ x * (1 / 1000000000) :=
          mul_le_mul_of_nonneg_left (inv_L_le hs) (le_of_lt hx0)
      _ = (1 / 1000000000 : ℝ) * x := by ring
  have hL_le_x : L x ≤ (4 / 1000000000 : ℝ) * x := by
    have h := L_div_x_le hs
    have hm := mul_le_mul_of_nonneg_right h (le_of_lt hx0)
    have heq : (L x / x) * x = L x := by field_simp [ne_of_gt hx0]
    rwa [heq] at hm
  have hllog2_le : (l : ℝ) * Real.log 2 ≤ 2 * ((1 / 1000000000 : ℝ) * x) := by
    have h1 : (l : ℝ) * Real.log 2 ≤ (l : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2le (by linarith [hl1])
    have h3 : 2 * x / L x ≤ 2 * ((1 / 1000000000 : ℝ) * x) := by
      calc 2 * x / L x = 2 * (x / L x) := by ring
        _ ≤ 2 * ((1 / 1000000000 : ℝ) * x) :=
            mul_le_mul_of_nonneg_left hxL_le (by norm_num)
    linarith
  have hlog5_le : Real.log 5 ≤ 3 := by
    have hle : (5 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 5) hle
    rw [Real.log_pow] at h
    push_cast at h
    nlinarith [hlog2le]
  have hepsL_le : epsStar * L x ≤ (1 / 1000000000000 : ℝ) * x := by
    have heps : epsStar = 1 / 1000000 := rfl
    rw [heps]
    have := mul_le_mul_of_nonneg_left hL_le_x (by norm_num : (0 : ℝ) ≤ 1 / 1000000)
    norm_num at this ⊢
    linarith
  have hconst_le : (1 / 1000000000000 : ℝ) * x + 3 ≤ (1 / 10000000 : ℝ) * x := by
    have hxbig := hs.x_ge_billion
    linarith
  have hxbig := hs.x_ge_billion
  unfold errBudget
  linarith [hllog2_le, hlog5_le, hepsL_le, hconst_le, hx0, hxbig]

lemma Ecomb_bound {x : ℝ} (hs : AnalyticSmall x) :
    4 * (1 + (1 - delta)) * L x ≤ (errBudget / 200) * x := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hL_le_x : L x ≤ (4 / 1000000000 : ℝ) * x := by
    have h := L_div_x_le hs
    have hm := mul_le_mul_of_nonneg_right h (le_of_lt hx0)
    have heq : (L x / x) * x = L x := by field_simp [ne_of_gt hx0]
    rwa [heq] at hm
  have hA : 1 + (1 - delta) ≤ 2 := by unfold delta; norm_num
  have hmul : 4 * (1 + (1 - delta)) * L x ≤ 8 * L x := by
    have h1 : (1 + (1 - delta)) * L x ≤ 2 * L x :=
      mul_le_mul_of_nonneg_right hA (le_of_lt hLpos)
    linarith [h1]
  have hE : (8 * L x) ≤ (32 / 1000000000 : ℝ) * x := by
    calc 8 * L x ≤ 8 * ((4 / 1000000000 : ℝ) * x) :=
          mul_le_mul_of_nonneg_left hL_le_x (by norm_num)
      _ = (32 / 1000000000 : ℝ) * x := by ring
  have hrat : (32 / 1000000000 : ℝ) ≤ errBudget / 200 := by
    unfold errBudget; norm_num
  have hfin := mul_le_mul_of_nonneg_right hrat (le_of_lt hx0)
  linarith

lemma Esmax_bound {x z γ : ℝ} (hs : AnalyticSmall x)
    (hγpos : 0 < γ) (hγ1 : 1 ≤ γ) (hγlo : 2 - delta ≤ γ) (hγhi : γ ≤ 2.34)
    (hz0 : 0 ≤ z) (hz20 : z ≤ 3 / 20) :
    2 * sExp γ * L x + 3 * deltaL x * (2 * z * x / (γ * L x)) + 6 * deltaL x ≤
      (errBudget / 50) * x := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hLbig := hs.hL_big
  have hxL_le : x / L x ≤ (1 / 1000000000 : ℝ) * x := by
    calc x / L x = x * (1 / L x) := by ring
      _ ≤ x * (1 / 1000000000) :=
          mul_le_mul_of_nonneg_left (inv_L_le hs) (le_of_lt hx0)
      _ = (1 / 1000000000 : ℝ) * x := by ring
  have hL_le_x : L x ≤ (4 / 1000000000 : ℝ) * x := by
    have h := L_div_x_le hs
    have hm := mul_le_mul_of_nonneg_right h (le_of_lt hx0)
    have heq : (L x / x) * x = L x := by field_simp [ne_of_gt hx0]
    rwa [heq] at hm
  have hsexp := sExp_le_four hγlo hγhi
  have h1 : 2 * sExp γ * L x ≤ 8 * L x := by nlinarith [hLpos]
  have h2 : 8 * L x ≤ (32 / 1000000000 : ℝ) * x := by
    calc 8 * L x ≤ 8 * ((4 / 1000000000 : ℝ) * x) :=
          mul_le_mul_of_nonneg_left hL_le_x (by norm_num)
      _ = (32 / 1000000000 : ℝ) * x := by ring
  have ha0_bound : 2 * z * x / (γ * L x) ≤ (3 / 10 : ℝ) * (x / L x) := by
    have hden_ge : L x ≤ γ * L x := by
      calc L x = 1 * L x := by ring
        _ ≤ γ * L x := mul_le_mul_of_nonneg_right hγ1 (le_of_lt hLpos)
    have hstep1 : 2 * z * x / (γ * L x) ≤ 2 * z * x / L x :=
      div_le_div_of_nonneg_left (by positivity) hLpos hden_ge
    have hstep2 : 2 * z * x / L x = (2 * z) * (x / L x) := by ring
    have h2z : 2 * z ≤ 3 / 10 := by linarith [hz20]
    have hxLnn : 0 ≤ x / L x := by positivity
    calc 2 * z * x / (γ * L x) ≤ (2 * z) * (x / L x) := by
          rw [← hstep2]; exact hstep1
      _ ≤ (3 / 10 : ℝ) * (x / L x) := mul_le_mul_of_nonneg_right h2z hxLnn
  have hdeltaL_nn : 0 ≤ deltaL x := le_of_lt (deltaL_pos hs)
  have h3 : 3 * deltaL x * (2 * z * x / (γ * L x)) ≤
      3 * deltaL x * ((3 / 10 : ℝ) * (x / L x)) := by
    apply mul_le_mul_of_nonneg_left ha0_bound
    positivity
  have h3eq : 3 * deltaL x * ((3 / 10 : ℝ) * (x / L x)) =
      (9 / 100000000 : ℝ) * x := by
    unfold deltaL
    field_simp [ne_of_gt hLpos]
    ring
  have h4 : 6 * deltaL x ≤ (24 / 10000000000000000 : ℝ) * x := by
    unfold deltaL
    have h := mul_le_mul_of_nonneg_left hL_le_x (by norm_num : (0 : ℝ) ≤ 6 / 10000000)
    calc 6 * ((1 / 10000000 : ℝ) * L x)
        = (6 / 10000000 : ℝ) * L x := by ring
      _ ≤ (6 / 10000000 : ℝ) * ((4 / 1000000000 : ℝ) * x) := h
      _ = (24 / 10000000000000000 : ℝ) * x := by ring
  have hsum : 2 * sExp γ * L x +
      3 * deltaL x * (2 * z * x / (γ * L x)) + 6 * deltaL x ≤
      (32 / 1000000000 : ℝ) * x + (9 / 100000000 : ℝ) * x +
        (24 / 10000000000000000 : ℝ) * x := by linarith [h1, h2, h3, h3eq, h4]
  have hcoef : (32 / 1000000000 : ℝ) + 9 / 100000000 +
      24 / 10000000000000000 ≤ errBudget / 50 := by
    unfold errBudget; norm_num
  have hmul := mul_le_mul_of_nonneg_right hcoef (le_of_lt hx0)
  linarith

lemma Eravg_bound {x C z γ : ℝ} (hs : AnalyticSmall x)
    (hγpos : 0 < γ) (hγ1 : 1 ≤ γ)
    (hC4 : 1 / 10000 ≤ C - 4 * z) (hCz_le : C - 4 * z ≤ 2) :
    ((C - 4 * z) * x / (γ * L x)) * (101 * Real.log (L x) + 51) ≤
      (errBudget / 20) * x := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hLbig := hs.hL_big
  have hlogLnn : 0 ≤ Real.log (L x) := Real.log_nonneg hs.L_ge_one
  have hfrac_le : (C - 4 * z) * x / (γ * L x) ≤ 2 * x / L x := by
    have h1 : (C - 4 * z) * x ≤ 2 * x := by
      have := mul_le_mul_of_nonneg_right hCz_le (le_of_lt hx0)
      linarith
    have hden_ge : L x ≤ γ * L x := by
      calc L x = 1 * L x := by ring
        _ ≤ γ * L x := mul_le_mul_of_nonneg_right hγ1 (le_of_lt hLpos)
    have hnum_nn : 0 ≤ (C - 4 * z) * x := by
      have hcoef : 0 ≤ C - 4 * z := by linarith [hC4]
      positivity
    have hstep1 : (C - 4 * z) * x / (γ * L x) ≤ 2 * x / (γ * L x) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have hstep2 : 2 * x / (γ * L x) ≤ 2 * x / L x :=
      div_le_div_of_nonneg_left (by positivity) hLpos hden_ge
    linarith
  have hbr_le : 101 * Real.log (L x) + 51 ≤ (152 / 1000000000 : ℝ) * L x := by
    have hlog := hs.logL_le
    have h51 : (51 : ℝ) ≤ 51 * (L x / 1000000000) := by
      have : (1 : ℝ) ≤ L x / 1000000000 := by linarith [hLbig]
      nlinarith
    have h101 : 101 * Real.log (L x) ≤ 101 * (L x / 1000000000) := by
      nlinarith [hlog]
    have hEq : 101 * (L x / 1000000000) + 51 * (L x / 1000000000) =
        (152 / 1000000000 : ℝ) * L x := by ring
    linarith
  have hbr_nn2 : 0 ≤ 101 * Real.log (L x) + 51 := by linarith [hlogLnn]
  have hprod_le := mul_le_mul hfrac_le hbr_le hbr_nn2 (by positivity : 0 ≤ 2 * x / L x)
  have hcalc : (2 * x / L x) * ((152 / 1000000000 : ℝ) * L x) =
      (304 / 1000000000 : ℝ) * x := by
    field_simp [ne_of_gt hLpos]
    ring
  have hrat : (304 / 1000000000 : ℝ) ≤ errBudget / 20 := by
    unfold errBudget; norm_num
  have hfin := mul_le_mul_of_nonneg_right hrat (le_of_lt hx0)
  linarith

lemma Eden_bound {x : ℝ} {l : ℕ} (hs : AnalyticSmall x)
    (hl_le : (l : ℝ) ≤ 2 * x / L x) :
    (l : ℝ) * (4 * Real.log (L x) + Real.log 2) ≤ (errBudget / 100) * x := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hLbig := hs.hL_big
  have hlogLnn : 0 ≤ Real.log (L x) := Real.log_nonneg hs.L_ge_one
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hbr_le : 4 * Real.log (L x) + Real.log 2 ≤ (5 / 1000000000 : ℝ) * L x := by
    have hlog := hs.logL_le
    have h4 : 4 * Real.log (L x) ≤ 4 * (L x / 1000000000) := by nlinarith [hlog]
    have h1 : Real.log 2 ≤ L x / 1000000000 := by
      have : (1 : ℝ) ≤ L x / 1000000000 := by linarith [hLbig]
      linarith
    have heq : 4 * (L x / 1000000000) + L x / 1000000000 =
        (5 / 1000000000 : ℝ) * L x := by ring
    linarith
  have hbr_nn : 0 ≤ 4 * Real.log (L x) + Real.log 2 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have hprod := mul_le_mul hl_le hbr_le hbr_nn (by positivity : 0 ≤ 2 * x / L x)
  have hcalc : (2 * x / L x) * ((5 / 1000000000 : ℝ) * L x) =
      (10 / 1000000000 : ℝ) * x := by
    field_simp [ne_of_gt hLpos]; ring
  have hrat : (10 / 1000000000 : ℝ) ≤ errBudget / 100 := by
    unfold errBudget; norm_num
  have hfin := mul_le_mul_of_nonneg_right hrat (le_of_lt hx0)
  linarith

lemma E2j_bound {x z γ j : ℝ} (hs : AnalyticSmall x)
    (hγpos : 0 < γ) (hγ1 : 1 ≤ γ) (hz0 : 0 ≤ z) (hz20 : z ≤ 3 / 20)
    (hja : j ≤ 2 * z * x / (γ * L x) + 2) :
    2 * j ≤ (errBudget / 100) * x := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hxL_le : x / L x ≤ (1 / 1000000000 : ℝ) * x := by
    calc x / L x = x * (1 / L x) := by ring
      _ ≤ x * (1 / 1000000000) :=
          mul_le_mul_of_nonneg_left (inv_L_le hs) (le_of_lt hx0)
      _ = (1 / 1000000000 : ℝ) * x := by ring
  have h2j : 2 * j ≤ 2 * (2 * z * x / (γ * L x) + 2) := by linarith [hja]
  have ha0_bound : 2 * z * x / (γ * L x) ≤ (3 / 10 : ℝ) * (x / L x) := by
    have hden_ge : L x ≤ γ * L x := by
      calc L x = 1 * L x := by ring
        _ ≤ γ * L x := mul_le_mul_of_nonneg_right hγ1 (le_of_lt hLpos)
    have hstep1 : 2 * z * x / (γ * L x) ≤ 2 * z * x / L x :=
      div_le_div_of_nonneg_left (by positivity) hLpos hden_ge
    have hstep2 : 2 * z * x / L x = (2 * z) * (x / L x) := by ring
    have h2z : 2 * z ≤ 3 / 10 := by linarith [hz20]
    have hxLnn : 0 ≤ x / L x := by positivity
    calc 2 * z * x / (γ * L x) ≤ (2 * z) * (x / L x) := by
          rw [← hstep2]; exact hstep1
      _ ≤ (3 / 10 : ℝ) * (x / L x) := mul_le_mul_of_nonneg_right h2z hxLnn
  have hxLsmall : (3 / 10 : ℝ) * (x / L x) ≤ (3 / 10000000000 : ℝ) * x := by
    calc (3 / 10 : ℝ) * (x / L x) ≤ (3 / 10) * ((1 / 1000000000 : ℝ) * x) :=
          mul_le_mul_of_nonneg_left hxL_le (by norm_num)
      _ = (3 / 10000000000 : ℝ) * x := by ring
  have hconst : (4 : ℝ) ≤ (4 / 1000000000 : ℝ) * x := by
    have h := hs.x_ge_billion
    nlinarith
  have hsum : 2 * j ≤ ((6 / 1000000000 : ℝ) + 4 / 1000000000) * x := by
    nlinarith [h2j, ha0_bound, hxLsmall, hconst]
  have hrat : (6 / 1000000000 : ℝ) + 4 / 1000000000 ≤ errBudget / 100 := by
    unfold errBudget; norm_num
  have hfin := mul_le_mul_of_nonneg_right hrat (le_of_lt hx0)
  linarith

lemma ravg_phase_bound {x : ℝ} {n : ℕ} {logM logR γ : ℝ}
    (hs : AnalyticSmall x) (hγpos : 0 < γ) (hγlo : 2 - delta ≤ γ)
    (hMhi : logM ≤ (1 + (1 - delta)) * L x)
    (hRhi : logR ≤ (γ - 1 - (1 - delta) / 2 + epsStar) * L x +
      100 * Real.log (L x) + 30)
    (hn_nonneg : (0 : ℝ) ≤ (n : ℝ))
    (hlogn : L x - Real.log (L x) - 20 ≤ Real.log (n : ℝ))
    (hfac : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤
      Real.log (Nat.factorial n : ℝ)) :
    (n : ℝ) * (logM + logR) - Real.log (Nat.factorial n : ℝ) ≤
      (n : ℝ) * ((γ - 1 + (1 - delta) / 2 + epsStar) * L x +
        101 * Real.log (L x) + 51) := by
  have hlogLnn : 0 ≤ Real.log (L x) := Real.log_nonneg hs.L_ge_one
  have h1 : (n : ℝ) * logM ≤ (n : ℝ) * ((1 + (1 - delta)) * L x) :=
    mul_le_mul_of_nonneg_left hMhi hn_nonneg
  have h2 : (n : ℝ) * logR ≤ (n : ℝ) *
      ((γ - 1 - (1 - delta) / 2 + epsStar) * L x +
        100 * Real.log (L x) + 30) :=
    mul_le_mul_of_nonneg_left hRhi hn_nonneg
  have h3 : (n : ℝ) * (L x - Real.log (L x) - 20) ≤
      (n : ℝ) * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_left hlogn hn_nonneg
  have hbr : 0 ≤ (γ - 1 + (1 - delta) / 2 + epsStar) * L x +
      101 * Real.log (L x) + 51 := by
    have hlead : 0 ≤ γ - 1 + (1 - delta) / 2 + epsStar := by
      unfold delta at hγlo
      unfold delta epsStar
      linarith
    have := mul_nonneg hlead (le_of_lt hs.L_pos)
    linarith
  nlinarith [h1, h2, h3, hfac, hbr]

end

end P312III
