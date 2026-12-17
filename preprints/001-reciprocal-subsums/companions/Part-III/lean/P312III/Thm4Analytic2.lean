import P312III.Thm4Analytic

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

/-! ## Elementary consequences of `AnalyticSmall` -/

lemma AnalyticSmall.x_pos {x : ℝ} (hs : AnalyticSmall x) : 0 < x := by
  have := hs.hx_big; linarith

lemma AnalyticSmall.L_pos {x : ℝ} (hs : AnalyticSmall x) : 0 < L x := by
  have := hs.hL_big; linarith

lemma AnalyticSmall.L_ge_one {x : ℝ} (hs : AnalyticSmall x) : 1 ≤ L x := by
  have := hs.hL_big; linarith

lemma AnalyticSmall.L_ge_billion {x : ℝ} (hs : AnalyticSmall x) : 1000000000 ≤ L x := hs.hL_big

lemma AnalyticSmall.x_ge_one {x : ℝ} (hs : AnalyticSmall x) : 1 ≤ x := by
  have := hs.hx_big; linarith

lemma AnalyticSmall.x_ge_billion {x : ℝ} (hs : AnalyticSmall x) : (1000000000 : ℝ) ≤ x := by
  have h := Real.log_le_sub_one_of_pos hs.x_pos
  have hL := hs.hL_big
  dsimp [L] at hL
  linarith

lemma AnalyticSmall.x_ge_L {x : ℝ} (hs : AnalyticSmall x) : L x ≤ x := by
  have h := Real.log_le_sub_one_of_pos hs.x_pos
  dsimp [L]
  linarith

lemma AnalyticSmall.logL_le {x : ℝ} (hs : AnalyticSmall x) :
    Real.log (L x) ≤ L x / 1000000000 := by
  have h := hs.hlogL_small
  linarith

lemma AnalyticSmall.x_ge_L_sq_div {x : ℝ} (hs : AnalyticSmall x) :
    (L x) ^ 2 / 4 ≤ x := by
  have hx0 := hs.x_pos
  have hx1 := hs.x_ge_one
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hlogsqrt : Real.log (Real.sqrt x) = L x / 2 := by
    rw [Real.log_sqrt (le_of_lt hx0)]
    rfl
  have h := Real.log_le_sub_one_of_pos hsqrt_pos
  rw [hlogsqrt] at h
  have hsq : (L x / 2 + 1) ^ 2 ≤ x := by
    have hle : L x / 2 + 1 ≤ Real.sqrt x := by linarith
    have hnn : (0 : ℝ) ≤ L x / 2 + 1 := by
      have hLpos := hs.L_pos
      linarith
    have hpow := pow_le_pow_left₀ hnn hle 2
    calc (L x / 2 + 1) ^ 2 ≤ (Real.sqrt x) ^ 2 := hpow
      _ = x := Real.sq_sqrt (le_of_lt hx0)
  have hL1 := hs.L_ge_one
  nlinarith

lemma AnalyticSmall.log2_le_one (_hs : AnalyticSmall x := by assumption) : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

lemma AnalyticSmall.L8_le {x : ℝ} (hs : AnalyticSmall x) :
    (L x) ^ 8 ≤ errBudget / 1000 * x := hs.hLpow_small

/-! ## The threshold `T_0` -/

lemma Tzero_pos {x : ℝ} (hx : 0 < x) : 0 < Tzero x := by
  unfold Tzero
  have h : 0 < x ^ ((1 - delta) / 2) := Real.rpow_pos_of_pos hx _
  exact Nat.ceil_pos.mpr h

lemma Tzero_ge_one (x : ℝ) (hx1 : 1 ≤ x) : 1 ≤ Tzero x := by
  unfold Tzero
  have hexp_nonneg : 0 ≤ (1 - delta) / 2 := by unfold delta; norm_num
  have hr : (1 : ℝ) ≤ x ^ ((1 - delta) / 2) := Real.one_le_rpow hx1 hexp_nonneg
  have := Nat.le_ceil (x ^ ((1 - delta) / 2))
  have hcast : (1 : ℝ) ≤ (Nat.ceil (x ^ ((1 - delta) / 2)) : ℕ) := by
    simpa using le_trans hr this
  exact_mod_cast hcast

lemma log_Tzero_bounds {x : ℝ} (hs : AnalyticSmall x) :
    ((1 - delta) / 2) * L x ≤ Real.log (Tzero x : ℝ) ∧
      Real.log (Tzero x : ℝ) ≤ ((1 - delta) / 2) * L x + Real.log 2 := by
  have hx0 := hs.x_pos
  have hx1 := hs.x_ge_one
  have hexp_nonneg : 0 ≤ (1 - delta) / 2 := by unfold delta; norm_num
  set r : ℝ := x ^ ((1 - delta) / 2)
  have hr1 : (1 : ℝ) ≤ r := Real.one_le_rpow hx1 hexp_nonneg
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hceil_le : r ≤ (Tzero x : ℝ) := Nat.le_ceil r
  have hceil_lt : (Tzero x : ℝ) < r + 1 := by
    unfold Tzero r
    exact Nat.ceil_lt_add_one (by linarith)
  have hTpos : (0 : ℝ) < (Tzero x : ℝ) := lt_of_lt_of_le hrpos hceil_le
  have hlogr : Real.log r = ((1 - delta) / 2) * L x := by
    dsimp [r]
    rw [Real.log_rpow hx0]
    rfl
  constructor
  · have h := Real.log_le_log hrpos hceil_le
    rwa [hlogr] at h
  · have hupper : (Tzero x : ℝ) ≤ 2 * r := by linarith
    have h := Real.log_le_log hTpos hupper
    have hlog2r : Real.log (2 * r) = Real.log 2 + Real.log r := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hrpos)]
    rw [hlog2r, hlogr] at h
    linarith

lemma Tzero_le_two_rpow {x : ℝ} (hs : AnalyticSmall x) :
    (Tzero x : ℝ) ≤ 2 * x ^ ((1 - delta) / 2) := by
  have hx0 := hs.x_pos
  have hx1 := hs.x_ge_one
  have hexp_nonneg : 0 ≤ (1 - delta) / 2 := by unfold delta; norm_num
  set r : ℝ := x ^ ((1 - delta) / 2)
  have hr1 : (1 : ℝ) ≤ r := Real.one_le_rpow hx1 hexp_nonneg
  have hceil_lt : (Tzero x : ℝ) < r + 1 := by
    unfold Tzero r
    exact Nat.ceil_lt_add_one (by linarith)
  linarith

/-! ## The sample size `n` -/

lemma nSample_lower {x : ℝ} {p0 : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ)) :
    (x / ((gammaOf x p0 - 1) * L x)) ≤ (nSample x p0 : ℝ) := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hbounds := log_H_add_one_bounds hs hp0
  have hlogp0 : Real.log (p0 : ℝ) = gammaOf x p0 * L x := by
    unfold gammaOf
    field_simp [ne_of_gt hLpos]
  have hpos : 0 < Real.log ((H x p0 + 1 : ℕ) : ℝ) := by
    have hlow := hbounds.1
    have hlogp01 : (2 - delta) * L x ≤ Real.log (p0 : ℝ) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hp0
      rw [Real.log_rpow hx0] at h
      exact h
    have hlogL : Real.log (L x) ≤ L x / 1000000 := by
      have := hs.logL_le
      have hL1 := hs.L_ge_one
      linarith
    have hLbig := hs.L_ge_billion
    unfold delta at hlogp01
    linarith
  have hlog_le : Real.log ((H x p0 + 1 : ℕ) : ℝ) ≤ (gammaOf x p0 - 1) * L x := by
    have : Real.log ((H x p0 + 1 : ℕ) : ℝ) ≤
        Real.log (p0 : ℝ) - L x - Real.log (L x) := hbounds.2
    rw [hlogp0] at this
    have hlogLnn : 0 ≤ Real.log (L x) := Real.log_nonneg (hs.L_ge_one)
    nlinarith
  have hxdiv : x / ((gammaOf x p0 - 1) * L x) ≤
      x / Real.log ((H x p0 + 1 : ℕ) : ℝ) := by
    apply div_le_div_of_nonneg_left (le_of_lt hx0) hpos hlog_le
  have hceil_ge : x / Real.log ((H x p0 + 1 : ℕ) : ℝ) ≤
      (Nat.ceil (x / Real.log ((H x p0 + 1 : ℕ) : ℝ)) : ℝ) := Nat.le_ceil _
  have hn : (nSample x p0 : ℝ) =
      (Nat.ceil (x / Real.log ((H x p0 + 1 : ℕ) : ℝ)) : ℝ) + 4 := by
    unfold nSample
    push_cast
    ring
  rw [hn]
  linarith

lemma nSample_upper {x : ℝ} {p0 : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ))
    (hγ : gammaOf x p0 ≤ 2.34) :
    (nSample x p0 : ℝ) ≤
      x / ((gammaOf x p0 - 1) * L x) *
          (1 + 4 * (Real.log (L x) + 3) / L x) + 8 := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hLbig := hs.L_ge_billion
  have hlogp0 : Real.log (p0 : ℝ) = gammaOf x p0 * L x := by
    unfold gammaOf
    field_simp [ne_of_gt hLpos]
  have hbounds := log_H_add_one_bounds hs hp0
  have hloglow : (gammaOf x p0 - 1) * L x - Real.log (L x) - 3 ≤
      Real.log ((H x p0 + 1 : ℕ) : ℝ) := by
    have h := hbounds.1
    rw [hlogp0] at h
    nlinarith
  have hhpos : 0 < gammaOf x p0 - 1 := by
    have hγ := gamma_lower hs hp0
    unfold delta at hγ
    norm_num at hγ
    linarith
  set h : ℝ := gammaOf x p0 - 1
  have hh : (1 / 2 : ℝ) ≤ h := by
    have hγ := gamma_lower hs hp0
    unfold delta at hγ
    norm_num at hγ
    dsimp [h]
    linarith
  -- positivity of the lower bound for the logarithm
  have hlogL_lt : Real.log (L x) + 3 ≤ 4 * L x / 1000000 := by
    have h1 := hs.logL_le
    have : (3 : ℝ) ≤ 3 * L x / 1000000 := by
      have : (1 : ℝ) ≤ L x / 1000000 := by linarith
      linarith
    linarith
  have hlogL_le_half : Real.log (L x) + 3 ≤ h * L x / 2 := by
    have h4 : 4 * L x / 1000000 ≤ L x / 4 := by linarith
    have hhL : L x / 4 ≤ h * L x / 2 := by
      have := mul_le_mul_of_nonneg_right hh (by linarith : (0 : ℝ) ≤ L x / 2)
      linarith
    linarith
  have hhLpos : 0 < h * L x := mul_pos (by linarith) hLpos
  have hlower_pos : 0 < h * L x - Real.log (L x) - 3 := by linarith
  have hloglow_pos : 0 < Real.log ((H x p0 + 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le hlower_pos hloglow
  -- upper bound on ceil via 1/(hL - logL -3)
  have hceil_le : (Nat.ceil (x / Real.log ((H x p0 + 1 : ℕ) : ℝ)) : ℝ) ≤
      x / (h * L x - Real.log (L x) - 3) + 1 := by
    have hlt : (Nat.ceil (x / Real.log ((H x p0 + 1 : ℕ) : ℝ)) : ℝ) <
        x / Real.log ((H x p0 + 1 : ℕ) : ℝ) + 1 :=
      Nat.ceil_lt_add_one (le_of_lt (by positivity : 0 < x / Real.log _))
    have hdiv : x / Real.log ((H x p0 + 1 : ℕ) : ℝ) ≤
        x / (h * L x - Real.log (L x) - 3) := by
      apply div_le_div_of_nonneg_left (le_of_lt hx0) hlower_pos hloglow
    linarith
  -- reciprocal estimate
  set c : ℝ := Real.log (L x) + 3 with hc_def
  have hrec : x / (h * L x - c) ≤
      x / (h * L x) * (1 + 4 * c / L x) := by
    have hcpos : 0 < c := by
      rw [hc_def]
      have hlogLnn : 0 ≤ Real.log (L x) := Real.log_nonneg (hs.L_ge_one)
      linarith
    have hc_le : c ≤ h * L x / 2 := by rw [hc_def]; exact hlogL_le_half
    have hdenpos : 0 < h * L x - c := by linarith
    have hdenpos' : 0 < h * L x := hhLpos
    -- 1/(hL - c) ≤ (1/(hL)) * (1 + 2c/(hL)) ≤ (1/(hL))*(1+4c/L)
    have hc_le' : 2 * c / (h * L x) ≤ 1 := by
      rw [div_le_one hdenpos']
      linarith
    have h1 : 1 / (h * L x - c) ≤ 1 / (h * L x) * (1 + 2 * c / (h * L x)) := by
      have := one_div_le_one_div_of_le hdenpos (by linarith : h * L x - c ≤ h * L x)
      -- stronger: (hL)/(hL-c) = 1 + c/(hL-c) ≤ 1 + 2c/(hL)
      have hcdiv : c / (h * L x - c) ≤ 2 * c / (h * L x) := by
        rw [div_le_div_iff₀ hdenpos hdenpos']
        nlinarith [mul_pos hdenpos hdenpos', hcpos]
      have heq : 1 / (h * L x - c) = 1 / (h * L x) + c / (h * L x * (h * L x - c)) := by
        field_simp [ne_of_gt hdenpos, ne_of_gt hdenpos']
        ring
      have hsplit : c / (h * L x * (h * L x - c)) =
          (1 / (h * L x)) * (c / (h * L x - c)) := by
        field_simp [ne_of_gt hdenpos, ne_of_gt hdenpos']
      rw [heq, hsplit]
      have hmul := mul_le_mul_of_nonneg_left hcdiv (by positivity : 0 ≤ 1 / (h * L x))
      linarith
    have h2 : (1 + 2 * c / (h * L x)) ≤ (1 + 4 * c / L x) := by
      have : 2 * c / (h * L x) ≤ 4 * c / L x := by
        rw [div_le_div_iff₀ hdenpos' (by positivity : (0 : ℝ) < L x)]
        have hh := hh
        nlinarith [mul_pos hcpos hLpos]
      linarith
    calc x / (h * L x - c)
        = x * (1 / (h * L x - c)) := by ring
      _ ≤ x * (1 / (h * L x) * (1 + 2 * c / (h * L x))) := by
          exact mul_le_mul_of_nonneg_left h1 (le_of_lt hx0)
      _ ≤ x * (1 / (h * L x) * (1 + 4 * c / L x)) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hx0)
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = x / (h * L x) * (1 + 4 * c / L x) := by ring
  have hrec' : x / (h * L x - Real.log (L x) - 3) ≤
      x / (h * L x) * (1 + 4 * (Real.log (L x) + 3) / L x) := by
    rw [hc_def] at hrec
    have hden : h * L x - (Real.log (L x) + 3) = h * L x - Real.log (L x) - 3 := by ring
    rwa [hden] at hrec
  have hn : (nSample x p0 : ℝ) =
      (Nat.ceil (x / Real.log ((H x p0 + 1 : ℕ) : ℝ)) : ℝ) + 4 := by
    unfold nSample
    push_cast
    ring
  rw [hn]
  dsimp [h] at hceil_le
  linarith

lemma Bbox_ge_one {x : ℝ} {p0 : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ)) :
    (1 : ℝ) ≤ (Bbox x p0 : ℝ) := by
  have hx0 := hs.x_pos
  have hD : 1 ≤ Dstar x := by
    unfold Dstar
    have hx1 : (1 : ℝ) ≤ x := hs.x_ge_one
    have := Real.one_le_rpow hx1 (show (0 : ℝ) ≤ 1 / 1000000 by norm_num)
    simpa using this
  have h2p0 : x ^ (2 - delta) ≤ ((2 * p0 : ℕ) : ℝ) := by
    push_cast; linarith
  have hHge := H_ge_one_of_large hs h2p0
  have hHgeR : (1 : ℝ) ≤ (H x (2 * p0) : ℝ) := by exact_mod_cast hHge
  have hprod : (1 : ℝ) ≤ Dstar x * (H x (2 * p0) : ℝ) := by nlinarith
  have hceil := Nat.le_ceil (Dstar x * (H x (2 * p0) : ℝ))
  unfold Bbox
  linarith

lemma log_ravg_upper {x : ℝ} {F : Finset ℕ} {p0 Qhi : ℕ}
    (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ))
    (hgam_hi : gammaOf x p0 ≤ 2.34)
    (hFne : F.Nonempty)
    (hMlo : (1 + (1 - delta)) * L x - 4 * Real.log (L x) ≤
      Real.log (F.card : ℝ))
    (hlogQ : Real.log (2 * (Qhi : ℝ) * (Tzero x : ℝ) + 1) ≤ x) :
    Real.log (ravgBound F (Bbox x p0) p0 Qhi (Tzero x)) ≤
      rExp (gammaOf x p0) * L x + 100 * Real.log (L x) + 30 := by
  have hx0 := hs.x_pos
  have hxexp : Real.exp (L x) = x := by
    dsimp [L]
    exact Real.exp_log hx0
  have hLpos := hs.L_pos
  have hL1 := hs.L_ge_one
  have hLbig := hs.L_ge_billion
  have hlogp0 : Real.log (p0 : ℝ) = gammaOf x p0 * L x := by
    unfold gammaOf
    field_simp [ne_of_gt hLpos]
  have hp0pos : (0 : ℝ) < (p0 : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hp0
  have hp0_ge_one : (1 : ℝ) ≤ (p0 : ℝ) := by
    have hx1 := hs.x_ge_one
    have hpow : (1 : ℝ) ≤ x ^ (2 - delta) := Real.one_le_rpow hx1 (by unfold delta; norm_num)
    exact le_trans hpow hp0
  have hp0_gt1 : (1 : ℝ) < (p0 : ℝ) := by
    have hxle : x ≤ x ^ (2 - delta) := by
      have hle := Real.rpow_le_rpow_of_exponent_le (hs.x_ge_one)
        (show (1 : ℝ) ≤ 2 - delta by unfold delta; norm_num)
      simpa using hle
    have hxbig := hs.hx_big
    linarith
  have hlogp0pos : 0 < Real.log (p0 : ℝ) := Real.log_pos hp0_gt1
  have hγlower := gamma_lower hs hp0
  have hlogp0_ge_L : L x ≤ Real.log (p0 : ℝ) := by
    rw [hlogp0]
    have hγ1 : (1 : ℝ) ≤ gammaOf x p0 := by
      unfold delta at hγlower
      norm_num at hγlower
      linarith
    have := mul_le_mul_of_nonneg_right hγ1 (le_of_lt hLpos)
    linarith
  have hBge := Bbox_ge_one hs hp0
  have hBpos : (0 : ℝ) < (Bbox x p0 : ℝ) := lt_of_lt_of_le zero_lt_one hBge
  have hLB := log_Bbox_upper hs hp0
  have hLBp : Real.log (Bbox x p0 : ℝ) ≤
      (gammaOf x p0 - 1 + epsStar) * L x + 2 * Real.log 2 := by
    rw [hlogp0] at hLB
    nlinarith [hLpos]
  have hT0ge1 : 1 ≤ Tzero x := Tzero_ge_one x (hs.x_ge_one)
  have hT0pos : (0 : ℝ) < (Tzero x : ℝ) := by
    exact_mod_cast Tzero_pos hx0
  have hlogLnn : 0 ≤ Real.log (L x) := Real.log_nonneg hL1
  have hTlog := log_Tzero_bounds hs
  have hFcardpos : (0 : ℝ) < (F.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hFne
  have hMpos : (0 : ℝ) < (F.card : ℝ) := hFcardpos
  -- positivity of `ravgBound` terms
  have hXge1 : (1 : ℝ) ≤ 2 * (Qhi : ℝ) * (Tzero x : ℝ) + 1 := by
    have hQnn : (0 : ℝ) ≤ (Qhi : ℝ) := by positivity
    have hTge : (1 : ℝ) ≤ (Tzero x : ℝ) := by exact_mod_cast hT0ge1
    nlinarith
  have hlogXnn : 0 ≤ Real.log (2 * (Qhi : ℝ) * (Tzero x : ℝ) + 1) :=
    Real.log_nonneg hXge1
  set Aterm : ℝ := 24 * (Bbox x p0 : ℝ) ^ 2 / (p0 : ℝ) with hAdef
  set Eterm : ℝ := 9 * (Tzero x : ℝ) *
      (Real.log (2 * (Qhi : ℝ) * (Tzero x : ℝ) + 1) / Real.log (p0 : ℝ)) /
        (F.card : ℝ) with hEdef
  set Bterm : ℝ := 6 * (Bbox x p0 : ℝ) * (1 / (Tzero x : ℝ) + Eterm) with hBdef
  have hApos : 0 < Aterm := by
    rw [hAdef]; positivity
  have hEterm_nn : 0 ≤ Eterm := by
    rw [hEdef]
    apply div_nonneg
    · apply mul_nonneg (by positivity)
      exact div_nonneg hlogXnn (le_of_lt hlogp0pos)
    · exact le_of_lt hFcardpos
  have hbr_pos : 0 < 1 / (Tzero x : ℝ) + Eterm := by
    have : 0 < 1 / (Tzero x : ℝ) := by positivity
    linarith
  have hBterm_pos : 0 < Bterm := by
    rw [hBdef]
    exact mul_pos (mul_pos (by norm_num) hBpos) hbr_pos
  have hravg_eq : ravgBound F (Bbox x p0) p0 Qhi (Tzero x) = Aterm + Bterm := by
    rw [hAdef, hBdef, hEdef]
    unfold ravgBound
    ring
  -- bound on log Aterm
  have hlogA_le : Real.log Aterm ≤ rExp (gammaOf x p0) * L x := by
    have hlogA_eq : Real.log Aterm =
        Real.log 24 + 2 * Real.log (Bbox x p0 : ℝ) - Real.log (p0 : ℝ) := by
      rw [hAdef]
      rw [Real.log_div (by positivity) (ne_of_gt hp0pos)]
      rw [Real.log_mul (by norm_num : (24 : ℝ) ≠ 0) (by positivity)]
      rw [Real.log_pow]
      ring
    rw [hlogA_eq, hlogp0]
    have hlog24 : Real.log 24 ≤ 5 := by
      have hle : (24 : ℝ) ≤ (2 : ℝ) ^ 5 := by norm_num
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 24) hle
      rw [Real.log_pow] at h
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      push_cast at h
      linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have h2LB : 2 * Real.log (Bbox x p0 : ℝ) ≤
        2 * ((gammaOf x p0 - 1 + epsStar) * L x + 2 * Real.log 2) :=
      mul_le_mul_of_nonneg_left hLBp (by norm_num)
    have hcoef : (gammaOf x p0 - 2 + 2 * epsStar) * L x ≤
        rExp (gammaOf x p0) * L x - (1 / 10) * L x := by
      unfold rExp
      have hcoef' : (gammaOf x p0 - 2 + 2 * epsStar) ≤
          gammaOf x p0 - 1 - (1 - delta) / 2 + epsStar - 1 / 10 := by
        unfold delta epsStar; linarith
      have hmul := mul_le_mul_of_nonneg_right hcoef' (le_of_lt hLpos)
      linarith
    have hconst : Real.log 24 + 4 * Real.log 2 ≤ (1 / 10) * L x := by
      linarith [hlog24, hlog2, hLbig]
    linarith
  -- main estimate for Eterm * T0
  have hE_T0_le : Eterm * (Tzero x : ℝ) ≤ 36 * (L x) ^ 3 := by
    have hT0sq : (Tzero x : ℝ) ^ 2 ≤ 4 * Real.exp ((1 - delta) * L x) := by
      have hle := Tzero_le_two_rpow hs
      have hrpow : x ^ ((1 - delta) / 2) = Real.exp (((1 - delta) / 2) * L x) := by
        rw [Real.rpow_def_of_pos hx0]
        congr 1
        dsimp [L]
        ring
      rw [hrpow] at hle
      have hsq : (Tzero x : ℝ) ^ 2 ≤ 4 * (Real.exp (((1 - delta) / 2) * L x)) ^ 2 := by
        have hle' : (Tzero x : ℝ) ≤ 2 * Real.exp (((1 - delta) / 2) * L x) := hle
        have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (Tzero x : ℝ)) hle' 2
        nlinarith
      have hexp2 : (Real.exp (((1 - delta) / 2) * L x)) ^ 2 =
          Real.exp ((1 - delta) * L x) := by
        rw [pow_two, ← Real.exp_add]
        congr 1; ring
      linarith
    have hMexp : Real.exp ((1 + (1 - delta)) * L x - 4 * Real.log (L x)) ≤
        (F.card : ℝ) := by
      have h := Real.exp_le_exp.mpr hMlo
      rwa [Real.exp_log hMpos] at h
    have hexp_split : Real.exp ((1 + (1 - delta)) * L x - 4 * Real.log (L x)) =
        x * Real.exp ((1 - delta) * L x) / (L x) ^ 4 := by
      have h4 : Real.exp (4 * Real.log (L x)) = (L x) ^ 4 := by
        have hrew : (4 : ℝ) * Real.log (L x) = (4 : ℕ) * Real.log (L x) := by
          push_cast; ring
        rw [hrew, Real.exp_nat_mul, Real.exp_log hLpos]
      have hsub : (1 + (1 - delta)) * L x - 4 * Real.log (L x) =
          L x + (1 - delta) * L x - 4 * Real.log (L x) := by ring
      rw [hsub, Real.exp_sub]
      rw [Real.exp_add]
      rw [h4]
      rw [hxexp]
    have hM_ge : x * Real.exp ((1 - delta) * L x) / (L x) ^ 4 ≤ (F.card : ℝ) := by
      rw [← hexp_split]
      exact hMexp
    have hMpos_exp : 0 < x * Real.exp ((1 - delta) * L x) / (L x) ^ 4 := by positivity
    have hden_ge : L x * (x * Real.exp ((1 - delta) * L x) / (L x) ^ 4) ≤
        Real.log (p0 : ℝ) * (F.card : ℝ) := by
      apply mul_le_mul hlogp0_ge_L hM_ge (le_of_lt hMpos_exp) (le_of_lt hlogp0pos)
    have hden_pos : 0 < Real.log (p0 : ℝ) * (F.card : ℝ) :=
      mul_pos hlogp0pos hFcardpos
    have hnum_le : (Tzero x : ℝ) ^ 2 *
        Real.log (2 * (Qhi : ℝ) * (Tzero x : ℝ) + 1) ≤
        4 * Real.exp ((1 - delta) * L x) * x := by
      apply mul_le_mul hT0sq hlogQ hlogXnn (by positivity)
    have hratio : (Tzero x : ℝ) ^ 2 *
        Real.log (2 * (Qhi : ℝ) * (Tzero x : ℝ) + 1) /
          (Real.log (p0 : ℝ) * (F.card : ℝ)) ≤ 4 * (L x) ^ 3 := by
      have hone : 1 / Real.log (p0 : ℝ) ≤ 1 / L x := by
        rw [one_div_le_one_div hlogp0pos hLpos]
        exact hlogp0_ge_L
      calc (Tzero x : ℝ) ^ 2 * Real.log (2 * (Qhi : ℝ) * (Tzero x : ℝ) + 1) /
            (Real.log (p0 : ℝ) * (F.card : ℝ))
          = ((Tzero x : ℝ) ^ 2 * Real.log (2 * (Qhi : ℝ) * (Tzero x : ℝ) + 1) /
              (F.card : ℝ)) / Real.log (p0 : ℝ) := by ring
        _ ≤ ((4 * Real.exp ((1 - delta) * L x) * x) / (F.card : ℝ)) /
              Real.log (p0 : ℝ) := by
              apply div_le_div_of_nonneg_right _ (le_of_lt hlogp0pos)
              exact div_le_div_of_nonneg_right hnum_le (le_of_lt hFcardpos)
        _ = 4 * Real.exp ((1 - delta) * L x) * x /
              (Real.log (p0 : ℝ) * (F.card : ℝ)) := by ring
        _ ≤ 4 * Real.exp ((1 - delta) * L x) * x /
              (L x * (x * Real.exp ((1 - delta) * L x) / (L x) ^ 4)) := by
              apply div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = 4 * (L x) ^ 3 := by
              field_simp [ne_of_gt hLpos, ne_of_gt hx0]
    have hET0_eq : Eterm * (Tzero x : ℝ) =
        9 * ((Tzero x : ℝ) ^ 2 *
          Real.log (2 * (Qhi : ℝ) * (Tzero x : ℝ) + 1) /
            (Real.log (p0 : ℝ) * (F.card : ℝ))) := by
      rw [hEdef]
      field_simp [ne_of_gt hlogp0pos, ne_of_gt hFcardpos]
    rw [hET0_eq]
    have h9 := mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 9)
    linarith
  have hE_le : Eterm ≤ 36 * (L x) ^ 3 / (Tzero x : ℝ) := by
    rw [le_div_iff₀ hT0pos]
    exact hE_T0_le
  have hbr_le : 1 / (Tzero x : ℝ) + Eterm ≤ (1 + 36 * (L x) ^ 3) / (Tzero x : ℝ) := by
    have : (1 + 36 * (L x) ^ 3) / (Tzero x : ℝ) =
        1 / (Tzero x : ℝ) + 36 * (L x) ^ 3 / (Tzero x : ℝ) := by ring
    rw [this]
    linarith
  have hbr_log : Real.log (1 / (Tzero x : ℝ) + Eterm) ≤
      4 * Real.log (L x) + 6 - ((1 - delta) / 2) * L x := by
    have h1 : Real.log (1 / (Tzero x : ℝ) + Eterm) ≤
        Real.log ((1 + 36 * (L x) ^ 3) / (Tzero x : ℝ)) := by
      apply Real.log_le_log (by linarith) hbr_le
    have h2 : Real.log ((1 + 36 * (L x) ^ 3) / (Tzero x : ℝ)) =
        Real.log (1 + 36 * (L x) ^ 3) - Real.log (Tzero x : ℝ) := by
      rw [Real.log_div (by positivity) (ne_of_gt hT0pos)]
    have h3 : Real.log (1 + 36 * (L x) ^ 3) ≤ 4 * Real.log (L x) + 5 := by
      have hle : 1 + 36 * (L x) ^ 3 ≤ (2 * L x) ^ 4 := by
        have hL3ge1 : (1 : ℝ) ≤ (L x) ^ 3 := by
          have := pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hL1 3
          simpa using this
        have h16L : (37 : ℝ) ≤ 16 * L x := by linarith
        have hmul : 37 * (L x) ^ 3 ≤ 16 * L x * (L x) ^ 3 :=
          mul_le_mul_of_nonneg_right h16L (by positivity)
        have h36 : 36 * (L x) ^ 3 + 1 ≤ 37 * (L x) ^ 3 := by nlinarith
        calc 1 + 36 * (L x) ^ 3 ≤ 37 * (L x) ^ 3 := by linarith
          _ ≤ 16 * L x * (L x) ^ 3 := hmul
          _ = (2 * L x) ^ 4 := by ring
      have hlog := Real.log_le_log (by positivity) hle
      rw [Real.log_pow] at hlog
      have hlog2L : Real.log (2 * L x) = Real.log 2 + Real.log (L x) := by
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hLpos)]
      rw [hlog2L] at hlog
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      push_cast at hlog
      nlinarith
    have h4 : ((1 - delta) / 2) * L x ≤ Real.log (Tzero x : ℝ) := hTlog.1
    linarith
  -- bound on log Bterm
  have hlogB_le : Real.log Bterm ≤
      rExp (gammaOf x p0) * L x + 4 * Real.log (L x) + 12 := by
    have hlogB_eq : Real.log Bterm =
        Real.log 6 + Real.log (Bbox x p0 : ℝ) +
          Real.log (1 / (Tzero x : ℝ) + Eterm) := by
      rw [hBdef]
      rw [show 6 * (Bbox x p0 : ℝ) * (1 / (Tzero x : ℝ) + Eterm) =
          6 * ((Bbox x p0 : ℝ) * (1 / (Tzero x : ℝ) + Eterm)) by ring]
      rw [Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) (by positivity)]
      rw [Real.log_mul hBpos.ne' hbr_pos.ne']
      ring
    rw [hlogB_eq]
    have hlog6 : Real.log 6 ≤ 3 := by
      have hle : (6 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 6) hle
      rw [Real.log_pow] at h
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      push_cast at h
      linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hcomb : Real.log 6 + 2 * Real.log 2 + 6 ≤ 12 := by
      linarith [hlog6, hlog2]
    have hr : rExp (gammaOf x p0) * L x =
        (gammaOf x p0 - 1 + epsStar) * L x - ((1 - delta) / 2) * L x := by
      unfold rExp
      ring
    nlinarith
  rw [hravg_eq]
  have hlogsum := log_add_le_max hApos hBterm_pos
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hmax : max (Real.log Aterm) (Real.log Bterm) ≤
      rExp (gammaOf x p0) * L x + 100 * Real.log (L x) + 20 := by
    apply max_le
    · have hnn : 0 ≤ 100 * Real.log (L x) + 20 := by linarith
      linarith
    · linarith
  linarith

end

end P312III
