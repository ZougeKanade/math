import P312III.Thm4Asymp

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

lemma eventually_log_pow_le_rpow (K : ℕ) (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ K ≤ c * x ^ a := by
  have hso := (isLittleO_log_rpow_rpow_atTop (r := (K : ℝ)) (s := a) ha).bound hc
  filter_upwards [hso, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog_pow_eq : Real.log x ^ (K : ℝ) = (Real.log x) ^ K := by
    rw [Real.rpow_natCast]
  rw [hlog_pow_eq, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hlog_nonneg K), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith) a)] at hx
  exact hx

/-- Absolute constant `σ` used in Lemma 6.1. -/
def sigma61 : ℝ := (1 : ℝ) / 1000000

/-- Exponent `ε_* = 10^{-6}` of `D_*`. -/
def epsStar : ℝ := (1 : ℝ) / 1000000

/-- Final negative exponent margin. -/
def marginEta : ℝ := (1 : ℝ) / 100000

/-- Error budget for asymptotic estimates. -/
def errBudget : ℝ := (1 : ℝ) / 100000

/-- Threshold parameter `T_0` in the average lattice bound. -/
def Tzero (x : ℝ) : ℕ := Nat.ceil (x ^ ((1 - delta) / 2))

/-- Uniform integer bound for short-difference coefficients on a dyadic class. -/
def Bbox (x : ℝ) (p0 : ℕ) : ℕ :=
  Nat.ceil (Dstar x * (H x (2 * p0) : ℝ))

/-- Sample size parameter `n` of Lemma 6.1. -/
def nSample (x : ℝ) (p0 : ℕ) : ℕ :=
  Nat.ceil (x / Real.log ((H x p0 + 1 : ℕ) : ℝ)) + 4

/-- Front size for a sample union of size `l`. -/
def frontSize (x : ℝ) (l : ℕ) : ℕ := l / 2 + Nat.ceil ((l : ℝ) / L x)

/-- Lower dyadic starting exponent from the independence threshold. -/
def rStart (p0 B : ℕ) : ℕ :=
  if B = 0 then 0 else Nat.log 2 ((p0 - 1) / (2 * B))

/-- Upper dyadic exponent from the numerator bound `K_l`. -/
def rEnd (x : ℝ) (p0 l : ℕ) : ℕ :=
  Nat.log 2 (Nat.ceil (coeffK x p0 l)) + 1

/-- Bundled asymptotic simplification conditions, eventually true as `x → ∞`. -/
structure AnalyticSmall (x : ℝ) : Prop where
  hx_big : 10000 ≤ x
  hL_big : 1000000000 ≤ L x
  hlogL_small : Real.log (L x) ≤ (1 / 1000000000 : ℝ) * L x
  hLpow_small : (L x) ^ 8 ≤ (errBudget / 1000) * x
  hp0_dom : 100 * x * L x ≤ x ^ (2 - delta)

lemma eventually_analytic_small : ∀ᶠ x : ℝ in atTop, AnalyticSmall x := by
  have h1 : ∀ᶠ x : ℝ in atTop, 10000 ≤ x := eventually_ge_atTop 10000
  have h2 : ∀ᶠ x : ℝ in atTop, 1000000000 ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1000000000)
  have h3 : ∀ᶠ x : ℝ in atTop, Real.log (L x) ≤ (1 / 1000000000 : ℝ) * L x :=
    eventually_log_log_le_mul_log (1 / 1000000000 : ℝ) (by norm_num)
  have h4 : ∀ᶠ x : ℝ in atTop, (L x) ^ 8 ≤ (errBudget / 1000) * x ^ ((1 : ℝ) / 2) :=
    eventually_log_pow_le_rpow 8 ((1 : ℝ) / 2) (errBudget / 1000) (by norm_num)
      (by unfold errBudget; norm_num)
  have h5 : ∀ᶠ x : ℝ in atTop, Real.log x ≤ (1 / 100 : ℝ) * x ^ (1 - delta) := by
    have hδpos : (0 : ℝ) < 1 - delta := by unfold delta; norm_num
    have h := (isLittleO_log_rpow_atTop hδpos).bound (show (0 : ℝ) < 1 / 100 by norm_num)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hx' : |Real.log x| ≤ (1 / 100) * |x ^ (1 - delta)| := by
      simpa [Real.norm_eq_abs] using hx
    rw [abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (Real.rpow_nonneg (le_of_lt hxpos) _)] at hx'
    exact hx'
  filter_upwards [h1, h2, h3, h4, h5, eventually_ge_atTop (1 : ℝ)] with
    x hx1 hx2 hx3 hx4 hx5 hxpos1
  refine ⟨hx1, hx2, hx3, ?_, ?_⟩
  · have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hxpos1
    have hsqrt_le : x ^ ((1 : ℝ) / 2) ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_le hxpos1 (by norm_num : (1 : ℝ) / 2 ≤ 1)
      simpa using this
    have hc_nonneg : 0 ≤ errBudget / 1000 := by unfold errBudget; positivity
    calc (L x) ^ 8 ≤ (errBudget / 1000) * x ^ ((1 : ℝ) / 2) := hx4
      _ ≤ (errBudget / 1000) * x := mul_le_mul_of_nonneg_left hsqrt_le hc_nonneg
  · have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hxpos1
    have hmul : 100 * x * Real.log x ≤ 100 * x * ((1 / 100) * x ^ (1 - delta)) := by
      have hxnonneg : 0 ≤ 100 * x := by positivity
      exact mul_le_mul_of_nonneg_left hx5 hxnonneg
    have heq : 100 * x * ((1 / 100) * x ^ (1 - delta)) = x ^ (2 - delta) := by
      have hpow : x * x ^ (1 - delta) = x ^ (2 - delta) := by
        have hsum : (1 : ℝ) + (1 - delta) = 2 - delta := by ring
        calc x * x ^ (1 - delta) = x ^ (1 : ℝ) * x ^ (1 - delta) := by rw [Real.rpow_one]
          _ = x ^ ((1 : ℝ) + (1 - delta)) := by rw [Real.rpow_add hxpos]
          _ = x ^ (2 - delta) := by rw [hsum]
      calc 100 * x * ((1 / 100) * x ^ (1 - delta))
          = (100 * (1 / 100)) * (x * x ^ (1 - delta)) := by ring
        _ = x ^ (2 - delta) := by rw [hpow]; norm_num
    rw [heq] at hmul
    simpa [L] using hmul

lemma H_le_aux {x : ℝ} (hx : 0 < x) (hLpos : 0 < L x) (p : ℕ) :
    (H x p : ℝ) ≤ (p : ℝ) / (3 * x * L x) := by
  unfold H b0
  set y : ℝ := 3 * x / L x
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have hLsq_pos : 0 < (L x) ^ 2 := by positivity
  have hb0_ge : y ≤ (Nat.ceil y : ℝ) := Nat.le_ceil y
  have hb0_pos : 0 < (Nat.ceil y : ℝ) := lt_of_lt_of_le hy_pos hb0_ge
  have hden_pos : 0 < (Nat.ceil y : ℝ) * (L x) ^ 2 := mul_pos hb0_pos hLsq_pos
  have hden_ge : 3 * x * L x ≤ (Nat.ceil y : ℝ) * (L x) ^ 2 := by
    dsimp [y] at hb0_ge
    have h1 : (3 * x / L x) * (L x) ^ 2 ≤ (Nat.ceil (3 * x / L x) : ℝ) * (L x) ^ 2 :=
      mul_le_mul_of_nonneg_right hb0_ge (le_of_lt hLsq_pos)
    have heq : (3 * x / L x) * (L x) ^ 2 = 3 * x * L x := by
      field_simp [ne_of_gt hLpos]
    linarith
  have hfloor := Nat.floor_le (show 0 ≤ (p : ℝ) / ((Nat.ceil y : ℝ) * (L x) ^ 2) by positivity)
  calc
    (Nat.floor ((p : ℝ) / ((Nat.ceil y : ℝ) * (L x) ^ 2)) : ℝ)
        ≤ (p : ℝ) / ((Nat.ceil y : ℝ) * (L x) ^ 2) := hfloor
    _ ≤ (p : ℝ) / (3 * x * L x) := by
          have hpnonneg : (0 : ℝ) ≤ (p : ℝ) := by positivity
          rw [div_le_div_iff₀ hden_pos (by positivity)]
          have := mul_le_mul_of_nonneg_left hden_ge hpnonneg
          nlinarith

lemma H_add_one_gt_aux {x : ℝ} (hx : 0 < x) (hL1 : 1 ≤ L x) (p : ℕ) :
    (p : ℝ) / (4 * x * L x) < (H x p : ℝ) + 1 := by
  unfold H b0
  set y : ℝ := 3 * x / L x
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hL1
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have hlog_le : L x ≤ x := by
    have h := Real.log_le_sub_one_of_pos hx
    dsimp [L]
    linarith
  have hy_ge3 : 3 ≤ y := by
    dsimp [y]
    have hxL : 1 ≤ x / L x := by
      rw [le_div_iff₀ hLpos]
      linarith
    calc (3 : ℝ) = 3 * 1 := by ring
      _ ≤ 3 * (x / L x) := mul_le_mul_of_nonneg_left hxL (by norm_num)
      _ = 3 * x / L x := by ring
  have hb0_lt : (Nat.ceil y : ℝ) < y + 1 := Nat.ceil_lt_add_one (by positivity)
  have hy_bound : y + 1 ≤ (4 / 3) * y := by nlinarith
  have hb0_le : (Nat.ceil y : ℝ) ≤ 4 * x / L x := by
    have : (4 / 3) * y = 4 * x / L x := by
      dsimp [y]; field_simp [ne_of_gt hLpos]
    linarith
  have hLsq_pos : 0 < (L x) ^ 2 := by positivity
  have hb0_pos : 0 < (Nat.ceil y : ℝ) := lt_of_lt_of_le hy_pos (Nat.le_ceil y)
  have hden_pos : 0 < (Nat.ceil y : ℝ) * (L x) ^ 2 := mul_pos hb0_pos hLsq_pos
  have hden_le : (Nat.ceil y : ℝ) * (L x) ^ 2 ≤ 4 * x * L x := by
    have := mul_le_mul_of_nonneg_right hb0_le (le_of_lt hLsq_pos)
    have heq : (4 * x / L x) * (L x) ^ 2 = 4 * x * L x := by
      field_simp [ne_of_gt hLpos]
    linarith
  have hfloor_gt : (p : ℝ) / ((Nat.ceil y : ℝ) * (L x) ^ 2) <
      (Nat.floor ((p : ℝ) / ((Nat.ceil y : ℝ) * (L x) ^ 2)) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hge : (p : ℝ) / (4 * x * L x) ≤
      (p : ℝ) / ((Nat.ceil y : ℝ) * (L x) ^ 2) := by
    have hpnonneg : (0 : ℝ) ≤ (p : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    have := mul_le_mul_of_nonneg_left hden_le hpnonneg
    nlinarith
  linarith

lemma H_mono {x : ℝ} (hx : 0 < x) (hLpos : 0 < L x) {p q : ℕ} (hpq : p ≤ q) :
    H x p ≤ H x q := by
  unfold H
  have hden_pos : 0 < (b0 x : ℝ) * (L x) ^ 2 := by
    have hb0_pos : (0 : ℝ) < (b0 x : ℝ) := by
      unfold b0
      have : 0 < 3 * x / L x := by positivity
      exact lt_of_lt_of_le this (Nat.le_ceil _)
    positivity
  apply Nat.floor_mono
  apply div_le_div_of_nonneg_right _ (le_of_lt hden_pos)
  exact_mod_cast hpq

noncomputable def gammaOf (x : ℝ) (p0 : ℕ) : ℝ :=
  Real.log (p0 : ℝ) / L x

noncomputable def sExp (g : ℝ) : ℝ :=
  max (3 * g - 4 + 4 * epsStar) (2 * g - 2 + 4 * epsStar)

noncomputable def rExp (g : ℝ) : ℝ :=
  g - 1 - (1 - delta) / 2 + epsStar

noncomputable def deltaL (x : ℝ) : ℝ :=
  (1 / 10000000 : ℝ) * L x

lemma H_ge_one_of_large {x : ℝ} {p : ℕ} (hs : AnalyticSmall x)
    (hp : x ^ (2 - delta) ≤ (p : ℝ)) : 1 ≤ H x p := by
  have hx0 : 0 < x := by have := hs.hx_big; linarith
  have hLpos : 0 < L x := by have := hs.hL_big; linarith
  have hL1 : 1 ≤ L x := by have := hs.hL_big; linarith
  have hgt := H_add_one_gt_aux hx0 hL1 p
  have hpge : 100 * x * L x ≤ (p : ℝ) := le_trans hs.hp0_dom hp
  have hfrac : 10 ≤ (p : ℝ) / (4 * x * L x) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * x * L x)]
    nlinarith [mul_pos hx0 hLpos]
  have hHposR : (0 : ℝ) < (H x p : ℝ) := by linarith
  have hHposNat : 0 < H x p := by exact_mod_cast hHposR
  have hHgeNat : 1 ≤ H x p := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hHposNat)
  exact hHgeNat

lemma gamma_lower {x : ℝ} {p0 : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ)) :
    2 - delta ≤ gammaOf x p0 := by
  have hx0 : 0 < x := by have := hs.hx_big; linarith
  have hLpos : 0 < L x := by have := hs.hL_big; linarith
  have hp0pos : (0 : ℝ) < (p0 : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hp0
  have hlog_le : Real.log (x ^ (2 - delta)) ≤ Real.log (p0 : ℝ) :=
    Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hp0
  have hlogx : Real.log (x ^ (2 - delta)) = (2 - delta) * L x := by
    rw [Real.log_rpow hx0]
    rfl
  rw [hlogx] at hlog_le
  unfold gammaOf
  rw [le_div_iff₀ hLpos]
  linarith

lemma log_H_add_one_bounds {x : ℝ} {p0 : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ)) :
    Real.log (p0 : ℝ) - L x - Real.log (L x) - 3 ≤
        Real.log ((H x p0 + 1 : ℕ) : ℝ) ∧
      Real.log ((H x p0 + 1 : ℕ) : ℝ) ≤
        Real.log (p0 : ℝ) - L x - Real.log (L x) := by
  have hx0 : 0 < x := by have := hs.hx_big; linarith
  have hLbig : 1000000000 ≤ L x := hs.hL_big
  have hLpos : 0 < L x := by linarith
  have hL1 : 1 ≤ L x := by linarith
  have hp0pos : (0 : ℝ) < (p0 : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hp0
  have hp0ge : 100 * x * L x ≤ (p0 : ℝ) :=
    le_trans hs.hp0_dom hp0
  have hxLpos : 0 < x * L x := mul_pos hx0 hLpos
  have hden_ge : 100 * x * L x ≤ (p0 : ℝ) := hp0ge
  have h6_le : 6 * x * L x ≤ (p0 : ℝ) := by nlinarith
  have h1_le : 1 ≤ (p0 : ℝ) / (6 * x * L x) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 6 * x * L x)]
    simpa using h6_le
  -- lower bound
  have hlower : (p0 : ℝ) / (4 * x * L x) <
      ((H x p0 + 1 : ℕ) : ℝ) := by
    have h := H_add_one_gt_aux hx0 hL1 p0
    simpa [Nat.cast_add] using h
  have hlog_lower :
      Real.log (p0 : ℝ) - L x - Real.log (L x) - 3 ≤
        Real.log ((H x p0 + 1 : ℕ) : ℝ) := by
    have hlog := Real.log_le_log (by positivity) (le_of_lt hlower)
    have heq : Real.log ((p0 : ℝ) / (4 * x * L x)) =
        Real.log (p0 : ℝ) - L x - Real.log (L x) - Real.log 4 := by
      rw [Real.log_div (ne_of_gt hp0pos) (by positivity : (4 : ℝ) * x * L x ≠ 0)]
      rw [Real.log_mul (by positivity : (4 : ℝ) * x ≠ 0) (ne_of_gt hLpos)]
      rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (ne_of_gt hx0)]
      rw [show Real.log x = L x from rfl]
      ring
    rw [heq] at hlog
    have hlog4 : Real.log 4 ≤ 3 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    linarith
  -- upper bound
  have hupper_val : ((H x p0 + 1 : ℕ) : ℝ) ≤ (p0 : ℝ) / (2 * x * L x) := by
    have hH := H_le_aux hx0 hLpos p0
    have hstep : (p0 : ℝ) / (3 * x * L x) + 1 ≤ (p0 : ℝ) / (2 * x * L x) := by
      have h1 := h1_le
      have hadd : (p0 : ℝ) / (3 * x * L x) + 1 ≤
          (p0 : ℝ) / (3 * x * L x) + (p0 : ℝ) / (6 * x * L x) := by
        exact add_le_add le_rfl h1
      have heq : (p0 : ℝ) / (3 * x * L x) + (p0 : ℝ) / (6 * x * L x) =
          (p0 : ℝ) / (2 * x * L x) := by
        field_simp [ne_of_gt hx0, ne_of_gt hLpos]
        ring
      linarith
    have hcast : ((H x p0 + 1 : ℕ) : ℝ) = (H x p0 : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith
  have hlog_upper :
      Real.log ((H x p0 + 1 : ℕ) : ℝ) ≤
        Real.log (p0 : ℝ) - L x - Real.log (L x) := by
    have hlog := Real.log_le_log (by positivity) hupper_val
    have heq : Real.log ((p0 : ℝ) / (2 * x * L x)) =
        Real.log (p0 : ℝ) - L x - Real.log (L x) - Real.log 2 := by
      rw [Real.log_div (ne_of_gt hp0pos) (by positivity : (2 : ℝ) * x * L x ≠ 0)]
      rw [Real.log_mul (by positivity : (2 : ℝ) * x ≠ 0) (ne_of_gt hLpos)]
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hx0)]
      rw [show Real.log x = L x from rfl]
      ring
    rw [heq] at hlog
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  exact ⟨hlog_lower, hlog_upper⟩

lemma log_Bbox_upper {x : ℝ} {p0 : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ)) :
    Real.log (Bbox x p0 : ℝ) ≤
      Real.log (p0 : ℝ) - L x + epsStar * L x + 2 * Real.log 2 := by
  have hx0 : 0 < x := by have := hs.hx_big; linarith
  have hLpos : 0 < L x := by have := hs.hL_big; linarith
  have hL1 : 1 ≤ L x := by have := hs.hL_big; linarith
  have hp0pos : (0 : ℝ) < (p0 : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hp0
  have hp0ge : 100 * x * L x ≤ (p0 : ℝ) := le_trans hs.hp0_dom hp0
  -- lower bound on H(2 p0) to ensure the ceil argument is at least 1
  have hH_gt := H_add_one_gt_aux hx0 hL1 (2 * p0)
  have h2p0 : 100 * x * L x ≤ ((2 * p0 : ℕ) : ℝ) := by
    push_cast; linarith
  have harg_ge : (1 : ℝ) ≤ Dstar x * (H x (2 * p0) : ℝ) := by
    have hD_ge : 1 ≤ Dstar x := by
      unfold Dstar
      have hx1 : (1 : ℝ) ≤ x := by linarith [hs.hx_big]
      have := Real.rpow_le_rpow_of_exponent_le hx1 (show (0 : ℝ) ≤ 1 / 1000000 by norm_num)
      simpa using this
    have h2p0 : x ^ (2 - delta) ≤ ((2 * p0 : ℕ) : ℝ) := by
      push_cast
      have := hp0
      linarith
    have hHge := H_ge_one_of_large hs h2p0
    have hHgeR : (1 : ℝ) ≤ (H x (2 * p0) : ℝ) := by exact_mod_cast hHge
    nlinarith
  have hB_le : (Bbox x p0 : ℝ) ≤ 2 * (Dstar x * (H x (2 * p0) : ℝ)) := by
    unfold Bbox
    have hceil_lt : ((Nat.ceil (Dstar x * (H x (2 * p0) : ℝ)) : ℕ) : ℝ) <
        Dstar x * (H x (2 * p0) : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    -- convert strict to ≤ and use argument ≥1
    have hle : (Nat.ceil (Dstar x * (H x (2 * p0) : ℝ)) : ℝ) ≤
        Dstar x * (H x (2 * p0) : ℝ) + 1 := le_of_lt hceil_lt
    linarith
  have hBpos : (0 : ℝ) < (Bbox x p0 : ℝ) := by
    unfold Bbox
    have hceil_pos : 0 < Nat.ceil (Dstar x * (H x (2 * p0) : ℝ)) := by
      apply Nat.pos_of_ne_zero
      intro h0
      have hle := Nat.le_ceil (Dstar x * (H x (2 * p0) : ℝ))
      rw [h0] at hle
      have : (Dstar x * (H x (2 * p0) : ℝ)) ≤ 0 := by simpa using hle
      linarith
    exact_mod_cast hceil_pos
  have hlog_le := Real.log_le_log hBpos hB_le
  have hle_split : Real.log (2 * (Dstar x * (H x (2 * p0) : ℝ))) =
      Real.log 2 + Real.log (Dstar x) + Real.log (H x (2 * p0) : ℝ) := by
    have hHpos : (0 : ℝ) < (H x (2 * p0) : ℝ) := by
      have h2p0 : x ^ (2 - delta) ≤ ((2 * p0 : ℕ) : ℝ) := by
        push_cast; linarith
      have hHge := H_ge_one_of_large hs h2p0
      have hHgeR : (1 : ℝ) ≤ (H x (2 * p0) : ℝ) := by exact_mod_cast hHge
      linarith
    have hDpos : 0 < Dstar x := by
      unfold Dstar
      exact Real.rpow_pos_of_pos hx0 _
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)]
    rw [Real.log_mul (ne_of_gt hDpos) (ne_of_gt hHpos)]
    ring
  rw [hle_split] at hlog_le
  have hlogD : Real.log (Dstar x) = epsStar * L x := by
    unfold Dstar epsStar
    rw [Real.log_rpow hx0]
    rfl
  rw [hlogD] at hlog_le
  have hHle2 := H_le_aux hx0 hLpos (2 * p0)
  have hlogH : Real.log (H x (2 * p0) : ℝ) ≤
      Real.log ((2 * p0 : ℕ) : ℝ) - L x - Real.log (L x) := by
    have hHpos : (0 : ℝ) < (H x (2 * p0) : ℝ) := by
      have h2p0 : x ^ (2 - delta) ≤ ((2 * p0 : ℕ) : ℝ) := by
        push_cast; linarith
      have hHge := H_ge_one_of_large hs h2p0
      have hHgeR : (1 : ℝ) ≤ (H x (2 * p0) : ℝ) := by exact_mod_cast hHge
      linarith
    have hupper : (H x (2 * p0) : ℝ) ≤ ((2 * p0 : ℕ) : ℝ) / (3 * x * L x) := hHle2
    have hlog := Real.log_le_log hHpos hupper
    have hnumpos : (0 : ℝ) < ((2 * p0 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hdenpos : (0 : ℝ) < 3 * x * L x := by positivity
    have heq : Real.log (((2 * p0 : ℕ) : ℝ) / (3 * x * L x)) =
        Real.log ((2 * p0 : ℕ) : ℝ) - L x - Real.log (L x) - Real.log 3 := by
      rw [Real.log_div (ne_of_gt hnumpos) (ne_of_gt hdenpos)]
      rw [Real.log_mul (by positivity : (3 : ℝ) * x ≠ 0) (ne_of_gt hLpos)]
      rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hx0)]
      rw [show Real.log x = L x from rfl]
      ring
    rw [heq] at hlog
    have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    linarith
  have hlog2p : Real.log ((2 * p0 : ℕ) : ℝ) = Real.log 2 + Real.log (p0 : ℝ) := by
    push_cast
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hp0pos)]
  rw [hlog2p] at hlogH
  have hlogLpos : 0 ≤ Real.log (L x) := Real.log_nonneg (by linarith [hs.hL_big])
  nlinarith

lemma log_add_le_max {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (a + b) ≤ Real.log 2 + max (Real.log a) (Real.log b) := by
  have hmaxpos : 0 < max a b := lt_of_lt_of_le ha (le_max_left _ _)
  have hsum_le : a + b ≤ 2 * max a b := by
    have h1 : a ≤ max a b := le_max_left _ _
    have h2 : b ≤ max a b := le_max_right _ _
    linarith
  have hlog := Real.log_le_log (by linarith : 0 < a + b) hsum_le
  have hmul : Real.log (2 * max a b) = Real.log 2 + Real.log (max a b) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hmaxpos)]
  rw [hmul] at hlog
  have hmaxlog : Real.log (max a b) = max (Real.log a) (Real.log b) := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, max_eq_right (Real.log_le_log ha hab)]
    · rw [max_eq_left hba, max_eq_left (Real.log_le_log hb hba)]
  rw [hmaxlog] at hlog
  exact hlog

lemma log_smax_upper {x : ℝ} {p0 : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ)) (hgam_hi : gammaOf x p0 ≤ 2.34) :
    Real.log (smaxBound (Bbox x p0) p0) ≤
      sExp (gammaOf x p0) * L x + 3 * deltaL x := by
  have hx0 : 0 < x := by have := hs.hx_big; linarith
  have hLbig : 1000000000 ≤ L x := hs.hL_big
  have hLpos : 0 < L x := by linarith
  have hL1 : 1 ≤ L x := by linarith
  have hp0pos : (0 : ℝ) < (p0 : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hp0
  have hdelta_ge100 : 100 ≤ deltaL x := by
    unfold deltaL
    have : (1 / 10000000 : ℝ) * 1000000000 = 100 := by norm_num
    calc (100 : ℝ) = (1 / 10000000 : ℝ) * 1000000000 := by norm_num
      _ ≤ (1 / 10000000 : ℝ) * L x := mul_le_mul_of_nonneg_left hLbig (by norm_num)
  have hlogL_small : Real.log (L x) ≤ deltaL x / 100 := by
    have h := hs.hlogL_small
    unfold deltaL
    nlinarith [hLbig]
  -- bounds on B
  have hB_ge_one : (1 : ℝ) ≤ (Bbox x p0 : ℝ) := by
    have hD : 1 ≤ Dstar x := by
      unfold Dstar
      have hx1 : (1 : ℝ) ≤ x := by linarith [hs.hx_big]
      have := Real.rpow_le_rpow_of_exponent_le hx1 (show (0 : ℝ) ≤ 1 / 1000000 by norm_num)
      simpa using this
    have h2p0 : x ^ (2 - delta) ≤ ((2 * p0 : ℕ) : ℝ) := by
      push_cast; linarith
    have hHge := H_ge_one_of_large hs h2p0
    have hHgeR : (1 : ℝ) ≤ (H x (2 * p0) : ℝ) := by exact_mod_cast hHge
    have hprod : (1 : ℝ) ≤ Dstar x * (H x (2 * p0) : ℝ) := by nlinarith
    have hceil := Nat.le_ceil (Dstar x * (H x (2 * p0) : ℝ))
    unfold Bbox
    linarith
  have hBpos : (0 : ℝ) < (Bbox x p0 : ℝ) := lt_of_lt_of_le zero_lt_one hB_ge_one
  have hLB_le : Real.log (Bbox x p0 : ℝ) ≤
      (gammaOf x p0 - 1 + epsStar) * L x + 2 * Real.log 2 := by
    have h := log_Bbox_upper hs hp0
    have hlogp0 : Real.log (p0 : ℝ) = gammaOf x p0 * L x := by
      unfold gammaOf
      field_simp [ne_of_gt hLpos]
    rw [hlogp0] at h
    nlinarith [hLpos]
  have hLB_nonneg : 0 ≤ Real.log (Bbox x p0 : ℝ) := Real.log_nonneg hB_ge_one
  -- term 1
  set term1 : ℝ := 200000 * (Bbox x p0 : ℝ) ^ 4 / (p0 : ℝ)
  set term2 : ℝ := 1000 * (Bbox x p0 : ℝ) ^ 2 *
    (1 + Real.log (2 * (Bbox x p0 : ℝ) + 2))
  have hterm1_pos : 0 < term1 := by dsimp [term1]; positivity
  have hterm2_pos : 0 < term2 := by
    dsimp [term2]
    have hB1 : (1 : ℝ) ≤ (Bbox x p0 : ℝ) := hB_ge_one
    have hlogpos : 0 < 1 + Real.log (2 * (Bbox x p0 : ℝ) + 2) := by
      have harg : (1 : ℝ) < 2 * (Bbox x p0 : ℝ) + 2 := by linarith
      have := Real.log_pos harg
      linarith
    positivity
  have hlog_term1 : Real.log term1 ≤
      (3 * gammaOf x p0 - 4 + 4 * epsStar) * L x + deltaL x := by
    have hlogp0 : Real.log (p0 : ℝ) = gammaOf x p0 * L x := by
      unfold gammaOf; field_simp [ne_of_gt hLpos]
    have hconst : (0 : ℝ) ≤ (Bbox x p0 : ℝ) ^ 4 := by positivity
    have hdivpos : (0 : ℝ) < (p0 : ℝ) := hp0pos
    have hlog_eq : Real.log term1 =
        Real.log 200000 + 4 * Real.log (Bbox x p0 : ℝ) - Real.log (p0 : ℝ) := by
      dsimp [term1]
      rw [Real.log_div (by positivity) (ne_of_gt hp0pos)]
      rw [Real.log_mul (by norm_num : (200000 : ℝ) ≠ 0) (by positivity)]
      rw [Real.log_pow]
      ring
    rw [hlog_eq, hlogp0]
    have hlog2le : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hlog200 : Real.log 200000 ≤ 20 := by
      have hle : (200000 : ℝ) ≤ (2 : ℝ) ^ 18 := by norm_num
      have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 200000) hle
      rw [Real.log_pow] at hlog
      push_cast at hlog
      linarith
    have h4LB : 4 * Real.log (Bbox x p0 : ℝ) ≤
        4 * ((gammaOf x p0 - 1 + epsStar) * L x + 2 * Real.log 2) := by
      exact mul_le_mul_of_nonneg_left hLB_le (by norm_num)
    have hconst_le : Real.log 200000 + 8 * Real.log 2 ≤ deltaL x := by
      have : Real.log 200000 + 8 * Real.log 2 ≤ 28 := by linarith
      linarith
    nlinarith
  have hlog_term2 : Real.log term2 ≤
      (2 * gammaOf x p0 - 2 + 4 * epsStar) * L x + deltaL x := by
    have hB2pos : (0 : ℝ) < (Bbox x p0 : ℝ) ^ 2 := by positivity
    have hB1 : (1 : ℝ) ≤ (Bbox x p0 : ℝ) := hB_ge_one
    have h1log : 0 < 1 + Real.log (2 * (Bbox x p0 : ℝ) + 2) := by
      have harg : (1 : ℝ) < 2 * (Bbox x p0 : ℝ) + 2 := by linarith
      have := Real.log_pos harg
      linarith
    have hlog_eq : Real.log term2 =
        Real.log 1000 + 2 * Real.log (Bbox x p0 : ℝ) +
          Real.log (1 + Real.log (2 * (Bbox x p0 : ℝ) + 2)) := by
      dsimp [term2]
      have h1000 : (0 : ℝ) < 1000 := by norm_num
      rw [Real.log_mul (by positivity) (ne_of_gt h1log)]
      rw [Real.log_mul (by norm_num : (1000 : ℝ) ≠ 0) (by positivity)]
      rw [Real.log_pow]
      ring
    rw [hlog_eq]
    -- bound log(1+log(2B+2))
    have harg_le : 2 * (Bbox x p0 : ℝ) + 2 ≤ 4 * (Bbox x p0 : ℝ) := by
      have : (1 : ℝ) ≤ (Bbox x p0 : ℝ) := by
        have := hBpos; linarith
      linarith
    have hlog_arg_le : Real.log (2 * (Bbox x p0 : ℝ) + 2) ≤
        Real.log 4 + Real.log (Bbox x p0 : ℝ) := by
      have h := Real.log_le_log (by positivity) harg_le
      rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (ne_of_gt hBpos)] at h
      exact h
    have hlog4le : Real.log 4 ≤ 2 := by
      have hlog2le : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      have h4eq : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      have hlog4eq : Real.log 4 = 2 * Real.log 2 := by
        rw [h4eq, Real.log_pow]
        push_cast
        ring
      linarith
    have hinner_le : 1 + Real.log (2 * (Bbox x p0 : ℝ) + 2) ≤
        3 + Real.log (Bbox x p0 : ℝ) := by linarith
    have hinner_le2 : 3 + Real.log (Bbox x p0 : ℝ) ≤ 4 * L x := by
      have hcoef : gammaOf x p0 - 1 + epsStar ≤ 2 := by
        have heps : epsStar ≤ 1 / 10 := by unfold epsStar; norm_num
        linarith
      have hlog2 : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      have hcoefL : (gammaOf x p0 - 1 + epsStar) * L x ≤ 2 * L x :=
        mul_le_mul_of_nonneg_right hcoef (le_of_lt hLpos)
      have h5 : (5 : ℝ) ≤ 2 * L x := by linarith
      linarith
    have hlog_inner_le : Real.log (1 + Real.log (2 * (Bbox x p0 : ℝ) + 2)) ≤
        2 * deltaL x := by
      have hpos_inner : 0 < 1 + Real.log (2 * (Bbox x p0 : ℝ) + 2) := h1log
      have hinner_le2' : 1 + Real.log (2 * (Bbox x p0 : ℝ) + 2) ≤ 4 * L x :=
        le_trans hinner_le hinner_le2
      have hlog_mono := Real.log_le_log hpos_inner hinner_le2'
      have hlog_prod : Real.log (4 * L x) = Real.log 4 + Real.log (L x) := by
        rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (ne_of_gt hLpos)]
      rw [hlog_prod] at hlog_mono
      have hlog4le' : Real.log 4 ≤ 2 := hlog4le
      linarith
    have h1000 : Real.log 1000 ≤ 10 := by
      have hle : (1000 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
      have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1000) hle
      rw [Real.log_pow] at hlog
      have hlog2 : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      push_cast at hlog
      linarith
    have h2LB : 2 * Real.log (Bbox x p0 : ℝ) ≤
        2 * ((gammaOf x p0 - 1 + epsStar) * L x + 2 * Real.log 2) := by
      exact mul_le_mul_of_nonneg_left hLB_le (by norm_num)
    have hlog2le : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hconst_le : Real.log 1000 + 4 * Real.log 2 ≤ deltaL x := by
      linarith [h1000, hlog2le, hdelta_ge100]
    have hdelta_eps : 3 * deltaL x ≤ 2 * epsStar * L x := by
      unfold deltaL epsStar
      nlinarith [hLpos]
    linarith
  have hS_eq : smaxBound (Bbox x p0) p0 = term1 + term2 := by
    rfl
  rw [hS_eq]
  have hlog_add := log_add_le_max hterm1_pos hterm2_pos
  have hmax_le : max (Real.log term1) (Real.log term2) ≤
      sExp (gammaOf x p0) * L x + deltaL x := by
    apply max_le
    · have h1 := hlog_term1
      have h2 : (3 * gammaOf x p0 - 4 + 4 * epsStar) ≤ sExp (gammaOf x p0) := by
        unfold sExp
        exact le_max_left _ _
      have hmul : (3 * gammaOf x p0 - 4 + 4 * epsStar) * L x ≤
          sExp (gammaOf x p0) * L x :=
        mul_le_mul_of_nonneg_right h2 (le_of_lt hLpos)
      linarith
    · have h1 := hlog_term2
      have h2 : (2 * gammaOf x p0 - 2 + 4 * epsStar) ≤ sExp (gammaOf x p0) := by
        unfold sExp
        exact le_max_right _ _
      have hmul : (2 * gammaOf x p0 - 2 + 4 * epsStar) * L x ≤
          sExp (gammaOf x p0) * L x :=
        mul_le_mul_of_nonneg_right h2 (le_of_lt hLpos)
      linarith
  have hlog2le : Real.log 2 ≤ deltaL x := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  linarith

end

end P312III
