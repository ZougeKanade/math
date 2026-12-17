import P312III.Defs
import P312III.Elementary
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false

@[expose] public section

namespace P312III

open Filter Finset

noncomputable section

lemma eventually_L_pos : ∀ᶠ x : ℝ in atTop, 0 < L x := by
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hx
  exact hx

lemma eventually_L_ge_one : ∀ᶠ x : ℝ in atTop, 1 ≤ L x := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx
  exact hx

lemma eventually_L_ge_two : ∀ᶠ x : ℝ in atTop, 2 ≤ L x := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2] with x hx
  exact hx

lemma eventually_one_le_x : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ x :=
  eventually_ge_atTop 1

lemma eventually_x_pos : ∀ᶠ x : ℝ in atTop, 0 < x :=
  eventually_gt_atTop 0

/-- Eventually `log x ≤ c x` for every fixed `c > 0`. -/
lemma eventually_log_le_mul {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, L x ≤ c * x := by
  have h := (isLittleO_log_rpow_atTop (r := 1) one_pos).def hc
  filter_upwards [h, eventually_x_pos] with x hx hxpos
  have hx' : |Real.log x| ≤ c * x := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hxpos.le, Real.rpow_one] using hx
  calc
    L x = Real.log x := rfl
    _ ≤ |Real.log x| := le_abs_self _
    _ ≤ c * x := hx'

/-- Eventually `log x ^ n ≤ c x^s` for every fixed real `s > 0`, `c > 0`. -/
lemma eventually_log_pow_le_mul_rpow (n : ℕ) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, (L x) ^ n ≤ c * x ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop (r := (n : ℝ)) hs).def hc
  filter_upwards [h, eventually_L_pos, eventually_one_le_x] with x hx hxpos hx1
  have hxpos' : 0 < x := by linarith
  have hx' : |Real.log x ^ (n : ℝ)| ≤ c * |x ^ s| := by
    simpa [Real.norm_eq_abs] using hx
  have hleft : |Real.log x ^ (n : ℝ)| = (L x) ^ n := by
    have hval : Real.log x = L x := rfl
    rw [hval, ← Real.rpow_natCast (L x) n]
    exact abs_of_nonneg (Real.rpow_nonneg hxpos.le _)
  have hright : |x ^ s| = x ^ s := abs_of_nonneg (Real.rpow_nonneg hxpos'.le s)
  rw [hleft, hright] at hx'
  exact hx'

/-- Eventually `log log x ≤ c log x` for fixed `c > 0`. -/
lemma eventually_log_L_le_mul {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.log (L x) ≤ c * L x := by
  have h := (Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).def hc
  filter_upwards [h, eventually_L_pos, eventually_L_ge_one] with x hx hxpos hL1
  have hx' : |Real.log (Real.log x)| ≤ c * |Real.log x| := by
    simpa [Real.norm_eq_abs, Function.comp_apply, id] using hx
  have h1 : |Real.log (Real.log x)| = Real.log (Real.log x) :=
    abs_of_nonneg (Real.log_nonneg hL1)
  have h2 : |Real.log x| = Real.log x := abs_of_pos hxpos
  rw [h1, h2] at hx'
  exact hx'

/-- `x^n ≤ exp(c x)` eventually for every natural `n` and fixed `c > 0`. -/
lemma eventually_pow_le_exp_mul (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, x ^ n ≤ Real.exp (c * x) := by
  have hc2 : 0 < c / 2 := by positivity
  have hlog : ∀ᶠ x : ℝ in atTop, (n : ℝ) * L x ≤ (c / 2) * x := by
    by_cases hn : n = 0
    · filter_upwards [eventually_x_pos] with x hx
      simp [hn]
      positivity
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hc' : 0 < (c / 2) / (n : ℝ) := div_pos hc2 hnpos
      filter_upwards [eventually_log_le_mul hc'] with x hx
      have h1 : (n : ℝ) * L x ≤ (n : ℝ) * (((c / 2) / (n : ℝ)) * x) :=
        mul_le_mul_of_nonneg_left hx hnpos.le
      have hnne : (n : ℝ) ≠ 0 := hnpos.ne'
      rwa [← mul_assoc, mul_div_cancel₀ _ hnne] at h1
  filter_upwards [hlog, eventually_x_pos, eventually_one_le_x] with x hx hxpos hx1
  calc
    x ^ n = x ^ (n : ℝ) := (Real.rpow_natCast x n).symm
    _ = Real.exp (L x * (n : ℝ)) := Real.rpow_def_of_pos hxpos _
    _ = Real.exp ((n : ℝ) * L x) := by ring_nf
    _ ≤ Real.exp ((c / 2) * x) := Real.exp_le_exp.mpr hx
    _ ≤ Real.exp (c * x) := Real.exp_le_exp.mpr (by nlinarith [hxpos])

/-- `K x^n ≤ exp(c x)` eventually for any fixed real `K` and `c > 0`. -/
lemma eventually_const_mul_pow_le_exp_mul (K : ℝ) (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, K * x ^ n ≤ Real.exp (c * x) := by
  by_cases hK : K ≤ 0
  · filter_upwards [eventually_x_pos] with x hx
    have hpow : 0 ≤ x ^ n := pow_nonneg hx.le n
    have h1 : K * x ^ n ≤ 0 := by nlinarith
    exact h1.trans (Real.exp_pos _).le
  · push Not at hK
    have hpow := eventually_pow_le_exp_mul (n := n) (c := c / 2) (by positivity)
    have hKexp : ∀ᶠ x : ℝ in atTop, K ≤ Real.exp ((c / 2) * x) := by
      by_cases hK1 : K ≤ 1
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        have hexp : 1 ≤ Real.exp ((c / 2) * x) := Real.one_le_exp (by positivity)
        exact hK1.trans hexp
      · push Not at hK1
        have hxlow : 2 * Real.log K / c ≤ max 1 (2 * Real.log K / c) := le_max_right _ _
        filter_upwards [eventually_ge_atTop (max 1 (2 * Real.log K / c))] with x hx
        have hxline : 2 * Real.log K / c ≤ x := hxlow.trans hx
        have hlin : Real.log K ≤ (c / 2) * x := by
          have := mul_le_mul_of_nonneg_left hxline hc.le
          field_simp at this
          linarith
        exact (Real.log_le_iff_le_exp hK).mp hlin
    filter_upwards [hpow, hKexp, eventually_one_le_x] with x h1 h2 hx1
    have hxpow : 0 ≤ x ^ n := pow_nonneg (by linarith) n
    calc
      K * x ^ n ≤ Real.exp ((c / 2) * x) * Real.exp ((c / 2) * x) := by
        exact mul_le_mul h2 h1 hxpow (Real.exp_pos _).le
      _ = Real.exp (c * x) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- `K * x^p ≤ exp(c x)` eventually for any fixed real `K`, `p` and `c > 0`. -/
lemma eventually_const_mul_rpow_le_exp_mul (K : ℝ) (p : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, K * x ^ p ≤ Real.exp (c * x) := by
  by_cases hK : K ≤ 0
  · filter_upwards [eventually_x_pos] with x hx
    have hpow : 0 ≤ x ^ p := Real.rpow_nonneg hx.le p
    have h1 : K * x ^ p ≤ 0 := by nlinarith
    exact h1.trans (Real.exp_pos _).le
  · push Not at hK
    have hpc : 0 < (c / 2) / (max p 1) := by
      apply div_pos (by positivity)
      exact lt_max_of_lt_right zero_lt_one
    have hlog := eventually_log_le_mul hpc
    have hKexp : ∀ᶠ x : ℝ in atTop, K ≤ Real.exp ((c / 2) * x) := by
      by_cases hK1 : K ≤ 1
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        have hexp : 1 ≤ Real.exp ((c / 2) * x) := Real.one_le_exp (by positivity)
        exact hK1.trans hexp
      · push Not at hK1
        have hxlow : 2 * Real.log K / c ≤ max 1 (2 * Real.log K / c) := le_max_right _ _
        filter_upwards [eventually_ge_atTop (max 1 (2 * Real.log K / c))] with x hx
        have hxline : 2 * Real.log K / c ≤ x := hxlow.trans hx
        have hlin : Real.log K ≤ (c / 2) * x := by
          have := mul_le_mul_of_nonneg_left hxline hc.le
          field_simp at this
          linarith
        exact (Real.log_le_iff_le_exp hK).mp hlin
    filter_upwards [hlog, hKexp, eventually_L_pos, eventually_one_le_x] with x hlogx hKx hxpos hx1
    have hxpos' : 0 < x := by linarith
    have hmax : p ≤ max p 1 := le_max_left _ _
    have hmaxpos : 0 < max p 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hmulineq : p * L x ≤ (max p 1) * L x :=
      mul_le_mul_of_nonneg_right hmax hxpos.le
    have hboundL : (max p 1) * L x ≤ (c / 2) * x := by
      have h2 := mul_le_mul_of_nonneg_left hlogx hmaxpos.le
      have h3 : (max p 1) * (((c / 2) / (max p 1)) * x) = (c / 2) * x := by
        field_simp [ne_of_gt hmaxpos]
      linarith
    have hxpow : x ^ p ≤ Real.exp ((c / 2) * x) := by
      calc
        x ^ p = Real.exp (L x * p) := Real.rpow_def_of_pos hxpos' _
        _ = Real.exp (p * L x) := by ring_nf
        _ ≤ Real.exp ((c / 2) * x) := Real.exp_le_exp.mpr (hmulineq.trans hboundL)
    have hxpow_nonneg : 0 ≤ x ^ p := Real.rpow_nonneg hxpos'.le p
    calc
      K * x ^ p ≤ Real.exp ((c / 2) * x) * Real.exp ((c / 2) * x) :=
        mul_le_mul hKx hxpow hxpow_nonneg (Real.exp_pos _).le
      _ = Real.exp (c * x) := by
        rw [← Real.exp_add]
        congr 1
        ring

end

end P312III
