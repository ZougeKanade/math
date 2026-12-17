module

public import P312II.Defs
public import Mathlib.Analysis.Asymptotics.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

open scoped BigOperators
open Filter

@[expose] public section

namespace P312II

noncomputable section

lemma eventually_ell_add_twenty_le :
    ∀ᶠ x : ℝ in atTop, ell x + 20 ≤ L x / 8 := by
  have hll : (fun x : ℝ => Real.log (Real.log x)) =o[atTop] (fun x : ℝ => Real.log x) :=
    Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop
  have h16 := (Asymptotics.isLittleO_iff_nat_mul_le.mp hll) 16
  have hL320 : ∀ᶠ x : ℝ in atTop, (320 : ℝ) ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (320 : ℝ))
  filter_upwards [h16, hL320, eventually_gt_atTop (0 : ℝ)] with x h16 hL hx
  have hLpos : 0 < L x := by linarith
  have h16a := h16
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h16a
  have h16' : 16 * |ell x| ≤ L x := by
    calc
      16 * |ell x| = 16 * |Real.log (Real.log x)| := rfl
      _ ≤ |Real.log x| := h16a
      _ = L x := abs_of_pos hLpos
  have hle : ell x ≤ |ell x| := le_abs_self _
  have hell : ell x ≤ L x / 16 := by nlinarith
  have h20 : (20 : ℝ) ≤ L x / 16 := by linarith
  linarith

lemma eventually_B_le_half :
    ∀ᶠ x : ℝ in atTop, B x ≤ L x / 2 := by
  have hL320 : ∀ᶠ x : ℝ in atTop, (320 : ℝ) ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (320 : ℝ))
  filter_upwards [eventually_ell_add_twenty_le, hL320, eventually_gt_atTop (0 : ℝ)]
    with x hx hL hxpos
  have hLpos : 0 < L x := by linarith
  have hellpos : 0 < ell x := by
    rw [ell]
    exact Real.log_pos (by linarith)
  have hrad : 0 ≤ 2 * L x * (ell x + 20) := by nlinarith
  have hB2 : (B x) ^ 2 = 2 * L x * (ell x + 20) := Real.sq_sqrt hrad
  have hgoal2 : 2 * L x * (ell x + 20) ≤ (L x / 2) ^ 2 := by
    have hle : 2 * L x * (ell x + 20) ≤ 2 * L x * (L x / 8) := by
      exact mul_le_mul_of_nonneg_left hx (by linarith [hLpos])
    have heq : 2 * L x * (L x / 8) = (L x / 2) ^ 2 := by ring
    linarith
  have hBnonneg : 0 ≤ B x := Real.sqrt_nonneg _
  have hhalf : 0 ≤ L x / 2 := by linarith
  nlinarith [hB2, hgoal2, sq_nonneg (B x - L x / 2), hBnonneg, hhalf]

lemma eventually_Y_le_sqrt :
    ∀ᶠ x : ℝ in atTop, Y x ≤ Real.sqrt x := by
  filter_upwards [eventually_B_le_half, eventually_gt_atTop (0 : ℝ)] with x hB hx
  unfold Y
  have hsxpos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hsqrt : Real.sqrt x = Real.exp (L x / 2) := by
    calc
      Real.sqrt x = Real.exp (Real.log (Real.sqrt x)) := (Real.exp_log hsxpos).symm
      _ = Real.exp (L x / 2) := by rw [Real.log_sqrt hx.le]; rfl
  rw [hsqrt]
  exact Real.exp_le_exp.mpr hB

end

end P312II