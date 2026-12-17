module

public import P312II.RankBound
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Numerical side conditions for the rank bounds, separated from the counting argument. -/

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section

lemma log_three_le_two : Real.log 3 ≤ 2 := by
  have hpos : (0 : ℝ) < 3 := by norm_num
  have hle : (3 : ℝ) ≤ 2 ^ 2 := by norm_num
  have hl2 : Real.log 2 ≤ 7 / 10 := by
    have h := Real.log_two_lt_d9
    norm_num1 at h ⊢
    linarith [h]
  calc Real.log 3 ≤ Real.log (2 ^ 2 : ℝ) := Real.log_le_log hpos hle
    _ = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
    _ ≤ 2 := by nlinarith

/-- The centering inequality follows from a single exponential comparison. -/
lemma hcenter_of_exp_lt (T : TableData) {x y : ℝ} (hAdm : T.Admissible x y)
    (hx : 1 ≤ x) (d : ℕ)
    (hbig : Real.log 2 + 2 * L x + y / 2 + 4 * (d : ℝ) * L x < y) :
    ∀ p ∈ T.P, 2 * ((Hd T T.P d : ℝ) * (⌊Real.exp (y / 2)⌋₊ : ℝ) *
      Real.exp (4 * (d : ℝ) * L x)) < (p : ℝ) := by
  intro p hp
  have hd : (Hd T T.P d : ℝ) ≤ x ^ 2 := by
    calc (Hd T T.P d : ℝ) ≤ (T.P.card : ℝ) := by exact_mod_cast Hd_le_card T T.P d
      _ ≤ x ^ 2 := TableData.admissible_cardP hAdm
  have hfloor : (⌊Real.exp (y / 2)⌋₊ : ℝ) ≤ Real.exp (y / 2) :=
    Nat.floor_le (Real.exp_pos (y / 2)).le
  have hprod : 2 * ((Hd T T.P d : ℝ) * (⌊Real.exp (y / 2)⌋₊ : ℝ) *
      Real.exp (4 * (d : ℝ) * L x)) ≤
      2 * (x ^ 2 * Real.exp (y / 2) * Real.exp (4 * (d : ℝ) * L x)) := by
    gcongr
  have hexpression : 2 * (x ^ 2 * Real.exp (y / 2) * Real.exp (4 * (d : ℝ) * L x)) =
      Real.exp (Real.log 2 + 2 * L x + y / 2 + 4 * (d : ℝ) * L x) := by
    rw [x_sq_eq_exp_twoL hx]
    have htwo : Real.exp (Real.log 2) = (2 : ℝ) := Real.exp_log (by norm_num)
    calc 2 * (Real.exp (2 * L x) * Real.exp (y / 2) * Real.exp (4 * (d : ℝ) * L x))
        = Real.exp (Real.log 2) * Real.exp (2 * L x) * Real.exp (y / 2) *
            Real.exp (4 * (d : ℝ) * L x) := by rw [htwo]; ring
      _ = Real.exp (Real.log 2 + 2 * L x) * Real.exp (y / 2) *
            Real.exp (4 * (d : ℝ) * L x) := by rw [← Real.exp_add]
      _ = Real.exp (Real.log 2 + 2 * L x + y / 2) *
            Real.exp (4 * (d : ℝ) * L x) := by rw [← Real.exp_add]
      _ = Real.exp (Real.log 2 + 2 * L x + y / 2 + 4 * (d : ℝ) * L x) := by rw [← Real.exp_add]
  have hlt : 2 * (x ^ 2 * Real.exp (y / 2) * Real.exp (4 * (d : ℝ) * L x)) <
      (p : ℝ) := by
    rw [hexpression]
    exact lt_of_lt_of_le (Real.exp_lt_exp.mpr hbig) (TableData.admissible_col hAdm hp)
  exact lt_of_le_of_lt hprod hlt

/-- Elementary logarithmic form of the row-counting condition. -/
lemma log_floor_exp_multiple_le {A : ℝ} (hA : 1 ≤ A) :
    Real.log (((⌊A⌋₊ : ℕ) : ℝ) + 1) ≤ Real.log 2 + Real.log A := by
  have hApos : 0 < A := by linarith
  have hle : ((⌊A⌋₊ : ℕ) : ℝ) + 1 ≤ 2 * A := by
    have h := Nat.floor_le hApos.le
    linarith
  have hpos : 0 < ((⌊A⌋₊ : ℕ) : ℝ) + 1 := by positivity
  calc Real.log (((⌊A⌋₊ : ℕ) : ℝ) + 1) ≤ Real.log (2 * A) := Real.log_le_log hpos hle
    _ = Real.log 2 + Real.log A := Real.log_mul (by norm_num) hApos.ne'

lemma hcount_of_bounds {x d : ℝ} (hx : 1 ≤ x) (hd : 1 ≤ d) :
    Real.log (((⌊Real.exp (5 * d * x)⌋₊ : ℕ) : ℝ) + 1) ≤ 6 * d * x := by
  have hA : 1 ≤ Real.exp (5 * d * x) := by
    apply Real.one_le_exp
    nlinarith
  have h := log_floor_exp_multiple_le hA
  have hl2 : Real.log 2 ≤ 7 / 10 := by
    have hh := Real.log_two_lt_d9
    norm_num1 at hh ⊢
    linarith [hh]
  rw [Real.log_exp] at h
  nlinarith

lemma hlogV_of_bounds {x y : ℝ} (d : ℕ) (hx : 1 ≤ x)
    (hnum : 2 + y / 2 + 4 * (d : ℝ) * L x + 2 * L x ≤ (3 / 5 : ℝ) * y) :
    Real.log (2 * (⌊Real.exp (y / 2 + 4 * (d : ℝ) * L x + 2 * L x)⌋₊ : ℝ) + 1) ≤
      (3 / 5 : ℝ) * y := by
  let A := Real.exp (y / 2 + 4 * (d : ℝ) * L x + 2 * L x)
  have hA : 1 ≤ A := by
    apply Real.one_le_exp
    have hL : 0 ≤ L x := by rw [L]; exact Real.log_nonneg hx
    nlinarith [hnum, hL]
  have hApos : 0 < A := Real.exp_pos _
  have hle : 2 * (⌊A⌋₊ : ℝ) + 1 ≤ 3 * A := by
    have h := Nat.floor_le hApos.le
    linarith
  have hpos : 0 < 2 * (⌊A⌋₊ : ℝ) + 1 := by positivity
  calc Real.log (2 * (⌊A⌋₊ : ℝ) + 1) ≤ Real.log (3 * A) := Real.log_le_log hpos hle
    _ = Real.log 3 + (y / 2 + 4 * (d : ℝ) * L x + 2 * L x) := by
      rw [Real.log_mul (by norm_num) hApos.ne', Real.log_exp]
    _ ≤ 2 + (y / 2 + 4 * (d : ℝ) * L x + 2 * L x) := by linarith [log_three_le_two]
    _ ≤ (3 / 5 : ℝ) * y := by linarith

lemma Hd_le_twelve_dg_of (T : TableData) {x y : ℝ} (hAdm : T.Admissible x y)
    (hx : 1 ≤ x) (hy : 0 < y) (d : ℕ) (hd : 1 ≤ d)
    (hexp : 2 * L x + y / 2 + 4 * x * (d : ℝ) ≤ 5 * (d : ℝ) * x)
    (hbig : Real.log 2 + 2 * L x + y / 2 + 4 * (d : ℝ) * L x < y) :
    (Hd T T.P d : ℝ) ≤ 12 * (d : ℝ) * (x / y) := by
  apply Hd_le_twelve_dg T hAdm hx hy d hd hexp
  · exact hcenter_of_exp_lt T hAdm hx d hbig
  · have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact hcount_of_bounds hxR hdR

lemma Hd_restrict_gt_half_of (T : TableData) {x y : ℝ} (hAdm : T.Admissible x y)
    (hx : 1 ≤ x) (hy : 0 < y) (d : ℕ) (hd : 1 ≤ d)
    {I : Finset ℕ} (hI : I ⊆ T.P)
    (hIcard : 7 * (d : ℝ) * (x / y) ≤ (I.card : ℝ))
    (hexp : 2 * L x + y / 2 + 4 * x * (d : ℝ) ≤ 5 * (d : ℝ) * x)
    (hbig : Real.log 2 + 2 * L x + y / 2 + 4 * (d : ℝ) * L x < y)
    (hVnum : 2 + y / 2 + 4 * (d : ℝ) * L x + 2 * L x ≤ (3 / 5 : ℝ) * y) :
    (Hd T T.P d : ℝ) < 2 * (Hd T I d : ℝ) := by
  apply Hd_restrict_gt_half T hAdm hx hy d hd hI hIcard hexp
  · exact hcenter_of_exp_lt T hAdm hx d hbig
  · exact hlogV_of_bounds d hx hVnum

end
end P312II
