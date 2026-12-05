module

public import P312.DivisorDef

@[expose] public section

namespace P312

variable {D x Y β L s h a b : ℝ} {P u : ℕ} {F : Finset ℕ}

theorem DivisorGroup.hpos (g : DivisorGroup D x P u Y β L s h a b F) : 0 < h := by
  have := g.ppos
  have := g.upos
  rw [g.h_eq]
  positivity

theorem DivisorGroup.short (g : DivisorGroup D x P u Y β L s h a b F)
    (hD : 0 < D) (hx : Real.exp 8 ≤ x) (hDx : D ≤ x)
    {d : ℕ} (hd : P^2 ≤ d^3) : b-a < d := by
  have hx1 : 2 ≤ x := by linarith [Real.add_one_le_exp 8]
  have hx0 : 0 < x := by linarith
  have hp : 0 < (P : ℝ) := by exact_mod_cast g.ppos
  have hu : (1 : ℝ) ≤ u := by exact_mod_cast g.upos
  have hp9 : x^9 < (P : ℝ) := by
    have h : x^10 < 2 * (P : ℝ) := by
      apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow, ← g.y_eq]
      norm_num
      linarith [g.large, Real.log_pos (show 1 < x by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hx1 (pow_nonneg hx0.le 9)]
  have hh := g.hpos
  have hs : x/h ≤ x*P := by
    apply (div_le_iff₀ hh).mpr
    rw [g.h_eq, mul_assoc, mul_div_cancel₀ _ hp.ne']
    nlinarith
  let W := D * Real.sqrt (x/h)
  have hw : W^2 ≤ x^3 * P := by
    unfold W
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    apply (mul_le_mul (pow_le_pow_left₀ hD.le hDx 2) hs (by positivity) (by positivity)).trans_eq
    ring
  have hd' : (P : ℝ)^2 ≤ (d : ℝ)^3 := by exact_mod_cast hd
  apply lt_of_le_of_lt g.width
  change W < (d : ℝ)
  by_contra! h
  have hl := pow_le_pow_left₀ (Nat.cast_nonneg d) h 6
  have hq := pow_le_pow_left₀ (sq_nonneg W) hw 3
  have hq' := mul_lt_mul_of_pos_right hp9 (pow_pos hp 3)
  nlinarith [pow_le_pow_left₀ (sq_nonneg (P : ℝ)) hd' 2]

theorem DivisorGroup.few_cost (g : DivisorGroup D x P u Y β L s h a b F)
    (hD : 0 < D) (hx : Real.exp 8 ≤ x) :
    h * ((D * Real.sqrt (x/h) + 1) * Real.exp (Y/16)) ≤
      (2*D+4) * Real.sqrt x * Real.exp (-3*Y/16) := by
  have hx1 : 1 ≤ x := by linarith [Real.add_one_le_exp 8]
  have hx0 := zero_lt_one.trans_le hx1
  have hp : 0 < (P : ℝ) := by exact_mod_cast g.ppos
  have hh := g.hpos
  have he : Real.exp Y = 2 * (P : ℝ) := by rw [g.y_eq, Real.exp_log (by positivity)]
  have hy := Real.log_nonneg (show 1 ≤ (2:ℝ)*P by
    have : (1:ℝ) ≤ P := by exact_mod_cast g.ppos
    linarith)
  rw [← g.y_eq] at hy
  have hu : (u : ℝ) ≤ Real.exp (Y/2) := by
    have hm : Real.exp (Y/2) * Real.exp (Y/2) = 2*(P : ℝ) := by
      rw [← Real.exp_add, add_halves, he]
    nlinarith [g.square, Real.exp_pos (Y/2)]
  have hq : h ≤ 4 * Real.exp (-Y/2) := by
    rw [neg_div, Real.exp_neg, g.h_eq, ← div_eq_mul_inv, div_le_div_iff₀ hp (Real.exp_pos _)]
    have hm := mul_le_mul_of_nonneg_right hu (Real.exp_pos (Y/2)).le
    rw [← Real.exp_add, add_halves, he] at hm
    linarith
  have hr : Real.sqrt h ≤ 2 * Real.exp (-Y/4) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, show -Y/4 + -Y/4 = -Y/2 by ring]
    norm_num
    exact hq
  have hx' : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx1
  have hq' : h ≤ 4 * (Real.sqrt x * Real.exp (-Y/4)) := by
    exact hq.trans (mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr (by linarith : -Y/2 ≤ -Y/4)).trans
        (le_mul_of_one_le_left (Real.exp_pos _).le hx')) (by norm_num))
  have hs : h * Real.sqrt (x/h) = Real.sqrt x * Real.sqrt h := by
    rw [Real.sqrt_div hx0.le]
    field_simp
    nlinarith [Real.sq_sqrt hh.le]
  have hm := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ D * Real.sqrt x)
  calc
    _ = (D * (Real.sqrt x * Real.sqrt h) + h) * Real.exp (Y/16) := by rw [← hs]; ring
    _ ≤ ((2*D+4) * Real.sqrt x * Real.exp (-Y/4)) * Real.exp (Y/16) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc _ (Real.exp _) _, ← Real.exp_add]; congr 2; ring

end P312
