module

public import P312.DivisorDef

@[expose] public section

namespace P312

variable {D x Y β L s h a b : ℝ} {P u : ℕ} {F : Finset ℕ}

/-- The two ranges can use the same weight B⁻¹ with B = 10⁵ β. -/
structure DivisorParams (x Y β L s : ℝ) (u : ℕ) : Prop where
  one : 1 < u
  beta : 1 ≤ 10^5 * β
  cutoff : 3*x ≤ (⌊s/3⌋₊ : ℝ) * (10^5 * β) * Real.log u
  smaller : (⌊s/3⌋₊ : ℝ) ≤ s
  few : s * (Real.log (10^5 * β) + 1) ≤ Y/16
  many : Real.exp (Real.log (10^5 * β) + 1) ≤ 10^6 * β

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have ha := Real.add_one_le_exp (-(1/2))
  rw [Real.exp_neg, ← one_div] at ha
  have hb := (le_div_iff₀ (Real.exp_pos _)).mp ha
  rw [show (1 : ℝ) = 1/2+1/2 by norm_num, Real.exp_add]
  nlinarith [Real.exp_pos (1/2)]

theorem divisor_params (g : DivisorGroup D x P u Y β L s h a b F) (hx : Real.exp 8 ≤ x) :
    DivisorParams x Y β L s u := by
  have hx0 := (Real.exp_pos _).trans_le hx
  have hlx : 8 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos _) hx
  have hy := g.large
  have hy1 : 1 ≤ Y := by linarith
  have hy0 : 0 < Y := by linarith
  have hex := Real.add_one_le_exp 8
  have hb : 0 < β := g.beta_eq.symm ▸ div_pos (mul_pos (Real.exp_pos _) hx0) hy0
  have hb1 : Real.exp 7 ≤ β := by
    rw [g.beta_eq, le_div_iff₀ hy0, show (8 : ℝ) = 7+1 by norm_num, Real.exp_add]
    have h2 : Y ≤ 2*x := by
      linarith [g.small, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos 7).le,
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp 1) (mul_pos (Real.exp_pos 7) hx0).le]
  have hL : 7 ≤ L := by
    rw [g.log_eq]
    simpa using Real.log_le_log (Real.exp_pos _) hb1
  have hL' : L ≤ 8 + Real.log x := by
    rw [g.log_eq, g.beta_eq, Real.log_div (by positivity) hy0.ne',
      Real.log_mul (Real.exp_pos _).ne' hx0.ne', Real.log_exp]
    linarith [Real.log_nonneg hy1]
  have hL0 : 0 < L := by linarith
  have hs : 12 ≤ s := by
    rw [g.s_eq, le_div_iff₀ (by positivity)]
    linarith
  have hs' : s * (1000 * L) = Y := by
    rw [g.s_eq, div_mul_cancel₀ _ (by positivity)]
  have hu0 : 0 < (u : ℝ) := by exact_mod_cast g.upos
  have hv : L / 10 ≤ Real.log u := by
    have hv := Real.log_le_log (by positivity) g.threshold.le
    rw [Real.log_div hb.ne' (by positivity), Real.log_pow, ← g.log_eq] at hv
    have ht := Real.log_le_sub_one_of_pos (show 0 < L/4 by positivity)
    rw [Real.log_div hL0.ne' (by norm_num)] at ht
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    norm_num at hv
    linarith
  have hk : s/4 ≤ (⌊s/3⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (s/3)]
  have hB : 1 ≤ 10^5 * β := by linarith [Real.add_one_le_exp 7]
  refine ⟨?_, hB, ?_, ?_, ?_, ?_⟩
  · have h : (1:ℝ) < u := (Real.log_pos_iff hu0.le).mp (by linarith)
    exact_mod_cast h
  · have hβ : Y * β = Real.exp 8 * x := by
      rw [g.beta_eq, mul_div_cancel₀ _ hy0.ne']
    calc
      _ ≤ s/4 * (10^5 * β) * (L/10) := by
        have he := congrArg (fun v : ℝ => v * β) hs'
        nlinarith [mul_le_mul_of_nonneg_right hex hx0.le]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hk (by positivity)) hv
        (by positivity) (by positivity)
  · exact (Nat.floor_le (by linarith : 0 ≤ s/3)).trans (by linarith)
  · rw [Real.log_mul (by norm_num) hb.ne', Real.log_pow, ← g.log_eq]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (by norm_num : (0:ℝ)<10)) (show 0 ≤ s by linarith)]
  · rw [Real.exp_add, Real.exp_log (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left exp_one_le_four hb.le]

end P312
