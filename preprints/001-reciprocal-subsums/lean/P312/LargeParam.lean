module

public import P312.GroupDef
public import P312.FactorTail
import Mathlib.Tactic.Ring

/-! Uniform scalar inequalities on a large logarithmic row. -/

@[expose] public section
namespace P312.Composite

noncomputable def rho (x y : ℝ) := Real.sqrt (Real.log x / y)

structure LargeRow (x : ℝ) (i : ℕ) : Prop where
  hx : Real.exp 8 ≤ x
  large : 10^6 * Real.log x < Y i
  small : Y i ≤ x + Real.log 2

namespace LargeRow

variable {x : ℝ} {i : ℕ} (r : LargeRow x i)

include r

theorem x1 : 1 ≤ x := by linarith [r.hx, Real.add_one_le_exp 8]

theorem log8 : 8 ≤ Real.log x := by
  simpa using Real.log_le_log (Real.exp_pos 8) r.hx

theorem y1 : 1 ≤ Y i := by linarith [r.log8,r.large]

theorem bpos : 0 < beta x (Y i) := by
  have := r.x1
  have := r.y1
  unfold beta
  positivity

theorem lam_bounds : 7 ≤ lam x (Y i) ∧ lam x (Y i) ≤ 2*Real.log x := by
  have hx := r.x1
  have hx0 : 0 < x := by linarith
  have hy := r.y1
  have hy0 : 0 < Y i := by linarith
  have h2 : Y i ≤ 2*x := by
    linarith [r.small, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hb : Real.exp 7 ≤ beta x (Y i) := by
    rw [beta,le_div_iff₀ hy0,show (8 : ℝ) = 7+1 by norm_num,Real.exp_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos 7).le,
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp 1) (mul_pos (Real.exp_pos 7) hx0).le]
  constructor
  · simpa [lam] using Real.log_le_log (Real.exp_pos _) hb
  · rw [lam,beta,Real.log_div (by positivity) hy0.ne',
      Real.log_mul (Real.exp_pos _).ne' hx0.ne',Real.log_exp]
    linarith [r.log8,Real.log_nonneg hy]

theorem lpos : 0 < lam x (Y i) := by linarith [r.lam_bounds.1]

theorem cut12 : 12 ≤ cut x (Y i) := by
  have hl := r.lpos
  rw [cut,le_div_iff₀ (by positivity)]
  linarith [r.large,r.lam_bounds.2]

theorem rho_bounds : 1/(Y i) ≤ rho x (Y i) ∧ lam x (Y i)/(Y i) ≤ 2*rho x (Y i) := by
  have hy := r.y1
  have hy0 : 0 < Y i := by linarith
  have hl := r.log8
  have h : Real.log x / Y i ≤ 1 := (div_le_one hy0).mpr (by linarith [r.large])
  have h0 : 0 ≤ Real.log x / Y i := div_nonneg (by linarith) hy0.le
  have hs : Real.log x / Y i ≤ rho x (Y i) := by
    unfold rho
    nlinarith [Real.sq_sqrt h0,Real.sqrt_nonneg (Real.log x / Y i)]
  refine ⟨(div_le_div_of_nonneg_right (by linarith) hy0.le).trans hs,?_⟩
  linarith [div_le_div_of_nonneg_right r.lam_bounds.2 hy0.le,
    show 2*Real.log x / Y i = 2*(Real.log x / Y i) by ring]

theorem log_u {u : ℕ} (hu : beta x (Y i)/(lam x (Y i))^2 < u) :
    1 < u ∧ lam x (Y i)/10 ≤ Real.log u := by
  have hb := r.bpos
  have hl := r.lpos
  have hv := Real.log_le_log (by positivity) hu.le
  rw [Real.log_div hb.ne' (by positivity),Real.log_pow,← lam] at hv
  have ht := Real.log_le_sub_one_of_pos (show 0 < lam x (Y i)/4 by positivity)
  rw [Real.log_div hl.ne' (by norm_num)] at ht
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  push_cast at hv
  have h : lam x (Y i)/10 ≤ Real.log u := by linarith [r.lam_bounds.1]
  refine ⟨?_,h⟩
  exact_mod_cast (Real.log_pos_iff (Nat.cast_nonneg u)).mp (by linarith)

theorem needs_cover {u : ℕ} (hu : (u : ℝ)^2 < 2*((2^i : ℕ) : ℝ)) :
    ratio (2^i) u * x ≤ 1 := by
  have hx := r.x1
  have hx0 : 0 < x := by linarith
  have hp : 8*x^2 ≤ ((2^i : ℕ) : ℝ) := by
    have h : x^6 < 2*((2^i : ℕ) : ℝ) := by
      apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow,← Y]
      push_cast
      linarith [r.log8,r.large]
    have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ x by linarith [r.hx,Real.add_one_le_exp 8]) 4
    nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg x)]
  have hp0 : 0 < ((2^i : ℕ) : ℝ) := by positivity
  rw [ratio,div_mul_eq_mul_div,div_le_one hp0]
  nlinarith [mul_le_mul_of_nonneg_right hp hp0.le,mul_lt_mul_of_pos_right hu (sq_pos_of_pos hx0)]

/-- A cubic exponential bound suffices after summing over the row. -/
theorem few_sum (C : ℝ) (hC : 0 < C) :
    ((i:ℝ)+1) * (C * Real.sqrt x * Real.exp (-3*Y i/16)) ≤
      (2000*C/Real.log 2) * (x/Y i * rho x (Y i)) := by
  have hx := r.x1
  have hx0 : 0 < x := by linarith
  have hy := r.y1
  have hy0 : 0 < Y i := by linarith
  have h2 := log2pos
  have he : (Y i)^3 ≤ 2000*Real.exp (3*Y i/16) := by
    have h := Real.pow_div_factorial_le_exp (3*Y i/16) (by positivity) 3
    norm_num [Nat.factorial] at h
    linarith [Real.exp_pos (3*Y i/16)]
  have hs : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le,by nlinarith⟩
  have hi : (i:ℝ)+1 = Y i / Real.log 2 := by
    rw [Y_eq,mul_div_cancel_right₀ _ h2.ne']
  rw [hi,show -3*Y i/16 = -(3*Y i/16) by ring,Real.exp_neg]
  calc
    _ ≤ (Y i / Real.log 2) * (C*x*(Real.exp (3*Y i/16))⁻¹) := by gcongr
    _ ≤ (2000*C/Real.log 2) * (x/Y i * (1/Y i)) := by
      rw [mul_comm (3 : ℝ) (Y i)] at he
      field_simp
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left r.rho_bounds.1 (by positivity)) (by positivity)

end LargeRow
end P312.Composite
