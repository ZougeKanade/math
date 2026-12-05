module

public import P312.Block
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace P312

noncomputable def wave (a : ℝ) := Complex.exp ((a : ℂ) * Complex.I)

@[simp] lemma wave_norm (a : ℝ) : ‖wave a‖ = 1 := Complex.norm_exp_ofReal_mul_I a
@[simp] lemma wave_re (a : ℝ) : (wave a).re = Real.cos a := Complex.exp_ofReal_mul_I_re a
@[simp] lemma wave_im (a : ℝ) : (wave a).im = Real.sin a := Complex.exp_ofReal_mul_I_im a
@[simp] lemma wave_zero : wave 0 = 1 := by simp [wave]

lemma wave_add (a b : ℝ) : wave (a + b) = wave a * wave b := by
  simp [wave, add_mul, Complex.exp_add]

lemma wave_nat (j : ℕ) (b : ℝ) : wave (j * b) = wave b ^ j := by
  simp [wave, ← Complex.exp_nat_mul, mul_assoc]

@[fun_prop] lemma wave_cont : Continuous wave := by unfold wave; fun_prop

@[fun_prop] lemma block_cont (θ : ℝ) (r : ℕ) : Continuous (blockChar θ r) := by
  unfold blockChar
  fun_prop

/-- Expectation over the number of copies selected in one block. -/
noncomputable def bm (θ : ℝ) (r : ℕ) (f : ℕ → ℝ) :=
  (1 - θ) * f 0 + (θ / ((r : ℝ) + 1)) * ∑ j ∈ range (r+1), f j

lemma bm_mono {θ : ℝ} {r : ℕ} (hp : 0 ≤ θ ∧ θ ≤ 1) {f g : ℕ → ℝ}
    (h : ∀ j, j ≤ r → f j ≤ g j) : bm θ r f ≤ bm θ r g := by
  exact add_le_add (mul_le_mul_of_nonneg_left (h 0 (Nat.zero_le _)) (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left (sum_le_sum (fun j hj => h j (Nat.le_of_lt_succ (mem_range.mp hj))))
      (div_nonneg hp.1 (by positivity)))

@[simp] lemma bm_const (θ : ℝ) (r : ℕ) (c : ℝ) : bm θ r (fun _ => c) = c := by
  simp only [bm, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

lemma bm_sub (θ : ℝ) (r : ℕ) (f g : ℕ → ℝ) :
    bm θ r (fun j => f j - g j) = bm θ r f - bm θ r g := by
  simp only [bm, sum_sub_distrib]
  ring

lemma bm_mul (θ : ℝ) (r : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    bm θ r (fun j => c * f j) = c * bm θ r f := by
  simp only [bm, ← mul_sum]
  ring

lemma bm_id (θ : ℝ) (r : ℕ) : bm θ r (fun j => (j : ℝ)) = θ * r / 2 := by
  have h : (∑ j ∈ range (r+1), (j : ℝ)) * 2 = ((r : ℝ)+1) * r := by
    rw [← Nat.cast_sum]
    exact_mod_cast (show (∑ j ∈ range (r+1), j) * 2 = (r+1)*r by
      simpa using sum_range_id_mul_two (r+1))
  unfold bm
  push_cast
  field_simp
  nlinarith [congrArg (fun v : ℝ => θ * v) h]

lemma bm_complex (a b θ : ℝ) (r : ℕ) (z : ℂ) :
    wave a * blockChar θ r b * z =
      ((1 - θ : ℝ) : ℂ) * (wave (a + (0 : ℕ) * b) * z) +
      ((θ / ((r : ℝ)+1) : ℝ) : ℂ) * ∑ j ∈ range (r+1), wave (a + j*b) * z := by
  simp only [wave_add, wave_nat, pow_zero, mul_one, ← mul_sum, ← sum_mul, blockChar]
  unfold wave
  push_cast
  ring

lemma bm_re (a b θ : ℝ) (r : ℕ) (z : ℂ) :
    (wave a * blockChar θ r b * z).re =
      bm θ r (fun j => (wave (a + j*b) * z).re) := by
  rw [bm_complex]
  simp only [bm, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum]

lemma bm_im (a b θ : ℝ) (r : ℕ) :
    (wave a * blockChar θ r b).im = bm θ r (fun j => Real.sin (a + j*b)) := by
  have h := congrArg Complex.im (bm_complex a b θ r 1)
  have hi (c : ℝ) (z : ℂ) : ((c : ℂ) * z).im = c * z.im := by simp
  simpa only [mul_one, Complex.add_im, hi, Complex.im_sum, wave_im, bm] using h

lemma block_norm_le_one {θ : ℝ} (hp : 0 ≤ θ ∧ θ ≤ 1) (r : ℕ) (b : ℝ) :
    ‖blockChar θ r b‖ ≤ 1 := by
  have he := bm_complex 0 b θ r 1
  simp only [wave_zero, one_mul, mul_one] at he
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp.2),
    abs_of_nonneg (div_nonneg hp.1 (by positivity)), wave_norm]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
    (div_nonneg hp.1 (by positivity)))).trans
  simpa only [wave_norm, bm] using (bm_const θ r 1).le

end P312
