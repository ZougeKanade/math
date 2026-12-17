import P312III.Lemma23
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false

@[expose] public section

namespace P312III

open Finset

noncomputable section

/-- The additive character `y ↦ exp(2π i y)` on the real line. -/
def cphase (y : ℝ) : ℂ := Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I)

lemma cphase_norm (y : ℝ) : ‖cphase y‖ = 1 := by
  unfold cphase
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * y)

lemma cphase_add (a b : ℝ) : cphase (a + b) = cphase a * cphase b := by
  unfold cphase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma cphase_zero : cphase 0 = 1 := by
  unfold cphase
  simp

lemma cphase_neg (y : ℝ) : cphase (-y) = (cphase y)⁻¹ := by
  unfold cphase
  rw [show (((2 * Real.pi * (-y) : ℝ) : ℂ) * Complex.I) =
      -(((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.exp_neg _

lemma cphase_int (k : ℤ) : cphase (k : ℝ) = 1 := by
  unfold cphase
  have harg : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma cphase_nat_mul (y : ℝ) (m : ℕ) : cphase ((m : ℝ) * y) = cphase y ^ m := by
  unfold cphase
  have harg : (((2 * Real.pi * ((m : ℝ) * y) : ℝ) : ℂ) * Complex.I) =
      (m : ℂ) * (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg]
  exact Complex.exp_nat_mul _ m

/-- Finite geometric sum `∑_{u<M} z^u`. -/
def geomSum (z : ℂ) (M : ℕ) : ℂ := ∑ u ∈ Finset.range M, z ^ u

lemma geomSum_mul_sub_one (z : ℂ) (M : ℕ) :
    (z - 1) * geomSum z M = z ^ M - 1 := by
  induction M with
  | zero => simp [geomSum]
  | succ M ih =>
      rw [geomSum, Finset.sum_range_succ, pow_succ]
      have h : (z - 1) * (∑ u ∈ Finset.range M, z ^ u) = z ^ M - 1 := by
        simpa [geomSum] using ih
      calc
        (z - 1) * (∑ u ∈ Finset.range M, z ^ u + z ^ M)
            = (z - 1) * (∑ u ∈ Finset.range M, z ^ u) + (z - 1) * z ^ M := by ring
        _ = (z ^ M - 1) + (z - 1) * z ^ M := by rw [h]
        _ = z ^ M * z - 1 := by ring

lemma geom_avg_norm_le_one (z : ℂ) (hz : ‖z‖ = 1) (M : ℕ) :
    ‖geomSum z M‖ / (M : ℝ) ≤ 1 := by
  by_cases hM : M = 0
  · simp [hM]
  · have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    have hsum : ‖geomSum z M‖ ≤ (M : ℝ) := by
      calc
        ‖geomSum z M‖ ≤ ∑ u ∈ Finset.range M, ‖z ^ u‖ := norm_sum_le _ _
        _ = ∑ _u ∈ Finset.range M, (1 : ℝ) := by
              apply sum_congr rfl
              intro u hu
              rw [norm_pow, hz, one_pow]
        _ = (M : ℝ) := by simp
    rw [div_le_iff₀ hMpos]
    simpa using hsum

lemma geom_avg_norm_le_of_ne (z : ℂ) (hz : ‖z‖ = 1) (hM : 0 < M)
    (hne : z ≠ 1) :
    ‖geomSum z M‖ / (M : ℝ) ≤ 2 / ((M : ℝ) * ‖z - 1‖) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hz1pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  have hmul := congrArg norm (geomSum_mul_sub_one z M)
  rw [norm_mul] at hmul
  have hpow : ‖z ^ M‖ = 1 := by rw [norm_pow, hz, one_pow]
  have hup : ‖z ^ M - 1‖ ≤ 2 := by
    calc
      ‖z ^ M - 1‖ ≤ ‖z ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hpow, norm_one]; norm_num
  have hnum : ‖geomSum z M‖ * ‖z - 1‖ ≤ 2 := by
    rw [mul_comm]
    linarith [hmul, hup]
  have hgeom : ‖geomSum z M‖ ≤ 2 / ‖z - 1‖ := by
    rw [le_div_iff₀ hz1pos]
    simpa [mul_comm] using hnum
  calc
    ‖geomSum z M‖ / (M : ℝ) ≤ (2 / ‖z - 1‖) / (M : ℝ) :=
      div_le_div_of_nonneg_right hgeom hMpos.le
    _ = 2 / ((M : ℝ) * ‖z - 1‖) := by
      field_simp [hz1pos.ne', hMne]

/-- `|e^{2πiy}-1| = 2 |sin(π y)|`. -/
lemma norm_cphase_sub_one (y : ℝ) : ‖cphase y - 1‖ = 2 * |Real.sin (Real.pi * y)| := by
  have h := Complex.exp_mul_I ((2 * Real.pi * y : ℝ) : ℂ)
  rw [← Complex.ofReal_cos (2 * Real.pi * y), ← Complex.ofReal_sin (2 * Real.pi * y)] at h
  have hphase : cphase y = Complex.ofReal (Real.cos (2 * Real.pi * y)) +
      Complex.ofReal (Real.sin (2 * Real.pi * y)) * Complex.I := by
    unfold cphase
    simpa [mul_comm] using h
  have hre : (cphase y - 1).re = Real.cos (2 * Real.pi * y) - 1 := by
    rw [hphase]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
    ring
  have him : (cphase y - 1).im = Real.sin (2 * Real.pi * y) := by
    rw [hphase]
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.one_im]
    ring
  have hsq : ‖cphase y - 1‖ ^ 2 = 4 * Real.sin (Real.pi * y) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hsin2 : Real.sin (2 * Real.pi * y) =
        2 * Real.sin (Real.pi * y) * Real.cos (Real.pi * y) := by
      rw [show 2 * Real.pi * y = 2 * (Real.pi * y) by ring, Real.sin_two_mul]
    have hcos2 : Real.cos (2 * Real.pi * y) =
        1 - 2 * Real.sin (Real.pi * y) ^ 2 := by
      have h := Real.cos_two_mul (Real.pi * y)
      rw [show 2 * Real.pi * y = 2 * (Real.pi * y) by ring, h]
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * y)]
    rw [hcos2, hsin2]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * y)]
  have hsqrt := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hrhs : Real.sqrt (4 * Real.sin (Real.pi * y) ^ 2) =
      2 * |Real.sin (Real.pi * y)| := by
    have hsquare : 4 * Real.sin (Real.pi * y) ^ 2 =
        (2 * |Real.sin (Real.pi * y)|) ^ 2 := by
      rw [mul_pow, sq_abs]
      norm_num
    rw [hsquare, Real.sqrt_sq (by positivity)]
  exact hsqrt.trans hrhs

lemma sin_pi_mul_ge {p : ℕ} (hp : 0 < p) {r : ℤ} (hr : 2 * |r| ≤ (p : ℤ)) :
    2 * (|(r : ℝ)| / (p : ℝ)) ≤
      |Real.sin (Real.pi * ((r : ℝ) / (p : ℝ)))| := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have h_abs_le : |(r : ℝ)| / (p : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hpR]
    have hrR : 2 * |(r : ℝ)| ≤ (p : ℝ) := by
      have hcast : ((2 * |r| : ℤ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hr
      simpa [Int.cast_abs] using hcast
    linarith
  let u : ℝ := |(r : ℝ)| / (p : ℝ)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu_half : u ≤ 1 / 2 := h_abs_le
  have hx0 : 0 ≤ Real.pi * u := by positivity
  have hx1 : Real.pi * u ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hmul := Real.mul_le_sin hx0 hx1
  have hleft : 2 / Real.pi * (Real.pi * u) = 2 * u := by
    field_simp [Real.pi_pos.ne']
  rw [hleft] at hmul
  have harg_abs : |Real.pi * ((r : ℝ) / (p : ℝ))| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have hdiv : |(r : ℝ) / (p : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hpR]
      nlinarith [h_abs_le, hpR]
    nlinarith [Real.pi_pos]
  have hsin_abs : |Real.sin (Real.pi * ((r : ℝ) / (p : ℝ)))| =
      Real.sin |Real.pi * ((r : ℝ) / (p : ℝ))| :=
    Real.abs_sin_eq_sin_abs_of_abs_le_pi harg_abs
  have harg_eq : |Real.pi * ((r : ℝ) / (p : ℝ))| = Real.pi * u := by
    rw [abs_mul, abs_of_pos Real.pi_pos, abs_div, abs_of_pos hpR]
  rw [hsin_abs, harg_eq]
  exact hmul

lemma phase_diff_ge_int {p : ℕ} (hp : 0 < p) (r : ℤ) (hr : 2 * |r| ≤ (p : ℤ)) :
    4 * |(r : ℝ)| / (p : ℝ) ≤ ‖cphase ((r : ℝ) / (p : ℝ)) - 1‖ := by
  rw [norm_cphase_sub_one]
  have h1 := sin_pi_mul_ge hp hr
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have h := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
  have hleft : 4 * |(r : ℝ)| / (p : ℝ) = 2 * (2 * (|(r : ℝ)| / (p : ℝ))) := by ring
  rw [hleft]
  exact h

/-- The normalized complex sum attached to one prime factor. -/
def factorSum (p M : ℕ) (n : ℤ) : ℂ :=
  (((1 : ℝ) / (M : ℝ) : ℝ) : ℂ) * ∑ u ∈ Finset.range M,
    cphase (((n : ℝ) * (u : ℝ)) / (p : ℝ))

lemma factorSum_eq_geom (p M : ℕ) (n : ℤ) (hp : 0 < p) :
    factorSum p M n =
      (((1 : ℝ) / (M : ℝ) : ℝ) : ℂ) *
        geomSum (cphase ((n : ℝ) / (p : ℝ))) M := by
  unfold factorSum geomSum
  congr 1
  apply sum_congr rfl
  intro u hu
  have harg : ((n : ℝ) * (u : ℝ)) / (p : ℝ) = (u : ℝ) * ((n : ℝ) / (p : ℝ)) := by ring
  rw [harg, cphase_nat_mul]

lemma norm_one_div_nat_complex (M : ℕ) :
    ‖(((1 : ℝ) / (M : ℝ) : ℝ) : ℂ)‖ = 1 / (M : ℝ) := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  positivity

lemma factorSum_norm_le_one (p M : ℕ) (n : ℤ) (hp : 0 < p) :
    ‖factorSum p M n‖ ≤ 1 := by
  by_cases hM : M = 0
  · simp [factorSum, hM]
  · have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    rw [factorSum_eq_geom p M n hp, norm_mul, norm_one_div_nat_complex]
    have hgeom := geom_avg_norm_le_one (cphase ((n : ℝ) / (p : ℝ))) (cphase_norm _) M
    calc
      (1 / (M : ℝ)) * ‖geomSum (cphase ((n : ℝ) / (p : ℝ))) M‖
          = ‖geomSum (cphase ((n : ℝ) / (p : ℝ))) M‖ / (M : ℝ) := by ring
      _ ≤ 1 := hgeom

lemma factorSum_norm_le_inv (p M : ℕ) (n : ℤ) (hp : 0 < p) (hM : 0 < M)
    (hne : cres p n ≠ 0) :
    ‖factorSum p M n‖ ≤
      (p : ℝ) / (2 * (M : ℝ) * |((cres p n : ℤ) : ℝ)|) := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  let r : ℤ := cres p n
  have hr_ne : r ≠ 0 := hne
  have hcrange : -((p : ℤ)) < 2 * r ∧ 2 * r ≤ (p : ℤ) := by
    simpa [r, cres] using P312.centered_range hp n
  have hr2 : 2 * |r| ≤ (p : ℤ) := by
    have habs : |(2 : ℤ) * r| ≤ (p : ℤ) := by
      apply abs_le.mpr
      constructor
      · dsimp [r]
        omega
      · dsimp [r]
        omega
    have heq : |(2 : ℤ) * r| = 2 * |r| := by
      rw [abs_mul]
      norm_num
    omega
  have hdvd := P312.centered_dvd p n
  obtain ⟨k, hk⟩ := hdvd
  have hkCast : (n : ℝ) - (r : ℝ) = (p : ℝ) * (k : ℝ) := by
    have : ((n - r : ℤ) : ℝ) = (((p : ℤ) * k : ℤ) : ℝ) := by rw [show n - r = (p : ℤ) * k from hk]
    push_cast at this
    linarith
  have hquot : (n : ℝ) / (p : ℝ) = (k : ℝ) + (r : ℝ) / (p : ℝ) := by
    field_simp [hpR.ne']
    linarith
  have hcp_eq : cphase ((n : ℝ) / (p : ℝ)) = cphase ((r : ℝ) / (p : ℝ)) := by
    rw [hquot, cphase_add, cphase_int, one_mul]
  let z : ℂ := cphase ((r : ℝ) / (p : ℝ))
  have hz_norm : ‖z‖ = 1 := cphase_norm _
  have hphase_pos : 0 < ‖z - 1‖ := by
    have hrpos : 0 < |(r : ℝ)| := by
      have hrR_ne : (r : ℝ) ≠ 0 := by exact_mod_cast hr_ne
      exact abs_pos.mpr hrR_ne
    have hdiff := phase_diff_ge_int hp r hr2
    have hpos : 0 < 4 * |(r : ℝ)| / (p : ℝ) := by positivity
    linarith
  have hz_ne1 : z ≠ 1 := by
    intro hz1
    rw [hz1, sub_self, norm_zero] at hphase_pos
    exact lt_irrefl 0 hphase_pos
  have hgeom := geom_avg_norm_le_of_ne z hz_norm hM hz_ne1
  have hdiff := phase_diff_ge_int hp r hr2
  have hrpos : 0 < |(r : ℝ)| := by
    have hrR_ne : (r : ℝ) ≠ 0 := by exact_mod_cast hr_ne
    exact abs_pos.mpr hrR_ne
  have hnorm_eq : ‖factorSum p M n‖ = ‖geomSum z M‖ / (M : ℝ) := by
    rw [factorSum_eq_geom p M n hp, hcp_eq, norm_mul, norm_one_div_nat_complex]
    ring
  rw [hnorm_eq]
  refine hgeom.trans ?_
  have hMd : 0 < (M : ℝ) * ‖z - 1‖ := mul_pos hMpos hphase_pos
  have hrRpos : 0 < |(r : ℝ)| := hrpos
  have hcross : 2 * (2 * (M : ℝ) * |(r : ℝ)|) ≤ (p : ℝ) * ((M : ℝ) * ‖z - 1‖) := by
    have h1 : 4 * |(r : ℝ)| ≤ (p : ℝ) * ‖z - 1‖ := by
      have := mul_le_mul_of_nonneg_left hdiff hpR.le
      field_simp [hpR.ne'] at this
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hMpos.le
    nlinarith
  rw [div_le_div_iff₀ hMd (by positivity : 0 < 2 * (M : ℝ) * |(r : ℝ)|)]
  nlinarith [hcross]

end

end P312III
