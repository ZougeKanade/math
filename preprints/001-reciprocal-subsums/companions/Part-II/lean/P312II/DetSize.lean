module

public import P312II.BlockDet
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Crude determinant-size estimate for a parity-class block. -/

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option linter.style.haveILetI false

lemma det_block_sq_lt_two_pow {x : ℝ} {r d M : ℕ}
    (hx : 1 ≤ x) (hL : 1 ≤ Real.log x) (hd : 1 ≤ d) (hr0 : 0 < r)
    (hr : (r : ℝ) ≤ x ^ 2) (hM : 100 * (d : ℝ) * Real.log x ≤ (M : ℝ))
    (D : ℕ) (hDpos : 0 < D)
    (hD : D ≤ Nat.factorial r * ((⌊x ^ 4⌋₊ + 1) ^ d) ^ r) :
    (D : ℝ) ^ 2 < (2 : ℝ) ^ (M * r) := by
  let B : ℕ := (⌊x ^ 4⌋₊ + 1) ^ d
  let Lx : ℝ := Real.log x
  have hx0 : 0 < x := by linarith
  have hLpos : 0 < Lx := by linarith
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr0
  have hBpos : 0 < B := by positivity
  have hfactpos : 0 < Nat.factorial r := Nat.factorial_pos r
  have hDcast : (D : ℝ) ≤ (Nat.factorial r : ℝ) * (B : ℝ) ^ r := by
    exact_mod_cast hD
  have hDposR : 0 < (D : ℝ) := by exact_mod_cast hDpos
  have hlogD : Real.log (D : ℝ) ≤
      Real.log (Nat.factorial r : ℝ) + (r : ℝ) * Real.log (B : ℝ) := by
    calc Real.log (D : ℝ)
        ≤ Real.log ((Nat.factorial r : ℝ) * (B : ℝ) ^ r) :=
          Real.log_le_log hDposR hDcast
      _ = _ := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hfactpow : (Nat.factorial r : ℝ) ≤ (r : ℝ) ^ r := by
    exact_mod_cast Nat.factorial_le_pow r
  have hlogfact : Real.log (Nat.factorial r : ℝ) ≤ (r : ℝ) * Real.log (r : ℝ) := by
    have h := Real.log_le_log (by positivity) hfactpow
    simpa [Real.log_pow] using h
  have hlogr : Real.log (r : ℝ) ≤ 2 * Lx := by
    have h := Real.log_le_log hrpos hr
    have hx2 : Real.log (x ^ 2) = 2 * Lx := by rw [Real.log_pow]; simp [Lx]
    rw [hx2] at h
    exact h
  have hNle : ((⌊x ^ 4⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * x ^ 4 := by
    have hfloor : (⌊x ^ 4⌋₊ : ℝ) ≤ x ^ 4 :=
      Nat.floor_le (by positivity)
    have hx4 : 1 ≤ x ^ 4 := by nlinarith [sq_nonneg (x ^ 2 - 1)]
    norm_num only [Nat.cast_add, Nat.cast_one]
    linarith
  have hlogN : Real.log ((⌊x ^ 4⌋₊ + 1 : ℕ) : ℝ) ≤ 5 * Lx := by
    have hNpos : (0 : ℝ) < (⌊x ^ 4⌋₊ + 1 : ℕ) := by positivity
    have h := Real.log_le_log hNpos hNle
    have h2 : Real.log (2 * x ^ 4) = Real.log 2 + 4 * Lx := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      simp [Lx]
    rw [h2] at h
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; norm_num1 at this ⊢; linarith [Real.log_two_lt_d9]
    nlinarith
  have hlogB : Real.log (B : ℝ) ≤ (d : ℝ) * (5 * Lx) := by
    have hBcast : (B : ℝ) = ((⌊x ^ 4⌋₊ + 1 : ℕ) : ℝ) ^ d := by simp [B]
    rw [hBcast, Real.log_pow]
    have hd0 : (0 : ℝ) ≤ d := by positivity
    nlinarith
  have hsum := hlogD
  have hsum2 : Real.log (D : ℝ) ≤ (r : ℝ) * (2 * Lx) + (r : ℝ) * ((d : ℝ) * (5 * Lx)) := by
    nlinarith [hlogfact, hlogr, hlogB]
  have hsum2two : 2 * Real.log (D : ℝ) ≤
      2 * ((r : ℝ) * (2 * Lx) + (r : ℝ) * ((d : ℝ) * (5 * Lx))) := by
    linarith [hsum2]
  have hcoeff : 2 * ((r : ℝ) * (2 * Lx) + (r : ℝ) * ((d : ℝ) * (5 * Lx))) <
      ((M * r : ℕ) : ℝ) * Real.log 2 := by
    have hlog2a := Real.log_two_gt_d9
    have hlog2b := Real.log_two_lt_d9
    have hM0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
    have hL0 : 0 ≤ Lx := by linarith
    have hrle : (r : ℝ) ≤ (x ^ 2) := hr
    have hMmul : (100 : ℝ) * (d : ℝ) * Lx * (r : ℝ) ≤ (M : ℝ) * (r : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_right hM hrpos.le]
    have hcoef : (r : ℝ) * (2 * Lx) + (r : ℝ) * ((d : ℝ) * (5 * Lx)) ≤
        14 * (d : ℝ) * Lx * (r : ℝ) := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hterm : (2 : ℝ) * Lx ≤ 2 * (d : ℝ) * Lx := by
        nlinarith [mul_le_mul_of_nonneg_left hd1 (show 0 ≤ 2 * Lx by positivity)]
      have htermr := mul_le_mul_of_nonneg_left hterm hrpos.le
      nlinarith [htermr]
    have hsdpos : 0 < (d : ℝ) * Lx * (r : ℝ) := by positivity
    have hlog28 : (28 : ℝ) < 100 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h14le := mul_lt_mul_of_pos_right hlog28 hsdpos
    have hlog2pos : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hM2 := mul_le_mul_of_nonneg_right hMmul hlog2pos.le
    simp only [Nat.cast_mul] at hM2 ⊢
    nlinarith [hcoef, h14le, hM2]
  have hlog2pow : Real.log ((2 : ℝ) ^ (M * r)) = ((M * r : ℕ) : ℝ) * Real.log 2 := by
    rw [Real.log_pow]
  have htwo : Real.log ((D : ℝ) ^ 2) < Real.log ((2 : ℝ) ^ (M * r)) := by
    rw [Real.log_pow, hlog2pow]
    simp only [Nat.cast_mul] at hcoeff ⊢
    have hgoal : (2 : ℝ) * Real.log (D : ℝ) < (M : ℝ) * (r : ℝ) * Real.log 2 :=
      lt_of_le_of_lt hsum2two hcoeff
    simpa only [Nat.cast_ofNat] using hgoal
  exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp htwo

end
end P312II
