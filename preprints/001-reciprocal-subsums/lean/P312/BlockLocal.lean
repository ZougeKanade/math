module

public import P312.BlockMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace P312

private lemma cos_local {z : ℝ} (hz : |z| ≤ 1) : 1-z^2 ≤ Real.cos z := by
  have h := (abs_le.mp (Real.cos_bound hz)).1
  have hp := pow_le_pow_of_le_one (abs_nonneg z) hz (by decide : 2 ≤ 4)
  rw [sq_abs] at hp
  nlinarith

private lemma sin_local {z : ℝ} (hz : |z| ≤ 1) : |Real.sin z - z| ≤ |z|^3 := by
  have h := Real.sin_bound hz
  rw [show Real.sin z - z = (Real.sin z - (z - z^3/6)) - z^3/6 by ring]
  apply (abs_sub _ _).trans
  rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have hp := pow_le_pow_of_le_one (abs_nonneg z) hz (by decide : 3 ≤ 5)
  linarith [pow_nonneg (abs_nonneg z) 3]

lemma wave_error {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) : ‖wave z - 1‖ ≤ 2*z := by
  have h := cos_local (show |z| ≤ 1 by rwa [abs_of_nonneg hz])
  rw [← wave_re] at h
  have he := Complex.sq_norm (wave z)
  rw [wave_norm, Complex.normSq_apply] at he
  have he' := Complex.sq_norm (wave z - 1)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im] at he'
  nlinarith [norm_nonneg (wave z - 1)]

private lemma bm_add (θ : ℝ) (r : ℕ) (f g : ℕ → ℝ) :
    bm θ r (fun j => f j + g j) = bm θ r f + bm θ r g := by
  simp only [bm, Finset.sum_add_distrib]
  ring

private lemma bm_abs {θ : ℝ} {r : ℕ} (hp : 0 ≤ θ ∧ θ ≤ 1) (f : ℕ → ℝ) :
    |bm θ r f| ≤ bm θ r (fun j => |f j|) := by
  apply abs_le.mpr
  constructor
  · have h := bm_mono (r := r) hp (f := fun j => -1 * f j) (g := fun j => |f j|)
      (fun j _ => by simpa using neg_le_abs (f j))
    rw [bm_mul] at h
    linarith
  · exact bm_mono hp (fun j _ => le_abs_self _)

/-- For a centered block, the loss of real part is quadratic, and its
imaginary part is cubic. Both errors carry the activation probability. -/
theorem centered_local {θ b : ℝ} {r : ℕ} (hp : 0 ≤ θ ∧ θ ≤ 1)
    (hb : 0 ≤ b) (hr : r*b ≤ 1) :
    let z := wave (-(θ * (r*b) / 2)) * blockChar θ r b
    1 - θ * (r*b)^2 ≤ z.re ∧ |z.im| ≤ θ * (r*b)^3 := by
  let R := (r : ℝ)*b
  let m := θ*R/2
  let v (j : ℕ) := -m + j*b
  have hR : 0 ≤ R := by unfold R; positivity
  have hm : 0 ≤ m := by unfold m; exact div_nonneg (mul_nonneg hp.1 hR) (by norm_num)
  have hm' : m ≤ R := by unfold m; nlinarith [mul_le_mul_of_nonneg_right hp.2 hR]
  have hv (j : ℕ) (hj : j ≤ r) : |v j| ≤ R := by
    have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj : (j : ℝ) ≤ r) hb
    change (j : ℝ)*b ≤ R at h
    unfold v
    exact abs_le.mpr ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hb], by linarith⟩
  have hmean (a : ℝ) : bm θ r (fun j => a + j*b) = a + m := by
    rw [bm_add, bm_const]
    simp_rw [mul_comm (_ : ℝ) b, bm_mul, bm_id]
    unfold m R
    ring
  have hzero : bm θ r v = 0 := by simp [v, hmean]
  have hfirst : bm θ r (fun j => |v j|) ≤ θ*R := by
    apply le_trans (bm_mono hp (g := fun j => m + j*b) (by
      intro j _
      have : 0 ≤ (j : ℝ)*b := by positivity
      unfold v
      exact abs_le.mpr ⟨by linarith, by linarith⟩))
    rw [hmean]
    unfold m
    linarith
  dsimp only
  constructor
  · have h := bm_re (-m) b θ r 1
    simp only [mul_one, wave_re] at h
    change 1 - θ*R^2 ≤ (wave (-m) * blockChar θ r b).re
    rw [h]
    apply le_trans _ (bm_mono hp (f := fun j => 1 - R * |v j|) (by
      intro j hj
      apply le_trans _ (cos_local ((hv j hj).trans hr))
      have ht := mul_le_mul_of_nonneg_right (hv j hj) (abs_nonneg (v j))
      rw [← sq, sq_abs] at ht
      linarith))
    rw [bm_sub, bm_const, bm_mul]
    linarith [mul_le_mul_of_nonneg_left hfirst hR]
  · change |(wave (-m) * blockChar θ r b).im| ≤ θ*R^3
    rw [bm_im]
    change |bm θ r (fun j => Real.sin (v j))| ≤ _
    rw [← sub_zero (bm _ _ _), ← hzero, ← bm_sub]
    apply (bm_abs hp _).trans
    apply le_trans (bm_mono hp (g := fun j => R^2 * |v j|) (by
      intro j hj
      apply (sin_local ((hv j hj).trans hr)).trans
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hv j hj) 2)
        (abs_nonneg _)))
    rw [bm_mul]
    linarith [mul_le_mul_of_nonneg_left hfirst (sq_nonneg R)]

end P312
