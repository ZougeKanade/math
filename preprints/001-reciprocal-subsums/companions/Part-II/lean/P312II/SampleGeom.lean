module

public import P312II.SampleIntegralBounds
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

open scoped BigOperators Classical

namespace P312II

noncomputable section

lemma norm_osc_le_div_dist (h : ℕ) {p : ℕ} (hp : 0 < p) (t : ℝ)
    (hδ : 0 < |t - ((round (t / (p : ℝ)) : ℤ) : ℝ) * (p : ℝ)|) :
    ‖osc h (t / (p : ℝ))‖ ≤
      (p : ℝ) / (2 * ((h : ℝ) + 1) * |t - ((round (t / (p : ℝ)) : ℤ) : ℝ) * (p : ℝ)|) := by
  let m : ℤ := round (t / (p : ℝ))
  let φ : ℝ := t / (p : ℝ) - (m : ℝ)
  let δ : ℝ := |t - (m : ℝ) * (p : ℝ)|
  have hφabs : |φ| ≤ 1 / 2 := abs_sub_round (t / (p : ℝ))
  have hδeq : δ = (p : ℝ) * |φ| := by
    have h1 : t - (m : ℝ) * (p : ℝ) = (p : ℝ) * φ := by
      dsimp [φ]
      field_simp
    dsimp [δ]
    rw [h1, abs_mul, abs_of_pos (by exact_mod_cast hp)]
  have hφpos : 0 < |φ| := by
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hδpl : 0 < (p : ℝ) * |φ| := by rwa [← hδeq]
    rw [mul_comm] at hδpl
    exact pos_of_mul_pos_left hδpl hppos.le
  let z : ℂ := Complex.exp (((2 * Real.pi * (t / (p : ℝ)) : ℝ) : ℂ) * Complex.I)
  have hz : z = Complex.exp (((2 * Real.pi * φ : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨m, ?_⟩
    have hθeq : t / (p : ℝ) = φ + (m : ℝ) := by dsimp [φ]; ring
    rw [hθeq]
    push_cast
    ring
  have hchord : ‖(1 : ℂ) - z‖ = 2 * |Real.sin (Real.pi * φ)| := by
    rw [show (1 : ℂ) - z = -(z - 1) by ring, norm_neg, hz]
    have harg : (((2 * Real.pi * φ : ℝ) : ℂ) * Complex.I) =
        Complex.I * (2 * Real.pi * φ : ℝ) := by rw [mul_comm]
    rw [harg, Complex.norm_exp_I_mul_ofReal_sub_one]
    rw [show (2 * Real.pi * φ) / 2 = Real.pi * φ by ring]
    norm_num [Real.norm_eq_abs, abs_mul]
  have hsinlow : 4 * |φ| ≤ ‖(1 : ℂ) - z‖ := by
    have hle : |Real.pi * φ| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [hφabs, Real.pi_pos]
    have hs := Real.mul_abs_le_abs_sin hle
    have ha : |Real.pi * φ| = Real.pi * |φ| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
    rw [ha] at hs
    rw [hchord]
    have hpipos := Real.pi_pos
    have hs2 : 2 * |φ| ≤ |Real.sin (Real.pi * φ)| := by
      have h := hs
      field_simp at h
      linarith
    linarith
  have hgeom := geom_sum_mul_neg z (h + 1)
  have hnormeq : ‖(∑ j ∈ Finset.range (h + 1), z ^ j)‖ * ‖(1 : ℂ) - z‖ =
      ‖(1 : ℂ) - z ^ (h + 1)‖ := by
    rw [← norm_mul, hgeom]
  have hnormz : ‖z‖ = 1 := by
    dsimp [z]
    exact Complex.norm_exp_ofReal_mul_I _
  have hnzpow : ‖z ^ (h + 1)‖ = 1 := by rw [norm_pow, hnormz, one_pow]
  have hrhs : ‖(1 : ℂ) - z ^ (h + 1)‖ ≤ 2 := by
    calc ‖(1 : ℂ) - z ^ (h + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ (h + 1)‖ := norm_sub_le _ _
      _ = 2 := by simp [hnzpow]; norm_num
  have hsumle : ‖(∑ j ∈ Finset.range (h + 1), z ^ j)‖ ≤ 1 / (2 * |φ|) := by
    have hprodle : ‖(∑ j ∈ Finset.range (h + 1), z ^ j)‖ * ‖(1 : ℂ) - z‖ ≤ 2 := by
      rw [hnormeq]
      exact hrhs
    have hnonneg : 0 ≤ ‖(∑ j ∈ Finset.range (h + 1), z ^ j)‖ := norm_nonneg _
    have hchordnonneg : 0 ≤ ‖(1 : ℂ) - z‖ := norm_nonneg _
    have hmul : ‖(∑ j ∈ Finset.range (h + 1), z ^ j)‖ * (4 * |φ|) ≤ 2 := by
      have := mul_le_mul_of_nonneg_left hsinlow hnonneg
      linarith
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hosc : ‖osc h (t / (p : ℝ))‖ =
      ‖(∑ j ∈ Finset.range (h + 1), z ^ j)‖ / ((h + 1 : ℕ) : ℝ) := by
    rw [osc_apply, norm_div, Complex.norm_natCast]
  rw [hosc]
  have hhpos : (0 : ℝ) < ((h + 1 : ℕ) : ℝ) := by positivity
  calc ‖(∑ j ∈ Finset.range (h + 1), z ^ j)‖ / ((h + 1 : ℕ) : ℝ)
      ≤ (1 / (2 * |φ|)) / ((h + 1 : ℕ) : ℝ) := by
        exact div_le_div_of_nonneg_right hsumle (by positivity)
    _ = (p : ℝ) / (2 * ((h + 1 : ℕ) : ℝ) * δ) := by
        rw [show |φ| = δ / (p : ℝ) by rw [hδeq]; field_simp]
        field_simp
    _ = (p : ℝ) / (2 * ((h : ℝ) + 1) *
        |t - ((round (t / (p : ℝ)) : ℤ) : ℝ) * (p : ℝ)|) := by
        dsimp [δ, m]
        norm_num

end

end P312II
