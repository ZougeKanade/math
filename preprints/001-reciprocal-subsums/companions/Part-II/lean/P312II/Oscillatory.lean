module

public import P312.BlockMean
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators Classical

namespace P312II

noncomputable section

def osc (h : ℕ) (x : ℝ) : ℂ := P312.blockChar 1 h (2 * Real.pi * x)

lemma osc_apply (h : ℕ) (x : ℝ) :
    osc h x = (∑ j ∈ Finset.range (h + 1),
      Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) ^ j) / ((h + 1 : ℕ) : ℂ) := by
  simp [osc, P312.blockChar]

lemma osc_norm_le_one (h : ℕ) (x : ℝ) : ‖osc h x‖ ≤ 1 :=
  P312.block_norm_le_one (by norm_num) h _

lemma blockChar_add_two_pi_mul_int (h : ℕ) (b : ℝ) (n : ℤ) :
    P312.blockChar 1 h (b + 2 * Real.pi * (n : ℝ)) = P312.blockChar 1 h b := by
  simp [P312.blockChar]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have he : ((b : ℂ) + 2 * (Real.pi : ℂ) * (n : ℂ)) * Complex.I =
      (b : ℂ) * Complex.I + (n : ℂ) * (2 * Real.pi * Complex.I) := by
    ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma osc_round (h : ℕ) (x : ℝ) :
    osc h x = P312.blockChar 1 h (2 * Real.pi * (x - (round x : ℝ))) := by
  rw [osc]
  have hb : 2 * Real.pi * x = 2 * Real.pi * (x - (round x : ℝ)) + 2 * Real.pi * (round x : ℝ) := by
    ring
  rw [hb, blockChar_add_two_pi_mul_int]

lemma norm_sq_osc_le_one (h : ℕ) (x : ℝ) : Complex.normSq (osc h x) ≤ 1 := by
  rw [Complex.normSq_eq_norm_sq]
  have := osc_norm_le_one h x
  nlinarith [norm_nonneg (osc h x)]


lemma normSq_sum_exp_fin (n : ℕ) (θ : ℝ) :
    Complex.normSq (∑ j : Fin n, Complex.exp ((((j : ℝ) * θ : ℝ) : ℂ) * Complex.I)) =
      ∑ j : Fin n, ∑ k : Fin n, Real.cos (θ * ((j : ℝ) - (k : ℝ))) := by
  have hre : ∀ j : Fin n,
      (Complex.exp ((((j : ℝ) * θ : ℝ) : ℂ) * Complex.I)).re = Real.cos (θ * (j : ℝ)) := by
    intro j
    rw [Complex.exp_ofReal_mul_I_re]
    congr 1
    ring
  have him : ∀ j : Fin n,
      (Complex.exp ((((j : ℝ) * θ : ℝ) : ℂ) * Complex.I)).im = Real.sin (θ * (j : ℝ)) := by
    intro j
    rw [Complex.exp_ofReal_mul_I_im]
    congr 1
    ring
  rw [Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  simp only [hre, him]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Real.cos_sub]
  congr 1
  ring

lemma norm_sq_osc_eq_average (h : ℕ) (x : ℝ) :
    Complex.normSq (osc h x) =
      (1 / ((h + 1 : ℕ) : ℝ) ^ 2) *
        ∑ j : Fin (h + 1), ∑ k : Fin (h + 1),
          Real.cos (2 * Real.pi * x * ((j : ℝ) - (k : ℝ))) := by
  rw [osc_apply]
  have hpow : ∀ j : Fin (h + 1),
      Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) ^ (j : ℕ) =
        Complex.exp ((((j : ℝ) * (2 * Real.pi * x) : ℝ) : ℂ) * Complex.I) := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hpow]
  rw [Complex.normSq_div, normSq_sum_exp_fin]
  have hden : Complex.normSq (((h + 1 : ℕ) : ℂ)) = ((h + 1 : ℕ) : ℝ) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_natCast]
  rw [hden]
  ring

end

end P312II