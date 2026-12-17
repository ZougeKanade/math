module

public import P312II.TailEstimate
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.PSeries

/-! Constants for the fixed-iteration tail estimate (Theorem 1.3). -/

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

def iterB (k : ℕ) : ℝ := min tableCstar 1 / (1000 * (2 : ℝ) ^ k)
def iterCW (k : ℕ) : ℝ := (10001 : ℝ) ^ k * (1 + 1 / iterB k) * 1000000 * 10001
def iterC (k : ℕ) : ℝ := max 200 (1000 * (10001 : ℝ) ^ k)
def iterW (k : ℕ) (x y : ℝ) : ℝ :=
  iterCW k * Real.rpow (x / y) (1 / ((k : ℝ) + 1)) * Real.rpow (L x) (1 + (k : ℝ) / 2)

lemma iterB_pos (k : ℕ) : 0 < iterB k := by
  unfold iterB
  apply div_pos ?_ (by positivity)
  exact lt_min tableCstar_pos (by norm_num)

lemma iterB_le_one (k : ℕ) : iterB k ≤ 1 := by
  unfold iterB
  have hden : (0 : ℝ) < 1000 * (2 : ℝ) ^ k := by positivity
  rw [div_le_iff₀ hden]
  calc min tableCstar 1 ≤ 1 := min_le_right _ _
    _ ≤ 1 * (1000 * (2 : ℝ) ^ k) := by
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith

lemma iterB_le_cstar (k : ℕ) : iterB k ≤ tableCstar := by
  unfold iterB
  have hden : (0 : ℝ) < 1000 * (2 : ℝ) ^ k := by positivity
  rw [div_le_iff₀ hden]
  have hpow : (1 : ℝ) ≤ 1000 * (2 : ℝ) ^ k := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  nlinarith [min_le_left tableCstar (1:ℝ), tableCstar_pos]

lemma iterB_le_small (k : ℕ) : iterB k ≤ 1 / (1000 * (2 : ℝ) ^ k) := by
  unfold iterB
  have hden : (0 : ℝ) < 1000 * (2 : ℝ) ^ k := by positivity
  rw [div_le_iff₀ hden]
  calc min tableCstar 1 ≤ 1 := min_le_right _ _
    _ = (1 / (1000 * (2 : ℝ) ^ k)) * (1000 * (2 : ℝ) ^ k) := by field_simp

lemma iterB_le_cstar_div (k : ℕ) : iterB k ≤ tableCstar / (1000 * (2 : ℝ) ^ k) := by
  unfold iterB
  exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)

lemma iterCW_pos (k : ℕ) : 0 < iterCW k := by
  unfold iterCW
  have hb := iterB_pos k
  positivity

lemma iterCW_ge_invB (k : ℕ) : 1 / iterB k ≤ iterCW k := by
  unfold iterCW
  have hb := iterB_pos k
  have hP : (1 : ℝ) ≤ (10001 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hA : (1 : ℝ) ≤ 1 + 1 / iterB k := by
    have _hb := iterB_pos k
    have : (0 : ℝ) < 1 / iterB k := by positivity
    linarith
  have hB : (1 : ℝ) ≤ 1000000 := by norm_num
  have hC : (1 : ℝ) ≤ 10001 := by norm_num
  nlinarith [mul_nonneg (sub_nonneg.mpr hP) (by positivity), hP, hA, hB, hC]

lemma iterCW_ge_two_pow (k : ℕ) : (2 : ℝ) ^ k ≤ iterCW k := by
  have hle := iterB_le_small k
  have hb := iterB_pos k
  have hinv : 1000 * (2 : ℝ) ^ k ≤ 1 / iterB k := by
    have h := one_div_le_one_div_of_le hb hle
    simpa using h
  have hP : (1 : ℝ) ≤ (10001 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hA : (1 : ℝ) ≤ 1 + 1 / iterB k := by
    have _hb := iterB_pos k
    have : (0 : ℝ) < 1 / iterB k := by positivity
    linarith
  have hB : (1 : ℝ) ≤ 1000000 := by norm_num
  have hC : (1 : ℝ) ≤ 10001 := by norm_num
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
  unfold iterCW
  nlinarith [hinv, hP, hA, hB, hC, hpow]

lemma iterCW_ge_coeff (k : ℕ) : 4000 * (10001 : ℝ) ^ (k + 1) ≤ iterCW k := by
  have hb := iterB_pos k
  have hA : (1 : ℝ) ≤ 1 + 1 / iterB k := by
    have _hb := iterB_pos k
    have : (0 : ℝ) < 1 / iterB k := by positivity
    linarith
  have hP : (0 : ℝ) ≤ (10001 : ℝ) ^ k := by positivity
  have hP1 : (0 : ℝ) < (10001 : ℝ) ^ (k + 1) := by positivity
  unfold iterCW
  rw [pow_succ]
  nlinarith [hA, hP, hP1]

lemma one_le_iterCW (k : ℕ) : 1 ≤ iterCW k := by
  have h := iterCW_ge_two_pow k
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  linarith

lemma iterCW_ge_one_million (k : ℕ) : 1000000 ≤ iterCW k := by
  have hP : (1 : ℝ) ≤ (10001 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hb := iterB_pos k
  have hA : (1 : ℝ) ≤ 1 + 1 / iterB k := by
    have _hb := iterB_pos k
    have : (0 : ℝ) < 1 / iterB k := by positivity
    linarith
  unfold iterCW
  nlinarith [hP, hA]

lemma iterC_ge200 (k : ℕ) : 200 ≤ iterC k := le_max_left _ _
lemma iterC_ge1000 (k : ℕ) : 1000 * (10001 : ℝ) ^ k ≤ iterC k := le_max_right _ _
lemma iterC_pos (k : ℕ) : 0 < iterC k := lt_of_lt_of_le (by norm_num) (iterC_ge200 k)

end
end P312II
