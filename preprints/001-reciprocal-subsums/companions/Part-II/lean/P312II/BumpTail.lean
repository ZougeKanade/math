module
public import P312II.FourierIdentity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
open MeasureTheory Set
open scoped BigOperators

namespace P312II
noncomputable section

/-- The quadratic Fourier decay over the positive half line, written as a power. -/
lemma bumpFT_norm_le_energy_mul_inv_sq {u : ℝ} (hu : 0 < u) :
    ‖bumpFT u‖ ≤ bumpFTEnergy * u ^ (-2 : ℝ) := by
  have hq := bumpFT_norm_le_quadratic u
  have hden : u ^ 2 ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
  have hdiv : bumpFTEnergy / (1 + u ^ 2) ≤ bumpFTEnergy / u ^ 2 := by
    exact div_le_div_of_nonneg_left bumpFTEnergy_nonneg (by positivity) hden
  have hp : u ^ (-2 : ℝ) = (u ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hu.le, Real.rpow_two]
  have heq : bumpFTEnergy * u ^ (-2 : ℝ) = bumpFTEnergy / u ^ 2 := by
    rw [hp, div_eq_mul_inv]
  rw [heq]
  exact hq.trans hdiv

/-- Tail bound for the Fourier transform of the normalized bump. -/
lemma bumpFT_tail_bound {T : ℝ} (hT : 1 ≤ T) :
    ∫ u in Ioi T, ‖bumpFT u‖ ≤ bumpFTEnergy / T := by
  have hT0 : 0 < T := by linarith
  have hpow : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Ioi T) := by
    exact integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hT0
  have hmaj : IntegrableOn (fun u : ℝ => bumpFTEnergy * u ^ (-2 : ℝ)) (Ioi T) := by
    exact hpow.const_mul bumpFTEnergy
  have hle :
      ∫ u in Ioi T, ‖bumpFT u‖ ≤ ∫ u in Ioi T, bumpFTEnergy * u ^ (-2 : ℝ) := by
    apply setIntegral_mono_on bumpFT_integrable.norm.integrableOn hmaj measurableSet_Ioi
    intro u hu
    have hu0 : 0 < u := hT0.trans_le (le_of_lt hu)
    exact bumpFT_norm_le_energy_mul_inv_sq hu0
  have hint : ∫ u in Ioi T, bumpFTEnergy * u ^ (-2 : ℝ) = bumpFTEnergy / T := by
    rw [integral_const_mul]
    rw [integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hT0]
    rw [show ((-2 : ℝ) + 1) = -1 by norm_num, Real.rpow_neg_one]
    field_simp
  calc
    ∫ u in Ioi T, ‖bumpFT u‖ ≤ ∫ u in Ioi T, bumpFTEnergy * u ^ (-2 : ℝ) := hle
    _ = bumpFTEnergy / T := hint

end

end P312II
