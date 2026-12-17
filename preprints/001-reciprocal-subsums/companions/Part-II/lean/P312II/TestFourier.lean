module
public import P312II.TestIntegral
public import Mathlib.Analysis.Fourier.FourierTransform

@[expose] public section
open scoped Classical FourierTransform
open MeasureTheory
namespace P312II
noncomputable section

def testC (x : ℝ) : ℂ := (testF x : ℂ)
def testFT (u : ℝ) : ℂ := 𝓕 testC u

lemma testC_continuous : Continuous testC := Complex.continuous_ofReal.comp testF_continuous

lemma testF_support_subset_Icc : Function.support testF ⊆ Set.Icc (-1 : ℝ) 0 := by
  intro x hx
  by_contra hxI
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hxI
  rcases hxI with hlt | hgt
  · exact hx (testF_eq_zero_of_le_neg_one hlt.le)
  · exact hx (testF_eq_zero_of_nonneg hgt.le)

lemma testC_support_subset_Icc : Function.support testC ⊆ Set.Icc (-1 : ℝ) 0 := by
  intro x hx
  apply testF_support_subset_Icc
  intro hzero
  exact hx (by simp [testC, hzero])

lemma testF_hasCompactSupport : HasCompactSupport testF :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc testF_support_subset_Icc

lemma testC_hasCompactSupport : HasCompactSupport testC :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc testC_support_subset_Icc

lemma testF_integrable : Integrable testF :=
  testF_continuous.integrable_of_hasCompactSupport testF_hasCompactSupport

lemma testC_integrable : Integrable testC :=
  testC_continuous.integrable_of_hasCompactSupport testC_hasCompactSupport

lemma testFT_apply (u : ℝ) :
    testFT u = ∫ x : ℝ, Complex.exp ((Complex.ofReal (-2 * Real.pi * x * u)) * Complex.I) * testC x := by
  rw [testFT, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul]

lemma testFT_zero : testFT 0 = 1 := by
  rw [testFT_apply]
  have h : (fun x : ℝ => Complex.exp ((Complex.ofReal (-2 * Real.pi * x * (0 : ℝ))) * Complex.I) * testC x) =
      testC := by
    funext x
    simp
  rw [h]
  change (∫ x : ℝ, (testF x : ℂ)) = 1
  rw [integral_complex_ofReal, integral_testF]
  norm_num

lemma testFT_norm_le_one (u : ℝ) : ‖testFT u‖ ≤ 1 := by
  have h := Real.norm_fourier_le_integral_norm testC u
  have hnorm : ∀ x : ℝ, ‖testC x‖ = testF x := by
    intro x
    simp [testC, abs_of_nonneg (testF_nonneg x)]
  have hint : (∫ x : ℝ, ‖testC x‖) = 1 := by
    calc
      (∫ x : ℝ, ‖testC x‖) = ∫ x : ℝ, testF x := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hnorm
      _ = 1 := integral_testF
  rwa [hint] at h

end
end P312II