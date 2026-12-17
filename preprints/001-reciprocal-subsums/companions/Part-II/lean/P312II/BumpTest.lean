module
public import P312II.TestFourier
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
open scoped Classical FourierTransform ContDiff
open MeasureTheory
namespace P312II
noncomputable section
set_option maxHeartbeats 800000

/-- A smooth bump supported on the interval [-1,0]. -/
def bumpBase : ContDiffBump (-1 / 2 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def bumpF (x : ℝ) : ℝ := bumpBase.normed volume x
def bumpC (x : ℝ) : ℂ := (bumpF x : ℂ)
def bumpFT (u : ℝ) : ℂ := 𝓕 bumpC u

lemma bumpF_nonneg (x : ℝ) : 0 ≤ bumpF x := bumpBase.nonneg_normed x

lemma bumpF_contDiff : ContDiff ℝ ∞ bumpF := by
  unfold bumpF
  exact bumpBase.contDiff_normed (μ := volume)

lemma bumpF_continuous : Continuous bumpF := bumpF_contDiff.continuous

lemma bumpF_support_subset_Icc : Function.support bumpF ⊆ Set.Icc (-1 : ℝ) 0 := by
  intro x hx
  have hx' : |x - (-1 / 2)| < 1 / 2 := by
    have h := hx
    unfold bumpF at h
    rw [bumpBase.support_normed_eq, Metric.mem_ball, Real.dist_eq] at h
    exact h
  have habs := abs_lt.mp hx'
  rw [Set.mem_Icc]
  constructor <;> linarith

lemma bumpF_hasCompactSupport : HasCompactSupport bumpF :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc bumpF_support_subset_Icc

lemma bumpF_integrable : Integrable bumpF := by
  unfold bumpF
  exact bumpBase.integrable_normed (μ := volume)

lemma integral_bumpF : ∫ x : ℝ, bumpF x = 1 := by
  unfold bumpF
  exact bumpBase.integral_normed (μ := volume)

lemma bumpC_contDiff : ContDiff ℝ ∞ bumpC := by
  change ContDiff ℝ ∞ (Complex.ofRealCLM ∘ bumpF)
  exact Complex.ofRealCLM.contDiff.comp bumpF_contDiff

lemma bumpC_continuous : Continuous bumpC := bumpC_contDiff.continuous

lemma bumpC_support_subset_Icc : Function.support bumpC ⊆ Set.Icc (-1 : ℝ) 0 := by
  intro x hx
  apply bumpF_support_subset_Icc
  intro hzero
  exact hx (by simp [bumpC, hzero])

lemma bumpC_hasCompactSupport : HasCompactSupport bumpC :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc bumpC_support_subset_Icc

lemma bumpC_integrable : Integrable bumpC :=
  bumpC_continuous.integrable_of_hasCompactSupport bumpC_hasCompactSupport

lemma integral_bumpC : ∫ x : ℝ, bumpC x = 1 := by
  change (∫ x : ℝ, (bumpF x : ℂ)) = 1
  rw [integral_complex_ofReal, integral_bumpF]
  norm_num

lemma bumpFT_apply (u : ℝ) :
    bumpFT u = ∫ x : ℝ, Complex.exp ((Complex.ofReal (-2 * Real.pi * x * u)) * Complex.I) * bumpC x := by
  rw [bumpFT, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul]

lemma bumpFT_zero : bumpFT 0 = 1 := by
  rw [bumpFT_apply]
  have h : (fun x : ℝ => Complex.exp ((Complex.ofReal (-2 * Real.pi * x * (0 : ℝ))) * Complex.I) * bumpC x) = bumpC := by
    funext x
    simp
  rw [h, integral_bumpC]

lemma bumpFT_continuous : Continuous bumpFT := by
  have h : Continuous (fun u : ℝ => 𝓕 bumpC u) :=
    VectorFourier.fourierIntegral_continuous (e := Real.fourierChar) (μ := volume) (L := innerₗ ℝ) (f := bumpC)
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ bumpC_integrable
  exact h

lemma bumpFT_norm_le_one (u : ℝ) : ‖bumpFT u‖ ≤ 1 := by
  have h := Real.norm_fourier_le_integral_norm bumpC u
  have hnorm : ∀ x : ℝ, ‖bumpC x‖ = bumpF x := by
    intro x
    simp [bumpC, abs_of_nonneg (bumpF_nonneg x)]
  have hint : (∫ x : ℝ, ‖bumpC x‖) = 1 := by
    calc
      (∫ x : ℝ, ‖bumpC x‖) = ∫ x : ℝ, bumpF x := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hnorm
      _ = 1 := integral_bumpF
  rwa [hint] at h

lemma bumpC_iteratedDeriv_integrable (k : ℕ) (hk : k ≤ 2) : Integrable (iteratedDeriv k bumpC) := by
  interval_cases k
  · simpa [iteratedDeriv_zero] using bumpC_integrable
  · have hc : Continuous (iteratedDeriv 1 bumpC) := bumpC_contDiff.continuous_iteratedDeriv 1 (by simp)
    have hcs : HasCompactSupport (iteratedDeriv 1 bumpC) := by
      rw [show (1 : ℕ) = 0 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_zero]
      exact bumpC_hasCompactSupport.deriv
    exact hc.integrable_of_hasCompactSupport hcs
  · have hc : Continuous (iteratedDeriv 2 bumpC) := bumpC_contDiff.continuous_iteratedDeriv 2 (by simp)
    have hcs : HasCompactSupport (iteratedDeriv 2 bumpC) := by
      rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ]
      have h1 : iteratedDeriv 1 bumpC = deriv bumpC := by
        rw [show (1 : ℕ) = 0 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_zero]
      rw [h1]
      exact bumpC_hasCompactSupport.deriv.deriv
    exact hc.integrable_of_hasCompactSupport hcs

def bumpFTEnergy : ℝ := (∫ v, ‖bumpC v‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 bumpC v‖

lemma bumpFTEnergy_nonneg : 0 ≤ bumpFTEnergy := by
  unfold bumpFTEnergy
  have h1 : 0 ≤ ∫ v : ℝ, ‖bumpC v‖ := integral_nonneg (fun v => norm_nonneg (bumpC v))
  have h2 : 0 ≤ ∫ v : ℝ, ‖iteratedDeriv 2 bumpC v‖ :=
    integral_nonneg (fun v => norm_nonneg (iteratedDeriv 2 bumpC v))
  exact add_nonneg h1 (mul_nonneg (by positivity) h2)

lemma bumpFT_quadratic_bound (u : ℝ) : (1 + u ^ 2) * ‖bumpFT u‖ ≤ bumpFTEnergy := by
  have hc : ContDiff ℝ 2 bumpC := bumpC_contDiff.of_le (by simp)
  have hder : ∀ k ≤ 2, Integrable (iteratedDeriv k bumpC) := bumpC_iteratedDeriv_integrable
  have h := Real.one_add_sq_mul_norm_fourier_le hc hder u
  simpa [bumpFT, bumpFTEnergy] using h

lemma bumpFT_norm_le_quadratic (u : ℝ) : ‖bumpFT u‖ ≤ bumpFTEnergy / (1 + u ^ 2) := by
  have h := bumpFT_quadratic_bound u
  have hpos : 0 < 1 + u ^ 2 := by positivity
  exact (le_div_iff₀ hpos).2 (by simpa [mul_comm] using h)

lemma bumpFT_integrable : Integrable bumpFT := by
  have hdom : Integrable (fun u : ℝ => bumpFTEnergy / (1 + u ^ 2)) := by
    simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul bumpFTEnergy
  exact hdom.mono' bumpFT_continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall bumpFT_norm_le_quadratic)

lemma exists_near_zero_bumpFT : ∃ d : ℝ, 0 < d ∧ ∀ u : ℝ, |u| ≤ d → (1 / 2 : ℝ) ≤ (bumpFT u).re := by
  have hcont := bumpFT_continuous.continuousAt (x := 0)
  obtain ⟨d, hd, hball⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
  refine ⟨d / 2, by positivity, ?_⟩
  intro u hu
  have hdu : dist u 0 < d := by
    rw [Real.dist_eq]
    have hub : |u| < d := by linarith [abs_nonneg u]
    simpa using hub
  have hsmall : dist (bumpFT u) (bumpFT 0) < (1 / 2 : ℝ) := hball hdu
  have hn : ‖bumpFT u - 1‖ < (1 / 2 : ℝ) := by
    simpa [dist_eq_norm, bumpFT_zero] using hsmall
  have hre : |(bumpFT u).re - 1| ≤ ‖bumpFT u - 1‖ := by
    simpa using Complex.abs_re_le_norm (bumpFT u - 1)
  have hlt : |(bumpFT u).re - 1| < (1 / 2 : ℝ) := lt_of_le_of_lt hre hn
  linarith [(abs_lt.mp hlt).1]

end
end P312II
