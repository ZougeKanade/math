module
public import P312II.BumpTest
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section
open scoped Classical FourierTransform ComplexConjugate
open MeasureTheory Set
namespace P312II
noncomputable section
set_option maxHeartbeats 800000

def bumpKernel (y u : ℝ) : ℂ :=
  Complex.exp (Complex.ofReal (2 * Real.pi * y * u) * Complex.I) * bumpFT u

lemma real_inner_mul (a b : ℝ) : (inner ℝ a b : ℝ) = a * b := Real.inner_apply a b

lemma bumpKernel_norm (y u : ℝ) : ‖bumpKernel y u‖ = ‖bumpFT u‖ := by
  rw [bumpKernel, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma bumpKernel_continuous (y : ℝ) : Continuous (bumpKernel y) := by
  have hlin : Continuous (fun u : ℝ => Complex.ofReal (2 * Real.pi * y * u) * Complex.I) := by
    fun_prop
  exact (Complex.continuous_exp.comp hlin).mul bumpFT_continuous

lemma bumpKernel_integrable (y : ℝ) : Integrable (bumpKernel y) := by
  refine bumpFT_integrable.norm.mono' (bumpKernel_continuous y).aestronglyMeasurable ?_
  filter_upwards with u
  rw [bumpKernel_norm]

lemma bumpC_eq_integral_bumpKernel (y : ℝ) :
    bumpC y = ∫ u : ℝ, bumpKernel y u := by
  have hinv := congrFun (bumpC_continuous.fourierInv_fourier_eq bumpC_integrable bumpFT_integrable) y
  rw [Real.fourierInv_eq'] at hinv
  rw [← hinv]
  apply integral_congr_ae
  filter_upwards with u
  rw [real_inner_mul]
  simp only [smul_eq_mul]
  unfold bumpKernel bumpFT
  ring_nf

lemma bumpFT_neg (u : ℝ) : bumpFT (-u) = star (bumpFT u) := by
  rw [bumpFT_apply (-u), bumpFT_apply u]
  have hconj := integral_conj (μ := volume) (𝕜 := ℂ)
    (f := fun x : ℝ => Complex.exp (Complex.ofReal (-2 * Real.pi * x * u) * Complex.I) * bumpC x)
  change (∫ x : ℝ, Complex.exp (Complex.ofReal (-2 * Real.pi * x * (-u)) * Complex.I) * bumpC x) =
      starRingEnd ℂ (∫ x : ℝ, Complex.exp (Complex.ofReal (-2 * Real.pi * x * u) * Complex.I) * bumpC x)
  rw [← hconj]
  apply integral_congr_ae
  filter_upwards with x
  change Complex.exp (Complex.ofReal (-2 * Real.pi * x * (-u)) * Complex.I) * bumpC x =
      star (Complex.exp (Complex.ofReal (-2 * Real.pi * x * u) * Complex.I) * bumpC x)
  have hc : star (bumpC x) = bumpC x := by
    simp [bumpC]
  rw [star_mul, hc]
  have hE : Complex.exp (Complex.ofReal (-2 * Real.pi * x * (-u)) * Complex.I) =
      star (Complex.exp (Complex.ofReal (-2 * Real.pi * x * u) * Complex.I)) := by
    change _ = starRingEnd ℂ (Complex.exp _)
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [hE]
  ring

lemma bumpKernel_neg_re (y u : ℝ) : (bumpKernel y (-u)).re = (bumpKernel y u).re := by
  have h : bumpKernel y (-u) = star (bumpKernel y u) := by
    unfold bumpKernel
    rw [bumpFT_neg u, star_mul]
    have hstar : star (Complex.exp (Complex.ofReal (2 * Real.pi * y * u) * Complex.I)) =
        Complex.exp (Complex.ofReal (2 * Real.pi * y * (-u)) * Complex.I) := by
      change starRingEnd ℂ (Complex.exp _) = _
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [hstar]
    ring
  rw [h]
  simp [Complex.conj_re]

lemma bumpF_eq_two_Ioi_re (y : ℝ) :
    bumpF y = 2 * ∫ u in Ioi (0 : ℝ), (bumpKernel y u).re := by
  have hreal : bumpF y = ∫ u : ℝ, (bumpKernel y u).re := by
    have h := integral_re (μ := volume) (bumpKernel_integrable y)
    rw [← bumpC_eq_integral_bumpKernel] at h
    simpa [bumpC] using h.symm
  have hsymm : (∫ u in Iic (0 : ℝ), (bumpKernel y u).re) =
      ∫ u in Ioi (0 : ℝ), (bumpKernel y u).re := by
    calc
      (∫ u in Iic (0 : ℝ), (bumpKernel y u).re)
          = ∫ u in Iic (0 : ℝ), (bumpKernel y (-u)).re := by
              apply integral_congr_ae
              filter_upwards with u
              rw [bumpKernel_neg_re]
      _ = ∫ u in Ioi (0 : ℝ), (bumpKernel y u).re := by
              simpa using integral_comp_neg_Iic (c := (0 : ℝ)) (fun u : ℝ => (bumpKernel y u).re)
  have hsum : (∫ u in Ioi (0 : ℝ), (bumpKernel y u).re) +
      (∫ u in Iic (0 : ℝ), (bumpKernel y u).re) = ∫ u : ℝ, (bumpKernel y u).re := by
    have h := integral_add_compl (μ := volume) (s := Ioi (0 : ℝ)) (f := fun u : ℝ => (bumpKernel y u).re)
      measurableSet_Ioi (bumpKernel_integrable y).re
    simpa [Set.compl_Ioi] using h
  rw [hsymm] at hsum
  linarith [hreal, hsum]

end
end P312II