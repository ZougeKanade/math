module
public import P312II.SampleFourierIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section
open scoped BigOperators Classical
open MeasureTheory
open Set
namespace P312II
noncomputable section
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

lemma normSq_osc_neg (h : ℕ) (x : ℝ) :
    Complex.normSq (osc h (-x)) = Complex.normSq (osc h x) := by
  rw [norm_sq_osc_eq_average, norm_sq_osc_eq_average]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  rw [show 2 * Real.pi * (-x) * ((j : ℝ) - (k : ℝ)) =
      -(2 * Real.pi * x * ((j : ℝ) - (k : ℝ))) by ring, Real.cos_neg]

lemma sampleFS_neg (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (S : Fin m ↪ PCols P) (t : ℝ) :
    sampleFS P x T m J S (-t) = sampleFS P x T m J S t := by
  simp only [sampleFS, sampleBase, sampleExtra]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    rw [show (-t) / (2 * Real.pi * (p.val : ℝ)) =
        -(t / (2 * Real.pi * (p.val : ℝ))) by ring, normSq_osc_neg]
  · apply Finset.prod_congr rfl
    intro i hi
    rw [show (-t) / (2 * Real.pi * ((S i).val : ℝ)) =
        -(t / (2 * Real.pi * ((S i).val : ℝ))) by ring, normSq_osc_neg]

def sampleWeight (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (S : Fin m ↪ PCols P) (t : ℝ) : ℝ :=
  sampleFS P x T m J S (2 * Real.pi * t) *
    (Complex.exp (Complex.ofReal (2 * Real.pi * t *
        sampleDelta P T m (embRange P S)) * Complex.I) *
      bumpFT (Real.exp (-x) * t)).re

@[fun_prop] lemma continuous_osc (h : ℕ) : Continuous (fun x : ℝ => osc h x) := by
  simp only [osc_apply]
  fun_prop

lemma continuous_sampleFS (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (S : Fin m ↪ PCols P) : Continuous (fun t : ℝ => sampleFS P x T m J S t) := by
  simp only [sampleFS, sampleBase, sampleExtra]
  fun_prop

lemma samplePhase_integrable (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (S : Fin m ↪ PCols P) :
    Integrable (fun t : ℝ =>
      Complex.exp (Complex.ofReal (2 * Real.pi * t *
          sampleDelta P T m (embRange P S)) * Complex.I) *
        bumpFT (Real.exp (-x) * t)) := by
  have h := integrable_exp_mul_scaled_bumpFT x
    (2 * Real.pi * sampleDelta P T m (embRange P S))
  refine h.congr ?_
  filter_upwards with t
  congr 2
  ring

lemma sampleWeight_integrable (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (S : Fin m ↪ PCols P) : Integrable (sampleWeight P x T m J S) := by
  have hre : Integrable (fun t : ℝ =>
      (Complex.exp (Complex.ofReal (2 * Real.pi * t *
          sampleDelta P T m (embRange P S)) * Complex.I) *
        bumpFT (Real.exp (-x) * t)).re) := (samplePhase_integrable P x T m J S).re
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => sampleFS P x T m J S (2 * Real.pi * t)) volume := by
    have harg : Continuous (fun t : ℝ => 2 * Real.pi * t) := by fun_prop
    exact ((continuous_sampleFS P x T m J S).comp harg).aestronglyMeasurable
  have hbound : ∀ᵐ t : ℝ,
      ‖sampleFS P x T m J S (2 * Real.pi * t)‖ ≤ (1 : ℝ) := by
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (sampleFS_nonneg P x T m J S _)]
    exact sampleFS_le_one P x T m J S _
  exact hre.bdd_mul hmeas hbound

lemma exp_imag_neg_star (θ : ℝ) :
    Complex.exp (Complex.ofReal (-θ) * Complex.I) =
      star (Complex.exp (Complex.ofReal θ * Complex.I)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp

lemma sampleWeight_neg (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (S : Fin m ↪ PCols P) (t : ℝ) :
    sampleWeight P x T m J S (-t) = sampleWeight P x T m J S t := by
  unfold sampleWeight
  rw [show 2 * Real.pi * (-t) = -(2 * Real.pi * t) by ring, sampleFS_neg]
  set D : ℝ := sampleDelta P T m (embRange P S)
  set u : ℝ := Real.exp (-x) * t
  have harg : Real.exp (-x) * (-t) = -u := by
    simp only [u]
    ring
  have hstar : Complex.exp (Complex.ofReal (-(2 * Real.pi * t) * D) * Complex.I) *
        bumpFT (Real.exp (-x) * (-t)) =
      star (Complex.exp (Complex.ofReal (2 * Real.pi * t * D) * Complex.I) *
        bumpFT (Real.exp (-x) * t)) := by
    rw [harg, bumpFT_neg, star_mul]
    have hexp := exp_imag_neg_star (2 * Real.pi * t * D)
    have harg2 : -(2 * Real.pi * t) * D = -(2 * Real.pi * t * D) := by ring
    rw [harg2, hexp]
    ring
  have hre : (Complex.exp (Complex.ofReal (-(2 * Real.pi * t) * D) * Complex.I) *
        bumpFT (Real.exp (-x) * (-t))).re =
      (Complex.exp (Complex.ofReal (2 * Real.pi * t * D) * Complex.I) *
        bumpFT (Real.exp (-x) * t)).re := by
    rw [hstar]
    simp
  rw [hre]

lemma integral_Ioi_zero_of_even_of_integral_zero {f : ℝ → ℝ}
    (hint : Integrable f) (heven : ∀ t : ℝ, f (-t) = f t)
    (htot : (∫ t : ℝ, f t) = 0) :
    (∫ t in Ioi (0 : ℝ), f t) = 0 := by
  have hneg : (∫ t in Iic (0 : ℝ), f t) = ∫ t in Ioi (0 : ℝ), f t := by
    have hc := integral_comp_neg_Iic (c := (0 : ℝ)) (f := f)
    rw [neg_zero] at hc
    calc
      (∫ t in Iic (0 : ℝ), f t) = ∫ t in Iic (0 : ℝ), f (-t) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro t ht
        exact (heven t).symm
      _ = ∫ t in Ioi (0 : ℝ), f t := hc
  have hsplit : (∫ t in Iic (0 : ℝ), f t) + (∫ t in Ioi (0 : ℝ), f t) =
      ∫ t : ℝ, f t := by
    simpa using intervalIntegral.integral_Iic_add_Ioi (f := f) (b := (0 : ℝ))
      hint.integrableOn hint.integrableOn
  rw [hneg, htot] at hsplit
  linarith

lemma sample_weight_sum_integral_Ioi_zero (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (hP : ∀ p ∈ P, 0 < p)
    (hzero : ∀ (S : Fin m ↪ PCols P) (ω : SampleDom P x T m J),
      bumpF (Real.exp x * (sampleX P x T m J S ω - 1)) = 0) :
    (∫ t in Ioi (0 : ℝ), ∑ S : Fin m ↪ PCols P,
      sampleWeight P x T m J S t) = 0 := by
  have hint : Integrable (fun t : ℝ => ∑ S : Fin m ↪ PCols P,
      sampleWeight P x T m J S t) := by
    exact integrable_finsetSum Finset.univ
      (fun S _ => sampleWeight_integrable P x T m J S)
  have htotal : (∫ t : ℝ, ∑ S : Fin m ↪ PCols P,
      sampleWeight P x T m J S t) = 0 := by
    simpa [sampleWeight] using sample_fourier_integral_zero P x T m J hP hzero
  have heven : ∀ t : ℝ,
      (∑ S : Fin m ↪ PCols P, sampleWeight P x T m J S (-t)) =
        ∑ S : Fin m ↪ PCols P, sampleWeight P x T m J S t := by
    intro t
    apply Finset.sum_congr rfl
    intro S hS
    exact sampleWeight_neg P x T m J S t
  exact integral_Ioi_zero_of_even_of_integral_zero hint heven htotal

end
end P312II