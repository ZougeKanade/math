module
public import P312II.SampleIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

@[expose] public section
open scoped BigOperators Classical
open MeasureTheory
namespace P312II
noncomputable section
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

lemma integrable_exp_mul_scaled_bumpFT (x c : ℝ) :
    Integrable (fun t : ℝ =>
      Complex.exp (Complex.ofReal (c * t) * Complex.I) *
        bumpFT (Real.exp (-x) * t)) := by
  have hg : Integrable (fun t : ℝ => bumpFT (Real.exp (-x) * t)) :=
    bumpFT_integrable.comp_mul_left' (ne_of_gt (Real.exp_pos (-x)))
  have hcont : Continuous (fun t : ℝ =>
      Complex.exp (Complex.ofReal (c * t) * Complex.I)) := by
    fun_prop
  have hbound : ∀ᵐ t : ℝ,
      ‖Complex.exp (Complex.ofReal (c * t) * Complex.I)‖ ≤ 1 := by
    filter_upwards with t
    rw [Complex.norm_exp_ofReal_mul_I]
  exact hg.bdd_mul hcont.aestronglyMeasurable hbound

lemma sample_exponential_integral_zero (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (S : Fin m ↪ PCols P) (ω : SampleDom P x T m J)
    (hzero : bumpF (Real.exp x * (sampleX P x T m J S ω - 1)) = 0) :
    Integrable (fun t : ℝ =>
      Complex.exp (Complex.ofReal ((2 * Real.pi * (sampleX P x T m J S ω - 1)) * t) * Complex.I) *
        bumpFT (Real.exp (-x) * t)) ∧
    ∫ t : ℝ,
      Complex.exp (Complex.ofReal ((2 * Real.pi * (sampleX P x T m J S ω - 1)) * t) * Complex.I) *
        bumpFT (Real.exp (-x) * t) = 0 := by
  have hint := integrable_exp_mul_scaled_bumpFT x
    (2 * Real.pi * (sampleX P x T m J S ω - 1))
  have hz : bumpC (Real.exp x * (sampleX P x T m J S ω - 1)) = 0 := by
    rw [bumpC, hzero]
    simp
  have hsc := bumpC_scaled x (sampleX P x T m J S ω - 1)
  rw [hz] at hsc
  have hne : (Real.exp (-x) : ℂ) ≠ 0 := by
    intro h
    exact ne_of_gt (Real.exp_pos (-x)) (Complex.ofReal_inj.mp h)
  have hz0' : (∫ t : ℝ,
      Complex.exp (Complex.ofReal (2 * Real.pi * t * (sampleX P x T m J S ω - 1)) * Complex.I) *
        bumpFT (Real.exp (-x) * t)) = 0 :=
    (mul_eq_zero.mp hsc.symm).resolve_left hne
  have hz0 : (∫ t : ℝ,
      Complex.exp (Complex.ofReal ((2 * Real.pi * (sampleX P x T m J S ω - 1)) * t) * Complex.I) *
        bumpFT (Real.exp (-x) * t)) = 0 := by
    rw [← hz0']
    apply integral_congr_ae
    filter_upwards with t
    congr 2
    ring_nf
  exact ⟨hint, hz0⟩

lemma sample_fourier_integral_zero (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (hP : ∀ p ∈ P, 0 < p)
    (hzero : ∀ (S : Fin m ↪ PCols P) (ω : SampleDom P x T m J),
      bumpF (Real.exp x * (sampleX P x T m J S ω - 1)) = 0) :
    (∫ t : ℝ, (∑ S : Fin m ↪ PCols P,
      sampleFS P x T m J S (2 * Real.pi * t) *
        (Complex.exp (Complex.ofReal (2 * Real.pi * t *
            sampleDelta P T m (embRange P S)) * Complex.I) *
          bumpFT (Real.exp (-x) * t)).re)) = 0 := by
  have hSdata : ∀ S : Fin m ↪ PCols P,
      Integrable (fun t : ℝ =>
        sampleFS P x T m J S (2 * Real.pi * t) *
          (Complex.exp (Complex.ofReal (2 * Real.pi * t *
              sampleDelta P T m (embRange P S)) * Complex.I) *
            bumpFT (Real.exp (-x) * t)).re) ∧
      (∫ t : ℝ,
        sampleFS P x T m J S (2 * Real.pi * t) *
          (Complex.exp (Complex.ofReal (2 * Real.pi * t *
              sampleDelta P T m (embRange P S)) * Complex.I) *
            bumpFT (Real.exp (-x) * t)).re) = 0 := by
    intro S
    let f : SampleDom P x T m J → ℝ → ℂ := fun ω t =>
      Complex.exp (Complex.ofReal ((2 * Real.pi * (sampleX P x T m J S ω - 1)) * t) * Complex.I) *
        bumpFT (Real.exp (-x) * t)
    have hfint : ∀ ω, Integrable (f ω) := by
      intro ω
      simpa only [f] using (sample_exponential_integral_zero P x T m J S ω (hzero S ω)).1
    have hfzero : ∀ ω, (∫ t : ℝ, f ω t) = 0 := by
      intro ω
      simpa only [f] using (sample_exponential_integral_zero P x T m J S ω (hzero S ω)).2
    have hsumInt : Integrable (fun t : ℝ => ∑ ω, f ω t) :=
      integrable_finsetSum Finset.univ (fun ω _ => hfint ω)
    have hsumZero : (∫ t : ℝ, ∑ ω, f ω t) = 0 := by
      rw [integral_finsetSum Finset.univ (fun ω _ => hfint ω)]
      exact Finset.sum_eq_zero (fun ω _ => hfzero ω)
    let Z : ℝ → ℂ := fun t =>
      Complex.exp (Complex.ofReal (2 * Real.pi * t * sampleDelta P T m (embRange P S)) * Complex.I) *
        bumpFT (Real.exp (-x) * t)
    let W : ℝ → ℂ := fun t => (sampleFS P x T m J S (2 * Real.pi * t) : ℂ) * Z t
    have hpt : (fun t : ℝ => ∑ ω, f ω t) =
        fun t : ℝ => (Fintype.card (SampleDom P x T m J) : ℂ) * W t := by
      funext t
      have hs := sum_exp_sampleX_eq P x T m J S (2 * Real.pi * t) hP
      calc
        (∑ ω : SampleDom P x T m J, f ω t)
            = (∑ ω : SampleDom P x T m J,
                Complex.exp (Complex.ofReal (2 * Real.pi * t *
                  (sampleX P x T m J S ω - 1)) * Complex.I)) *
                bumpFT (Real.exp (-x) * t) := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro ω hω
              simp only [f]
              rw [show (2 * Real.pi * (sampleX P x T m J S ω - 1)) * t =
                  2 * Real.pi * t * (sampleX P x T m J S ω - 1) by ring]
        _ = ((Fintype.card (SampleDom P x T m J) : ℂ) *
              (Complex.exp (Complex.ofReal (2 * Real.pi * t *
                sampleDelta P T m (embRange P S)) * Complex.I) *
                (sampleFS P x T m J S (2 * Real.pi * t) : ℂ))) *
              bumpFT (Real.exp (-x) * t) := by rw [hs]
        _ = (Fintype.card (SampleDom P x T m J) : ℂ) * W t := by
              simp only [W, Z]; ring_nf
    have hconstInt : Integrable (fun t : ℝ =>
        (Fintype.card (SampleDom P x T m J) : ℂ) * W t) := by
      rw [← hpt]
      exact hsumInt
    have hconstZero : (∫ t : ℝ, (Fintype.card (SampleDom P x T m J) : ℂ) * W t) = 0 := by
      rw [← hpt]; exact hsumZero
    haveI : Nonempty (SampleDom P x T m J) := inferInstance
    have hcardpos : (0 : ℕ) < Fintype.card (SampleDom P x T m J) :=
      Fintype.card_pos_iff.mpr inferInstance
    have hcardne : (Fintype.card (SampleDom P x T m J) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hcardpos)
    rw [integral_const_mul] at hconstZero
    have hWzero : (∫ t : ℝ, W t) = 0 :=
      (mul_eq_zero.mp hconstZero).resolve_left hcardne
    have hWint : Integrable W := by
      have hscaled := hconstInt.const_mul
        (Fintype.card (SampleDom P x T m J) : ℂ)⁻¹
      refine hscaled.congr ?_
      filter_upwards with t
      simp only [W]
      rw [← mul_assoc, inv_mul_cancel₀ hcardne, one_mul]
    have hreW : (∫ t : ℝ, (W t).re) = 0 := by
      have hri := integral_re (μ := volume) (f := W) hWint
      calc
        (∫ t : ℝ, (W t).re) = (∫ t : ℝ, W t).re := hri
        _ = 0 := by rw [hWzero]; simp
    have hrept : (fun t : ℝ => (W t).re) = fun t : ℝ =>
        sampleFS P x T m J S (2 * Real.pi * t) *
          (Complex.exp (Complex.ofReal (2 * Real.pi * t *
            sampleDelta P T m (embRange P S)) * Complex.I) *
              bumpFT (Real.exp (-x) * t)).re := by
      funext t
      simp only [W, Z, Complex.re_ofReal_mul]
    rw [hrept] at hreW
    have hWreInt : Integrable (fun t : ℝ => (W t).re) := hWint.re
    rw [hrept] at hWreInt
    exact ⟨hWreInt, hreW⟩
  have hintsum : Integrable (fun t : ℝ => ∑ S : Fin m ↪ PCols P,
      sampleFS P x T m J S (2 * Real.pi * t) *
        (Complex.exp (Complex.ofReal (2 * Real.pi * t *
          sampleDelta P T m (embRange P S)) * Complex.I) *
            bumpFT (Real.exp (-x) * t)).re) :=
    integrable_finsetSum Finset.univ (fun S _ => (hSdata S).1)
  rw [integral_finsetSum Finset.univ (fun S _ => (hSdata S).1)]
  exact Finset.sum_eq_zero (fun S _ => (hSdata S).2)

end
end P312II
