module
public import P312II.SampleFourier
public import P312II.FourierIdentity
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section
open scoped BigOperators Classical ComplexConjugate
open MeasureTheory Set
namespace P312II
noncomputable section
set_option maxHeartbeats 800000

lemma bumpC_scaled (x yval : ℝ) :
    bumpC (Real.exp x * yval) =
      (Real.exp (-x) : ℂ) * ∫ t : ℝ,
        Complex.exp (Complex.ofReal (2 * Real.pi * t * yval) * Complex.I) *
          bumpFT (Real.exp (-x) * t) := by
  rw [bumpC_eq_integral_bumpKernel]
  let g : ℝ → ℂ := fun u => bumpKernel (Real.exp x * yval) u
  have hsc := MeasureTheory.Measure.integral_comp_mul_left (g := g) (Real.exp (-x))
  have hsc' : (∫ t : ℝ, g (Real.exp (-x) * t)) =
      (Real.exp x : ℂ) * ∫ u : ℝ, g u := by
    rw [hsc]
    have hpos : (0 : ℝ) < Real.exp x := Real.exp_pos x
    have habs : |(Real.exp (-x))⁻¹| = Real.exp x := by
      rw [abs_of_pos (inv_pos.mpr (Real.exp_pos _)), Real.exp_neg]
      exact inv_inv _
    rw [habs, Complex.real_smul]
  have hEx : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]
    simp
  have hscale : (Real.exp (-x) : ℂ) * (Real.exp x : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_comm (Real.exp (-x)), hEx, Complex.ofReal_one]
  calc
    (∫ u : ℝ, bumpKernel (Real.exp x * yval) u)
        = (Real.exp (-x) : ℂ) * ((Real.exp x : ℂ) * ∫ u : ℝ, g u) := by
          rw [← mul_assoc, hscale, one_mul]
    _ = (Real.exp (-x) : ℂ) * ∫ t : ℝ, g (Real.exp (-x) * t) := by
          rw [← hsc']
    _ = (Real.exp (-x) : ℂ) * ∫ t : ℝ,
          Complex.exp (Complex.ofReal (2 * Real.pi * t * yval) * Complex.I) *
            bumpFT (Real.exp (-x) * t) := by
          congr 1
          apply integral_congr_ae
          filter_upwards with t
          change bumpKernel (Real.exp x * yval) (Real.exp (-x) * t) = _
          unfold bumpKernel
          have harg : 2 * Real.pi * (Real.exp x * yval) * (Real.exp (-x) * t) =
              2 * Real.pi * t * yval := by
            calc
              2 * Real.pi * (Real.exp x * yval) * (Real.exp (-x) * t)
                  = 2 * Real.pi * t * yval * (Real.exp x * Real.exp (-x)) := by ring
              _ = 2 * Real.pi * t * yval := by rw [hEx, mul_one]
          rw [harg]

end
end P312II