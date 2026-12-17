module
public import P312II.TestFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Order.Interval.Set.UnorderedInterval

@[expose] public section
open scoped Classical
open MeasureTheory intervalIntegral
namespace P312II
noncomputable section

lemma testF_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => y - Real.sin (2 * Real.pi * y) / (2 * Real.pi))
      (1 - Real.cos (2 * Real.pi * x)) x := by
  have hlin : HasDerivAt (fun y : ℝ => 2 * Real.pi * y) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id' x).const_mul (2 * Real.pi)
  have hsin : HasDerivAt (fun y : ℝ => Real.sin (2 * Real.pi * y))
      (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) x :=
    (Real.hasDerivAt_sin (2 * Real.pi * x)).comp x hlin
  have hdiv : HasDerivAt (fun y : ℝ => Real.sin (2 * Real.pi * y) / (2 * Real.pi))
      ((Real.cos (2 * Real.pi * x) * (2 * Real.pi)) / (2 * Real.pi)) x :=
    hsin.div_const (2 * Real.pi)
  have hc : 1 - (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) / (2 * Real.pi) =
      1 - Real.cos (2 * Real.pi * x) := by
    congr 1
    field_simp
  have hF : HasDerivAt (fun y : ℝ => y - Real.sin (2 * Real.pi * y) / (2 * Real.pi))
      (1 - (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) / (2 * Real.pi)) x :=
    (hasDerivAt_id' x).sub hdiv
  exact hF.congr_deriv hc

lemma testF_eq_cos_on_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 0) :
    testF x = 1 - Real.cos (2 * Real.pi * x) := by
  by_cases hneg : x = -1
  · subst x
    rw [testF_of_not_mem]
    · rw [show 2 * Real.pi * (-1 : ℝ) = -(2 * Real.pi) by ring, Real.cos_neg,
        Real.cos_two_pi]
      norm_num
    · intro h
      exact absurd h.1 (lt_irrefl (-1 : ℝ))
  · by_cases hzero : x = 0
    · subst x
      rw [testF_of_not_mem]
      · simp [Real.cos_zero]
      · intro h
        exact absurd h.2 (lt_irrefl (0 : ℝ))
    · apply testF_of_mem
      have hx' : -1 ≤ x ∧ x ≤ 0 := by simpa using hx
      exact ⟨lt_of_le_of_ne hx'.1 (Ne.symm hneg), lt_of_le_of_ne hx'.2 hzero⟩

lemma intervalIntegral_testF_eq :
    (∫ x in (-1 : ℝ)..0, testF x) = ∫ x in (-1 : ℝ)..0, (1 - Real.cos (2 * Real.pi * x)) := by
  apply intervalIntegral.integral_congr
  intro x hx
  have hI : Set.uIcc (-1 : ℝ) 0 = Set.Icc (-1 : ℝ) 0 := Set.uIcc_of_le (by norm_num)
  rw [hI] at hx
  exact testF_eq_cos_on_Icc hx

lemma integral_one_sub_cos :
    (∫ x in (-1 : ℝ)..0, (1 - Real.cos (2 * Real.pi * x))) = 1 := by
  let F : ℝ → ℝ := fun y => y - Real.sin (2 * Real.pi * y) / (2 * Real.pi)
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 0, HasDerivAt F (1 - Real.cos (2 * Real.pi * x)) x :=
    fun x _ => testF_hasDerivAt x
  have hint : IntervalIntegrable (fun x : ℝ => 1 - Real.cos (2 * Real.pi * x)) volume (-1) 0 :=
    (by fun_prop : Continuous fun x : ℝ => 1 - Real.cos (2 * Real.pi * x)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h0 : F 0 = 0 := by simp [F]
  have hm1 : F (-1) = -1 := by
    simp [F, show 2 * Real.pi * (-1 : ℝ) = -(2 * Real.pi) by ring, Real.sin_neg, Real.sin_two_pi]
  rw [h0, hm1]
  norm_num

lemma integral_testF : (∫ x : ℝ, testF x) = 1 := by
  have hsupp : ∀ x, x ∉ Set.Ioc (-1 : ℝ) 0 → testF x = 0 := by
    intro x hx
    apply testF_of_not_mem
    intro hxx
    exact hx ⟨hxx.1, hxx.2.le⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-1 : ℝ) 0) hsupp]
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
  rw [intervalIntegral_testF_eq, integral_one_sub_cos]

end
end P312II