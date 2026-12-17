module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Piecewise

@[expose] public section
open scoped Classical
namespace P312II
noncomputable section

def testF (x : ℝ) : ℝ :=
  if x ∈ Set.Ioo (-1 : ℝ) 0 then 1 - Real.cos (2 * Real.pi * x) else 0

lemma testF_of_mem {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 0) :
    testF x = 1 - Real.cos (2 * Real.pi * x) := by
  simp [testF, hx]

lemma testF_of_not_mem {x : ℝ} (hx : x ∉ Set.Ioo (-1 : ℝ) 0) : testF x = 0 := by
  simp [testF, hx]

lemma testF_nonneg (x : ℝ) : 0 ≤ testF x := by
  unfold testF
  split_ifs with hx
  · have hc : Real.cos (2 * Real.pi * x) ≤ 1 := Real.cos_le_one _
    linarith
  · norm_num

lemma testF_le_two (x : ℝ) : testF x ≤ 2 := by
  unfold testF
  split_ifs with hx
  · have hc : -1 ≤ Real.cos (2 * Real.pi * x) := Real.neg_one_le_cos _
    linarith
  · norm_num

lemma testF_eq_zero_of_nonneg {x : ℝ} (hx : 0 ≤ x) : testF x = 0 := by
  apply testF_of_not_mem
  intro h
  exact absurd h.2 (not_lt.mpr hx)

lemma testF_eq_zero_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : testF x = 0 := by
  apply testF_of_not_mem
  intro h
  exact absurd h.1 (not_lt.mpr hx)

lemma testF_continuous : Continuous testF := by
  classical
  have hb : ∀ x ∈ frontier {x : ℝ | x ∈ Set.Ioo (-1 : ℝ) 0},
      1 - Real.cos (2 * Real.pi * x) = (0 : ℝ) := by
    intro x hx
    have hs : {x : ℝ | x ∈ Set.Ioo (-1 : ℝ) 0} = Set.Ioo (-1 : ℝ) 0 := by
      ext y
      simp
    rw [hs, frontier_Ioo (by norm_num : (-1 : ℝ) < 0)] at hx
    rcases hx with hx | hx
    · have hxe : x = -1 := by simpa using hx
      subst x
      rw [show 2 * Real.pi * (-1 : ℝ) = -(2 * Real.pi) by ring, Real.cos_neg, Real.cos_two_pi]
      norm_num
    · have hxe : x = 0 := by simpa using hx
      subst x
      simp [Real.cos_zero]
  unfold testF
  apply continuous_if (p := fun x : ℝ => x ∈ Set.Ioo (-1 : ℝ) 0)
    (f := fun x : ℝ => 1 - Real.cos (2 * Real.pi * x)) (g := fun _ : ℝ => (0 : ℝ)) hb _ _
  · fun_prop
  · exact continuous_const.continuousOn

end
end P312II