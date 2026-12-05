module

public import P312.ScalesDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace P312

private theorem cubic_exp {K z : ℝ} (hz : 0 ≤ z) (hk : 6*K ≤ z) :
    K*z^2 ≤ Real.exp z := by
  have he := Real.pow_div_factorial_le_exp z hz 3
  norm_num [Nat.factorial] at he
  nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg z)]

theorem prime_range_large (K : ℝ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ h P : ℝ, PrimeRange x h P →
      1 ≤ x ∧ 1 ≤ Real.log x ∧ K ≤ h ∧ x ≤ h^2 ∧ K*h ≤ x ∧
      K*x ≤ P ∧ Real.exp (x/h) ≤ P := by
  let M := max K 1
  have hM : 1 ≤ M := le_max_right _ _
  have hK : K ≤ M := le_max_left _ _
  refine ⟨max (Real.exp (6*M)) ((6*M)^2), ?_⟩
  intro x hx h P hr
  obtain ⟨he,hx2⟩ := max_le_iff.mp hx
  have hx0 := (Real.exp_pos _).trans_le he
  have hx1 : 1 ≤ x := by nlinarith
  have hl : 6*M ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos _) he
  have hl0 : 0 < Real.log x := by linarith
  have hs := Real.sq_sqrt hx0.le
  have hs0 := Real.sqrt_pos_of_pos hx0
  have hsm : 6*M ≤ Real.sqrt x := by nlinarith
  refine ⟨hx1, by linarith, ?_⟩
  rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hxL : M * Real.log x ^ 2 ≤ x := by
      simpa [Real.exp_log hx0] using cubic_exp hl0.le hl
    have hh : M*x ≤ scale x := by
      unfold scale
      rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hxL hx0.le]
    have hxx : x ≤ scale x := by nlinarith
    have hk : K ≤ x / Real.log x := by
      apply (le_div_iff₀ hl0).mpr
      nlinarith [mul_le_mul_of_nonneg_left (show Real.log x ≤ Real.log x ^ 2 by nlinarith)
        (show 0 ≤ M by linarith)]
    refine ⟨hk,hxx,?_,by nlinarith,?_⟩
    · rw [← mul_div_assoc, div_le_iff₀ hl0]
      nlinarith
    · rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hx0.ne', Real.exp_log hx0]
      exact hxx
  · refine ⟨by linarith,hs.symm.le,by nlinarith,?_,?_⟩
    · have h := cubic_exp hs0.le (show 6*K ≤ Real.sqrt x by linarith)
      rwa [hs] at h
    · rw [show x / Real.sqrt x = Real.sqrt x from (div_eq_iff hs0.ne').mpr (by nlinarith)]

end P312
