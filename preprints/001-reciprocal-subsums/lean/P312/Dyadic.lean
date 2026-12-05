module

public import P312.GroupDef

public section
namespace P312.Composite
open Finset

theorem dyadic_sum (A : Finset ℕ) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ j ∈ A, (2:ℝ)^j ≤ t) : (∑ j ∈ A, (2:ℝ)^j) ≤ 2*t := by
  induction A using Finset.strongInductionOn generalizing t with
  | _ A ih =>
    by_cases ha : A.Nonempty
    · let m := A.max' ha
      have hm : m ∈ A := A.max'_mem ha
      have hu := ih _ (erase_ssubset hm) (show 0 ≤ (2:ℝ)^m/2 by positivity) (by
        intro j hj
        obtain ⟨hne,hj'⟩ := mem_erase.mp hj
        have hjm : j + 1 ≤ m := lt_of_le_of_ne (A.le_max' j hj') hne
        rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) hjm)
      rw [← add_sum_erase _ _ hm]
      linarith [h m hm]
    · rw [not_nonempty_iff_eq_empty.mp ha,sum_empty]
      positivity

theorem dyadic_inv_sum (A : Finset ℕ) {t : ℝ} (ht : 0 < t)
    (h : ∀ j ∈ A, t ≤ (2:ℝ)^j) : (∑ j ∈ A, ((2:ℝ)^j)⁻¹) ≤ 2/t := by
  induction A using Finset.strongInductionOn generalizing t with
  | _ A ih =>
    by_cases ha : A.Nonempty
    · let m := A.min' ha
      have hm : m ∈ A := A.min'_mem ha
      have hu := ih _ (erase_ssubset hm) (show 0 < 2*t by positivity) (by
        intro j hj
        obtain ⟨hne,hj'⟩ := mem_erase.mp hj
        have hmj : m + 1 ≤ j := lt_of_le_of_ne (A.min'_le j hj') (Ne.symm hne)
        calc
          2*t ≤ (2:ℝ) * 2^m := mul_le_mul_of_nonneg_left (h m hm) (by norm_num)
          _ ≤ (2:ℝ)^j := by rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) hmj)
      have he : ((2:ℝ)^m)⁻¹ ≤ t⁻¹ := inv_anti₀ ht (h m hm)
      rw [← add_sum_erase _ _ hm]
      exact (add_le_add he hu).trans_eq (by field_simp; ring)
    · rw [not_nonempty_iff_eq_empty.mp ha,sum_empty]
      positivity

end P312.Composite
