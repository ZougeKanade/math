module

public import FixedLayers.BernsteinGrid
public import Mathlib.Logic.Equiv.Fintype

/-! # Ordered marks and the multiplicity of a fixed projection -/

@[expose] public section
noncomputable section
open Finset
namespace FixedLayers.Projection

variable {r j m K n : ℕ} {η C θ δ : ℝ} {z : GridWeights}

theorem same_marks (hz : GridData K n η C θ δ z) (hm : 1 ≤ m) (hmK : m ≤ K)
    (e d : Fin r → Fin m) (he : Function.Injective e) (hd : Function.Injective d)
    (f : Vec r → ℝ) :
    (∑ k ∈ gridPoints m n, z m k * f (point n k ∘ e)) =
    ∑ k ∈ gridPoints m n, z m k * f (point n k ∘ d) := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair d e hd he
  refine sum_bij' (fun k _ => k ∘ σ) (fun k _ => k ∘ σ.symm)
    (fun _ hk => Sampling.perm_mem_grid σ hk)
    (fun _ hk => Sampling.perm_mem_grid σ.symm hk) ?_ ?_ ?_
  · intro k _; funext i; simp
  · intro k _; funext i; simp
  · intro k hk
    rw [(hz.2.1 m hm hmK k hk).2.2 σ]
    congr 2
    funext i
    simp [point, hσ]

theorem count_marks (r j : ℕ) :
    (Fintype.card (Fin r ↪ Fin (r+(j+1))) : ℝ) =
      ((r+(j+1)).factorial : ℝ) / (j+1).factorial := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  apply (eq_div_iff (by positivity : ((j+1).factorial : ℝ) ≠ 0)).mpr
  rw [mul_comm]
  exact_mod_cast (show (j+1).factorial * (r+(j+1)).descFactorial r =
    (r+(j+1)).factorial by
      simpa using Nat.factorial_mul_descFactorial (show r ≤ r+(j+1) by omega))

theorem fixed_marks (hz : GridData K n η C θ δ z) (hmK : r+(j+1) ≤ K)
    (f : Vec r → ℝ) :
    (∑ k ∈ gridPoints (r+(j+1)) n, z _ k * projects f (point n k)) =
    (((r+(j+1)).factorial : ℝ) / (j+1).factorial) *
      ∑ k ∈ gridPoints (r+(j+1)) n, z _ k * f (point n k ∘ Fin.castAdd (j+1)) := by
  unfold projects
  simp_rw [mul_sum]
  rw [sum_comm]
  have hi : Function.Injective (Fin.castAdd (j+1) : Fin r → Fin (r+(j+1))) := by
    intro i l h
    exact Fin.ext (congrArg (fun x : Fin (r+(j+1)) => x.val) h)
  simp_rw [fun e : Fin r ↪ Fin (r+(j+1)) =>
    same_marks hz (by omega) hmK e _ e.injective hi f]
  rw [sum_const, card_univ, nsmul_eq_mul, count_marks, mul_sum]

theorem no_free (hn : 0 < n) (hm : m ≤ r) (ht : θ ≤ 1)
    (f : Vec r → ℝ) (hf : ∀ x, θ ≤ ∑ i, x i → f x = 0)
    (k : Counts m) (hk : k ∈ gridPoints m n) : projects f (point n k) = 0 := by
  apply sum_eq_zero
  intro e _
  have h := Fintype.card_le_of_embedding e
  simp only [Fintype.card_fin] at h
  let he := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr
    ⟨e.injective, by simp [le_antisymm h hm]⟩)
  apply hf
  change θ ≤ ∑ i, point n k (he i)
  rw [Equiv.sum_comp he (point n k)]
  unfold point
  rw [← sum_div, ← Nat.cast_sum, (Sampling.mem_gridPoints.mp hk).1,
    div_self (by positivity : (n : ℝ) ≠ 0)]
  exact ht

theorem row (hz : GridData K n η C θ δ z) (hn : 0 < n) (hr : r ≤ K) (ht : θ ≤ 1)
    (f : Vec r → ℝ) (hf : ∀ x, θ ≤ ∑ i, x i → f x = 0) :
    gridRow K n z f =
    ∑ j ∈ range (K-r), (((r+(j+1)).factorial : ℝ) / (j+1).factorial) *
      ∑ k ∈ gridPoints (r+(j+1)) n, z _ k * f (point n k ∘ Fin.castAdd (j+1)) := by
  unfold gridRow
  conv_lhs => arg 1; rw [← Nat.add_sub_of_le hr]
  rw [sum_range_add, sum_eq_zero, zero_add]
  · apply sum_congr rfl
    intro j hj
    rw [Nat.add_assoc]
    exact fixed_marks hz (by have := mem_range.mp hj; omega) f
  · intro j hj
    apply sum_eq_zero
    intro k hk
    rw [no_free hn (mem_range.mp hj) ht f hf k hk, mul_zero]

end FixedLayers.Projection
