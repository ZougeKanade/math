module

public import FixedLayers.Domains
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Enforcing the grid inequalities at finite scale

A relative slack in the lower bounds can be removed by a single contraction.
Only the one-coordinate layer then needs an additive correction. Its cost is
uniform over all tests, even the empty projection.
-/

@[expose] public section
noncomputable section
open Finset
namespace FixedLayers

variable {m n K r : ℕ} {η C θ δ : ℝ}

def AlmostGrid (K n : ℕ) (η C θ δ : ℝ) (z : GridWeights) : Prop :=
  |z 1 (fun _ => n) + 1| ≤ δ ∧
  (∀ m, 1 ≤ m → m ≤ K → ∀ k ∈ gridPoints m n,
    (-(1+δ) * gridMass n k ≤ z m k ∧ z m k ≤ C * gridMass n k) ∧
    ((∃ i, point n k i < η) → z m k = 0) ∧
    (∀ σ : Equiv.Perm (Fin m), z m (k ∘ σ) = z m k)) ∧
  ∀ r < K, ∀ f : Vec r → ℝ, TestAt θ f → |gridRow K n z f| ≤ 1 / (2 * n)

def repair (δ : ℝ) (z : GridWeights) : GridWeights :=
  fun m k => if m = 1 then -1 else z m k / (1 + δ)

theorem grid_one_eq (hn : 0 < n) : gridPoints 1 n = {fun _ => n} := by
  ext k
  rw [gridPoints, mem_filter, mem_singleton]
  constructor
  · intro h
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    simpa using h.2
  · rintro rfl
    simp [Fintype.mem_piFinset, Nat.succ_le_of_lt hn]

theorem mass_nonneg (n : ℕ) (k : Counts m) : 0 ≤ gridMass n k := by
  unfold gridMass
  positivity

theorem one_projection_bound {f : Vec r → ℝ} (hf : TestAt θ f) (x : Vec 1) :
    |projects f x| ≤ 1 := by
  let _ : Subsingleton (Fin r ↪ Fin 1) :=
    ⟨fun a b => Function.Embedding.ext (fun _ => Subsingleton.elim _ _)⟩
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := sum_le_sum (s := (univ : Finset (Fin r ↪ Fin 1)))
    (f := fun e : Fin r ↪ Fin 1 => |f (x ∘ e)|) (g := fun _ => (1 : ℝ)) (fun e _ => hf.1 _)
  refine h.trans ?_
  simpa using (show (Fintype.card (Fin r ↪ Fin 1) : ℝ) ≤ 1 by
    exact_mod_cast (Fintype.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (Fin r ↪ Fin 1))))

theorem repaired_row (hK : 0 < K) (hn : 0 < n) (δ : ℝ) (z : GridWeights) (f : Vec r → ℝ) :
    gridRow K n (repair δ z) f = gridRow K n z f / (1+δ) +
      (-1 - z 1 (fun _ => n) / (1+δ)) * projects f (point n (fun _ : Fin 1 => n)) := by
  unfold gridRow
  rw [← sub_eq_iff_eq_add', Finset.sum_div, ← sum_sub_distrib]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hK)]
  · rw [grid_one_eq hn, sum_singleton, sum_singleton]
    simp only [repair, ite_true]
    ring
  · intro j _ hj
    have h : j+1 ≠ 1 := by omega
    rw [Finset.sum_div]
    apply sub_eq_zero.mpr
    apply sum_congr rfl
    intro k _
    simp only [repair, ite_eq_right h]
    ring

theorem repair_grid (hK : 0 < K) (hn : 0 < n) (hη : η ≤ 1) (hC : 0 ≤ C)
    (hδ : 0 ≤ δ) (hsmall : 2*δ ≤ 1 / (2*(n : ℝ))) {z : GridWeights}
    (ha : AlmostGrid K n η C θ δ z) :
    GridData K n η C θ (1 / (n : ℝ)) (repair δ z) := by
  have hd : 0 < 1+δ := by linarith
  have hd' : 1 ≤ 1+δ := by linarith
  have hn' : 0 < (n : ℝ) := by positivity
  refine ⟨by simp [repair], ?_, ?_⟩
  · intro m hm hmK k hk
    by_cases he : m = 1
    · subst m
      rw [grid_one_eq hn, mem_singleton] at hk
      subst k
      have hm : gridMass n (fun _ : Fin 1 => n) = 1 := by
        simp [gridMass, hn'.ne']
      refine ⟨?_, ?_, fun _ => by simp [repair]⟩
      · rw [hm]
        simp only [repair, ite_true, mul_one]
        exact ⟨le_rfl, by linarith⟩
      · rintro ⟨i,hi⟩
        have hp : point n (fun _ : Fin 1 => n) i = 1 := div_self hn'.ne'
        exact False.elim (hi.not_ge (hp.symm ▸ hη))
    obtain ⟨⟨hl,hu⟩,hz,hs⟩ := ha.2.1 m hm hmK k hk
    simp only [repair, ite_eq_right he]
    refine ⟨⟨(le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr ?_⟩,
      fun h => by rw [hz h, zero_div], fun σ => by rw [hs σ]⟩
    exact hu.trans (le_mul_of_one_le_right (mul_nonneg hC (mass_nonneg n k)) hd')
  · intro r hr f hf
    have hc : |-1 - z 1 (fun _ => n) / (1+δ)| ≤ 2*δ := by
      obtain ⟨hl,hu⟩ := abs_le.mp ha.1
      have hl' : -1 ≤ z 1 (fun _ => n) / (1+δ) := (le_div_iff₀ hd).mpr (by linarith)
      have hu' : z 1 (fun _ => n) / (1+δ) ≤ -1 + 2*δ :=
        (div_le_iff₀ hd).mpr (by nlinarith [sq_nonneg δ])
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [repaired_row hK hn]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hd, abs_mul]
    have h₁ := (div_le_self (abs_nonneg (gridRow K n z f)) hd').trans (ha.2.2 r hr f hf)
    have h₂ := (mul_le_of_le_one_right (abs_nonneg _) (one_projection_bound hf
      (point n (fun _ : Fin 1 => n)))).trans (hc.trans hsmall)
    refine (add_le_add h₁ h₂).trans (le_of_eq ?_)
    field_simp
    <;> ring

end FixedLayers
