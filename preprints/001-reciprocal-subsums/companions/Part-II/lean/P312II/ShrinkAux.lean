module

public import P312II.RankUnion
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Numeric and elementary counting auxiliaries for the parity-shrink step. -/

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option linter.style.haveILetI false

def shrinkE (r h : ℕ) : ℕ := 40 * (r + h) / r

lemma shrinkE_bound {r h : ℕ} (hr : 4 ≤ r) :
    (1 : ℝ) + 12 * (h : ℝ) / (r : ℝ) ≤ (shrinkE r h : ℝ) := by
  have hr0 : 0 < r := by omega
  have hmod := Nat.mod_lt (40 * (r + h)) hr0
  have hdecomp := Nat.div_add_mod (40 * (r + h)) r
  have hdecompR : (shrinkE r h : ℝ) * (r : ℝ) +
      ((40 * (r + h) % r : ℕ) : ℝ) = 40 * ((r : ℝ) + (h : ℝ)) := by
    dsimp only [shrinkE]
    have hc := congrArg (fun n : ℕ => (n : ℝ)) hdecomp
    push_cast at hc
    rw [← hc]
    ring
  have hmodle : ((40 * (r + h) % r : ℕ) : ℝ) ≤ (r : ℝ) - 1 := by
    have hmemNat : 40 * (r + h) % r ≤ r - 1 := by omega
    have hsubcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      have hr1 : (1 : ℕ) ≤ r := by omega
      rw [Nat.cast_sub hr1]
      norm_num
    rw [← hsubcast]
    exact_mod_cast hmemNat
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr0
  have hmul : (1 + 12 * (h : ℝ) / (r : ℝ)) * (r : ℝ) = (r : ℝ) + 12 * (h : ℝ) := by
    field_simp
  have hkey : (1 + 12 * (h : ℝ) / (r : ℝ)) * (r : ℝ) ≤ (shrinkE r h : ℝ) * (r : ℝ) := by
    nlinarith
  exact le_of_mul_le_mul_right hkey hrpos

lemma exists_fiber_card_ge {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Nonempty β] (f : α → β) :
    ∃ b : β, Fintype.card α ≤ Fintype.card β *
      (Finset.univ.filter (fun a : α => f a = b)).card := by
  classical
  let w : β → ℕ := fun b => (Finset.univ.filter (fun a : α => f a = b)).card
  obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image (Finset.univ : Finset β) w Finset.univ_nonempty
  refine ⟨b, ?_⟩
  have hsum : ∑ c, w c = Fintype.card α := by
    calc ∑ c : β, w c
        = ∑ c : β, ∑ a : α, (if f a = c then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro c hc
            dsimp only [w]
            rw [Finset.card_filter]
      _ = ∑ a : α, ∑ c : β, (if f a = c then 1 else 0) := Finset.sum_comm
      _ = ∑ a : α, 1 := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [Finset.sum_ite_eq]
            simp
      _ = Fintype.card α := by simp
  have hle : ∑ c, w c ≤ ∑ _c : β, w b := by
    apply Finset.sum_le_sum
    intro c hc
    exact hbmax c (Finset.mem_univ c)
  calc Fintype.card α = ∑ c, w c := hsum.symm
    _ ≤ ∑ _c : β, w b := hle
    _ = Fintype.card β * w b := by simp [w]

end
end P312II
