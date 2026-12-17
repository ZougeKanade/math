module

public import P312II.RankMono

/-! Subadditivity of the evaluation rank over finite unions. -/

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option linter.style.haveILetI false

lemma Hd_empty (T : TableData) (d : ℕ) : Hd T ∅ d = 0 := by
  have h := Hd_le_card T ∅ d
  simp at h
  exact h

lemma Hd_biUnion_le (T : TableData) {β : Type*} [DecidableEq β]
    (s : Finset β) (f : β → Finset ℕ) (d : ℕ) :
    Hd T (s.biUnion f) d ≤ ∑ b ∈ s, Hd T (f b) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Hd_empty]
  | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (Hd_union_le T _ _ d).trans (add_le_add_right ih _)

end
end P312II
