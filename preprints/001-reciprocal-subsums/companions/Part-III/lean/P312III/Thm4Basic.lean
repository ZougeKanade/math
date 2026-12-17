import P312III.Statements
import P312III.Theorem4Consequence

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

@[expose] public section

namespace P312III

open Finset

noncomputable section

/-- The product `V_x(S)` is always positive. -/
lemma V_pos (x : ℝ) (S : Finset ℕ) : 0 < V x S := by
  classical
  unfold V
  exact Finset.prod_pos fun p hp => Nat.succ_pos _

/-- The product `V_x(S)` is monotone under inclusion. -/
lemma V_mono {x : ℝ} {S T : Finset ℕ} (h : S ⊆ T) : V x S ≤ V x T := by
  classical
  unfold V
  exact Finset.prod_le_prod_of_subset_of_one_le h
    (fun p hp hpS => Nat.succ_le_succ (Nat.zero_le (H x p)))

/-- The logarithm of `V_x(S)` is the sum of the logarithms of `H_p + 1`. -/
lemma log_V_eq_sum (x : ℝ) (S : Finset ℕ) :
    Real.log (V x S : ℝ) =
      ∑ p ∈ S, Real.log ((H x p + 1 : ℕ) : ℝ) := by
  classical
  unfold V
  rw [Nat.cast_prod]
  rw [Real.log_prod]
  intro p hp
  exact_mod_cast (Nat.succ_ne_zero (H x p) : H x p + 1 ≠ 0)

/-- For any list whose full product reaches `e^x`, a first crossing prefix exists. -/
lemma exists_firstStop {x : ℝ} {l : List ℕ}
    (h : Real.exp x ≤ (V x l.toFinset : ℝ)) :
    ∃ k : ℕ, FirstStop x l k := by
  classical
  let p : ℕ → Prop := fun k =>
    k ≤ l.length ∧ Real.exp x ≤ (V x (l.take k).toFinset : ℝ)
  have hex : ∃ k, p k := ⟨l.length, le_refl _, by simpa using h⟩
  let k := Nat.find hex
  have hk : p k := Nat.find_spec hex
  refine ⟨k, hk.1, ?_, hk.2⟩
  intro j hj
  have hnot : ¬ p j := Nat.find_min hex hj
  have hjle : j ≤ l.length := le_trans (le_of_lt hj) hk.1
  have hnotle : ¬ Real.exp x ≤ (V x (l.take j).toFinset : ℝ) :=
    fun hh => hnot ⟨hjle, hh⟩
  exact lt_of_not_ge hnotle

/-- A stopping index cannot exceed any prefix already reaching `e^x`. -/
lemma firstStop_le_of_prefix {x : ℝ} {l : List ℕ} {k n : ℕ}
    (hk : FirstStop x l k)
    (hn : Real.exp x ≤ (V x (l.take n).toFinset : ℝ)) : k ≤ n := by
  by_contra h
  have hnk : n < k := Nat.lt_of_not_ge h
  have hlt := hk.2.1 n hnk
  exact not_le_of_gt hlt hn

/-- A stopping prefix is a subset of the full support and has bounded size at the
first valid index. -/
lemma firstStop_prefix_subset {x : ℝ} {l : List ℕ} {k : ℕ}
    (hk : FirstStop x l k) : (l.take k).toFinset ⊆ l.toFinset := by
  intro p hp
  rw [List.mem_toFinset] at hp ⊢
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hp
  rw [List.mem_iff_getElem]
  rw [List.length_take] at hi
  refine ⟨i, lt_of_lt_of_le hi (min_le_right _ _), ?_⟩
  rw [← hget, List.getElem_take]

end

end P312III
