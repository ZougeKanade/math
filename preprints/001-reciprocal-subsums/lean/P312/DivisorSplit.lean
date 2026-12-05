module

public import P312.DivisorDef
import Mathlib.Algebra.Order.BigOperators.Group.List

@[expose] public section

open Finset

namespace P312

/-- Remove the first k factors, keeping their multiplicities. If at least
twice as many remain, their product dominates the square of the removed part. -/
theorem split_factors {u n k : ℕ} (hn : Rough u n) (hk : 3*k < n.primeFactorsList.length) :
    ∃ r d : ℕ, r*d = n ∧ Rough u r ∧ r.primeFactorsList.length = k ∧
      u^k ≤ r ∧ r^2 ≤ d := by
  let l := n.primeFactorsList
  let A := l.take k
  let B := l.drop k
  have hl : A ++ B = l := List.take_append_drop _ _
  have ha : A.length = k := by
    unfold A l
    rw [List.length_take, min_eq_left (by omega)]
  have hb : 2*k < B.length := by unfold B l; rw [List.length_drop]; omega
  have hp : A.prod * B.prod = n := by
    rw [← List.prod_append, hl]
    exact Nat.prod_primeFactorsList hn.1.ne'
  have hm : ∀ p ∈ A, p ∈ n.primeFactorsList := by
    intro p h
    change p ∈ l
    rw [← hl]
    exact List.mem_append_left _ h
  have hs : (A ++ B).Pairwise (· ≤ ·) := hl.symm ▸ (Nat.primeFactorsList_sorted n).pairwise
  have hb' : B.toFinset.Nonempty := by
    have : B ≠ [] := by intro h; rw [h, List.length_nil] at hb; omega
    simpa using this
  let p := B.toFinset.min' hb'
  have hpm : p ∈ B := List.mem_toFinset.mp (min'_mem _ _)
  have hpl : p ∈ n.primeFactorsList := by
    change p ∈ l
    rw [← hl]
    exact List.mem_append_right _ hpm
  have hp1 : 1 ≤ p := Nat.pos_of_mem_primeFactorsList hpl
  have hu : A.prod ≤ p^k := by
    rw [← ha]
    exact List.prod_le_pow_length A p
      (fun q hq => (List.pairwise_append.mp hs).2.2 q hq p hpm)
  have hd : p^B.length ≤ B.prod :=
    List.pow_length_le_prod B p (fun q hq => min'_le _ _ (List.mem_toFinset.mpr hq))
  refine ⟨A.prod, B.prod, hp, hn.dvd ⟨B.prod, hp.symm⟩, ?_, ?_, ?_⟩
  · exact (Nat.primeFactorsList_unique (l := A) rfl
      (fun q hq => Nat.prime_of_mem_primeFactorsList (hm q hq))).length_eq.symm.trans ha
  · rw [← ha]
    exact List.pow_length_le_prod A u (fun q hq =>
      (hn.2 q (Nat.prime_of_mem_primeFactorsList (hm q hq))
        (Nat.dvd_of_mem_primeFactorsList (hm q hq))).le)
  · apply (Nat.pow_le_pow_left hu 2).trans
    rw [← pow_mul, mul_comm k 2]
    exact (pow_le_pow_right₀ hp1 hb.le).trans hd

lemma divisor_fibers (F : Finset ℕ) (f : ℕ → ℕ) {M : ℝ}
    (hf : ∀ q ∈ F.image f, ((F.filter (fun n => f n = q)).card : ℝ) ≤ M) :
    (F.card : ℝ) ≤ (F.image f).card * M := by
  rw [card_eq_sum_card_image f F, Nat.cast_sum]
  simpa using sum_le_sum hf

lemma divisor_interval_card (Q : Finset ℕ) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ q ∈ Q, a ≤ q ∧ (q : ℝ) ≤ b) :
    (Q.card : ℝ) ≤ b-a+1 := by
  rcases Q.eq_empty_or_nonempty with rfl | hQ
  · simp only [card_empty, Nat.cast_zero]; linarith
  have hs : Q ⊆ Icc (Q.min' hQ) (Q.max' hQ) := fun q hq =>
    mem_Icc.mpr ⟨min'_le _ _ hq, le_max' _ _ hq⟩
  have he := card_le_card hs
  rw [Nat.card_Icc] at he
  have hl := min'_le Q _ (max'_mem Q hQ)
  have hc : Q.card + Q.min' hQ ≤ Q.max' hQ + 1 := by omega
  have hc' : (Q.card : ℝ) + Q.min' hQ ≤ Q.max' hQ + 1 := by exact_mod_cast hc
  linarith [(h _ (min'_mem Q hQ)).1, (h _ (max'_mem Q hQ)).2]

lemma divisor_unique {a b : ℝ} {d q t : ℕ} (hd : b-a < d)
    (hq : a ≤ q ∧ (q : ℝ) ≤ b ∧ d ∣ q) (ht : a ≤ t ∧ (t : ℝ) ≤ b ∧ d ∣ t) :
    q = t := by
  have aux : ∀ j k : ℕ, a ≤ j → (k : ℝ) ≤ b → d ∣ j → d ∣ k → k ≤ j := by
    intro j k hj hk hjd hkd
    by_contra! h
    have hp := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hkd hjd)
    have hp' : (d : ℝ) + j ≤ k := by exact_mod_cast (show d+j ≤ k by omega)
    linarith
  exact le_antisymm (aux t q ht.1 hq.2.1 ht.2.2 hq.2.2)
    (aux q t hq.1 ht.2.1 hq.2.2 ht.2.2)

end P312
