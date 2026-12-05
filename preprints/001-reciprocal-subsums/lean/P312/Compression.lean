module

public import P312.Basic
public import Mathlib.Data.Finset.Max

/-!
# Compression of a bad multiset

First remove a feasible submultiset of maximum cardinality. This also removes
every zero. Next combine equal terms, following the compression in §2 of
Korsky (arXiv:2607.04157v2). The induction measure is multiset cardinality.
-/

@[expose] public section

namespace P312

open Multiset

private theorem cmp_add (s t : Multiset ℕ) : mass (s + t) = mass s + mass t := by
  simp [mass]

private theorem cmp_cons (n : ℕ) (s : Multiset ℕ) :
    mass (n ::ₘ s) = (n : ℝ)⁻¹ + mass s := by
  simp [mass]

private theorem cmp_no_one {x : ℝ} {s : Multiset ℕ} (h : Bad x s) : 1 ∉ s := by
  intro hm
  have he : mass ({1} : Multiset ℕ) = 1 := by simp [mass]
  refine h ⟨{1}, singleton_le.mpr hm, ?_, he.le⟩
  rw [he]
  exact sub_lt_self _ (Real.exp_pos _)

/-- Even if some denominators in the block coincide with ones in the remainder,
any witness after the merge lifts to a witness before the merge. -/
private theorem cmp_merge_bad {x : ℝ} {r b : Multiset ℕ} {m : ℕ}
    (h : Bad x (b + r)) (hb : mass b = (m : ℝ)⁻¹) : Bad x (m ::ₘ r) := by
  rintro ⟨u, hu, hlo, hhi⟩
  by_cases hm : m ∈ u
  · obtain ⟨v, rfl⟩ := exists_cons_of_mem hm
    have hv := (cons_le_cons_iff m).mp hu
    have he : mass (b + v) = mass (m ::ₘ v) := by rw [cmp_add, hb, cmp_cons]
    exact h ⟨b + v, Multiset.add_le_add_left hv, he.symm ▸ hlo, he.symm ▸ hhi⟩
  · have hu' := (le_cons_of_notMem hm).mp hu
    exact h ⟨u, hu'.trans (Multiset.le_add_left r b), hlo, hhi⟩

private theorem cmp_block {p m n : ℕ} (hp : 0 < p) (hn : n = p * m) :
    mass (replicate p n) = (m : ℝ)⁻¹ := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  rw [mass, map_replicate, sum_replicate, nsmul_eq_mul, hn, Nat.cast_mul,
    mul_inv, ← mul_assoc, mul_inv_cancel₀ hp', one_mul]

private theorem cmp_normalize {x : ℝ} {s : Multiset ℕ} (h : Bad x s)
    (hb : ∀ n ∈ s, 0 < n ∧ (n : ℝ) < Real.exp x) :
    ∃ t : Multiset ℕ, Bad x t ∧ Stable x t ∧ mass s = mass t := by
  generalize hk : s.card = k
  induction k using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    have htwo : ∀ n ∈ s, 2 ≤ n := by
      intro n hn
      have hn0 := (hb n hn).1
      have hn1 : n ≠ 1 := fun e => cmp_no_one h (e ▸ hn)
      omega
    by_cases hc : ∀ n ∈ s, s.count n < n.minFac
    · exact ⟨s, h, fun n hn => ⟨htwo n hn, (hb n hn).2, hc n hn⟩, rfl⟩
    simp only [not_forall, not_lt, exists_prop] at hc
    obtain ⟨n, hn, hc⟩ := hc
    have hn2 := htwo n hn
    obtain ⟨hn0, hnx⟩ := hb n hn
    have hp := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by
      intro e
      rw [e, mul_zero] at hm
      omega)
    have hmn : m ≤ n := Nat.le_of_dvd hn0 ⟨n.minFac, hm.trans (mul_comm _ _)⟩
    have hmx := lt_of_le_of_lt (Nat.cast_le.mpr hmn) hnx
    have he := cmp_block (Nat.minFac_pos n) hm
    obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp
      (le_count_iff_replicate_le.mp hc)
    rw [hr] at h hb hk ⊢
    have hlt : (m ::ₘ r).card < k := by
      rw [card_add, card_replicate] at hk
      rw [card_cons]
      omega
    have hb' : ∀ a ∈ m ::ₘ r, 0 < a ∧ (a : ℝ) < Real.exp x := by
      intro a ha
      rcases mem_cons.mp ha with rfl | ha
      · exact ⟨hm0, hmx⟩
      · exact hb a (mem_add.mpr (Or.inr ha))
    obtain ⟨t, ht, hs, ht'⟩ := ih _ hlt (cmp_merge_bad h he) hb' rfl
    refine ⟨t, ht, hs, ?_⟩
    rw [← ht', cmp_add, cmp_cons, he]

private theorem cmp_remainder {x : ℝ} {s : Multiset ℕ} (h : Bad x s) :
    ∃ r : Multiset ℕ, Bad x r ∧ (∀ n ∈ r, 0 < n ∧ (n : ℝ) < Real.exp x) ∧
      mass s ≤ 1 + mass r := by
  classical
  let F := s.powerset.toFinset.filter (fun u => mass u ≤ 1)
  have hF : ∀ u, u ∈ F ↔ u ≤ s ∧ mass u ≤ 1 := by
    intro u
    simp [F, mem_powerset]
  have h0 : F.Nonempty := ⟨0, (hF 0).mpr ⟨Multiset.zero_le _, by simp [mass]⟩⟩
  obtain ⟨u, hu, hmax⟩ := F.exists_max_image Multiset.card h0
  obtain ⟨hus, hu1⟩ := (hF u).mp hu
  have hug : mass u ≤ 1 - Real.exp (-x) :=
    le_of_not_gt (fun hg => h ⟨u, hus, hg, hu1⟩)
  obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hus
  have hrs : r ≤ s := hr.symm ▸ Multiset.le_add_left r u
  refine ⟨r, ?_, ?_, ?_⟩
  · rintro ⟨v, hv, hl, hh⟩
    exact h ⟨v, hv.trans hrs, hl, hh⟩
  · intro n hn
    have hnu : n ::ₘ u ≤ s := by
      obtain ⟨v, hv⟩ := exists_cons_of_mem hn
      rw [hr, hv, add_cons]
      exact cons_le_cons _ (Multiset.le_add_right _ _)
    have hgt : 1 < mass (n ::ₘ u) := by
      apply lt_of_not_ge
      intro hle
      have hc := hmax _ ((hF _).mpr ⟨hnu, hle⟩)
      rw [card_cons] at hc
      omega
    rw [cmp_cons] at hgt
    have hn0 : 0 < n := Nat.pos_of_ne_zero (by
      intro e
      subst n
      simp at hgt
      exact (not_lt_of_ge hu1) hgt)
    have hinv : Real.exp (-x) < (n : ℝ)⁻¹ := by linarith
    rw [Real.exp_neg] at hinv
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    exact ⟨hn0, (inv_lt_inv₀ (Real.exp_pos x) hn').mp hinv⟩
  · rw [hr, cmp_add]
    exact add_le_add hu1 le_rfl

/-- Compression costs at most one unit of mass and preserves badness. -/
theorem compress {x : ℝ} (_hx : 0 < x) {s : Multiset ℕ} (h : Bad x s) :
    ∃ t : Multiset ℕ, Bad x t ∧ Stable x t ∧ mass s ≤ 1 + mass t := by
  obtain ⟨r, hr, hb, hm⟩ := cmp_remainder h
  obtain ⟨t, ht, hs, he⟩ := cmp_normalize hr hb
  exact ⟨t, ht, hs, he ▸ hm⟩

end P312
