module

public import P312.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.OfFn

/-!
# Indexed statements and multiset statements

The frozen problem allows zero denominators. Padding with zeros removes its
length threshold. Lifting a submultiset through a map uses distinct occurrences
even when several indices have the same denominator.
-/

@[expose] public section

namespace P312

/-- The statement field of L-erdos-p312.json, with indentation added. -/
def Frozen : Prop :=
  letI := Classical.propDecidable;
  ∃ (c : ℝ), 0 < c ∧
        ∀ (K : ℝ), 1 < K →
          ∃ (N₀ : ℕ),
            ∀ (n : ℕ) (a : Fin n → ℕ),
              (n ≥ N₀ ∧ (∑ i : Fin n, (a i : ℝ)⁻¹) > K) →
                ∃ (S : Finset (Fin n)),
                  1 - Real.exp (-(c * K)) < (∑ i ∈ S, (a i : ℝ)⁻¹) ∧
                  ∑ i ∈ S, (a i : ℝ)⁻¹ ≤ 1

/-- The general bound with no length threshold. -/
def IndexedGeneral : Prop :=
  ∃ (c : ℝ), 0 < c ∧
    ∀ (K : ℝ), 1 < K →
      ∀ (n : ℕ) (a : Fin n → ℕ),
        (∑ i : Fin n, (a i : ℝ)⁻¹) > K →
          ∃ (S : Finset (Fin n)),
            1 - Real.exp (-(c * Real.sqrt K * Real.log K)) < (∑ i ∈ S, (a i : ℝ)⁻¹) ∧
            ∑ i ∈ S, (a i : ℝ)⁻¹ ≤ 1

open Multiset

private theorem idx_lift {ι : Type} (a : ι → ℕ) {s : Multiset ι} {u : Multiset ℕ}
    (h : u ≤ s.map a) : ∃ v ≤ s, v.map a = u := by
  induction u using Multiset.induction_on generalizing s with
  | empty => exact ⟨0, Multiset.zero_le _, by simp⟩
  | cons n u ih =>
    obtain ⟨i, hi, rfl⟩ := mem_map.mp (mem_of_le h (mem_cons_self _ _))
    obtain ⟨r, rfl⟩ := exists_cons_of_mem hi
    rw [map_cons, cons_le_cons_iff] at h
    obtain ⟨v, hv, he⟩ := ih h
    exact ⟨i ::ₘ v, cons_le_cons _ hv, by rw [map_cons, he]⟩

private theorem idx_mass {n : ℕ} (a : Fin n → ℕ) (S : Finset (Fin n)) :
    mass (S.val.map a) = ∑ i ∈ S, (a i : ℝ)⁻¹ := by
  simp only [mass, Multiset.map_map, Finset.sum_eq_multiset_sum, Function.comp_def]

private theorem idx_good {n : ℕ} (a : Fin n → ℕ) (x : ℝ) :
    Good x (Finset.univ.val.map a) ↔
      ∃ S : Finset (Fin n), 1 - Real.exp (-x) < (∑ i ∈ S, (a i : ℝ)⁻¹) ∧
        ∑ i ∈ S, (a i : ℝ)⁻¹ ≤ 1 := by
  constructor
  · rintro ⟨u, hu, hl, hh⟩
    obtain ⟨v, hv, rfl⟩ := idx_lift a hu
    let S : Finset (Fin n) := ⟨v, nodup_of_le hv Finset.univ.nodup⟩
    refine ⟨S, ?_⟩
    rw [← idx_mass]
    exact ⟨hl, hh⟩
  · rintro ⟨S, hl, hh⟩
    rw [← idx_mass] at hl hh
    exact ⟨S.val.map a, map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ S)), hl, hh⟩

private theorem idx_unpad {x : ℝ} {s : Multiset ℕ} (k : ℕ)
    (h : Good x (replicate k 0 + s)) : Good x s := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [replicate_succ, cons_add] at h
    obtain ⟨u, hu, hl, hh⟩ := h
    apply ih
    by_cases hz : 0 ∈ u
    · obtain ⟨v, rfl⟩ := exists_cons_of_mem hz
      have he : mass (0 ::ₘ v) = mass v := by simp [mass]
      rw [he] at hl hh
      exact ⟨v, (cons_le_cons_iff _).mp hu, hl, hh⟩
    · exact ⟨u, (le_cons_of_notMem hz).mp hu, hl, hh⟩

private theorem idx_of_large {x K : ℝ} (N : ℕ)
    (h : ∀ (n : ℕ) (a : Fin n → ℕ),
      (n ≥ N ∧ (∑ i : Fin n, (a i : ℝ)⁻¹) > K) →
      ∃ S : Finset (Fin n), 1 - Real.exp (-x) < (∑ i ∈ S, (a i : ℝ)⁻¹) ∧
        ∑ i ∈ S, (a i : ℝ)⁻¹ ≤ 1)
    (s : Multiset ℕ) (hs : K < mass s) : Good x s := by
  let t := replicate N 0 + s
  have ht : K < mass t := by
    simpa [t, mass, map_replicate, sum_replicate] using hs
  have hn : t.toList.length ≥ N := by
    rw [length_toList]
    simp [t]
  have he : Finset.univ.val.map t.toList.get = t := by
    rw [Fin.univ_val_map, List.ofFn_get, coe_toList]
  apply idx_unpad N
  change Good x t
  rw [← he, idx_good]
  apply h _ _
  exact ⟨hn, by rw [← idx_mass, he]; exact ht⟩

theorem frozen_iff : Frozen ↔ LinearGood := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    intro K hK
    obtain ⟨N, hN⟩ := h K hK
    exact idx_of_large N hN
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    intro K hK
    refine ⟨0, ?_⟩
    rintro n a ⟨_, ha⟩
    apply (idx_good a _).mp
    apply h K hK
    rwa [idx_mass]

theorem indexed_general_iff : IndexedGeneral ↔ GeneralGood := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    intro K hK
    exact idx_of_large 0 (fun n a ha => h K hK n a ha.2)
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    intro K hK n a ha
    apply (idx_good a _).mp
    apply h K hK
    rwa [idx_mass]

end P312
