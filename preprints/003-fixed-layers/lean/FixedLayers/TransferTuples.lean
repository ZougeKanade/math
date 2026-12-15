module

public import FixedLayers.TransferChange
public import FixedLayers.TransferArcs
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.FinRange

/-! # Counting ordered factorizations by primes

Allow repeated primes. The factorial upper bound remains valid on exceptional
products, and equality holds for squarefree products of the right length.
-/

@[expose] public section
noncomputable section
open Finset
namespace FixedLayers.Transfer

def reps (Z j u : ℕ) : Finset (Fin j → ℕ) :=
  (primeTuples Z j).filter fun t => ∏ i, t i = u

theorem mem_primeTuples {Z j : ℕ} {t : Fin j → ℕ} :
    t ∈ primeTuples Z j ↔ ∀ i, t i ≤ Z ∧ (t i).Prime := by
  simp only [primeTuples, Fintype.mem_piFinset, mem_filter, mem_Icc]
  exact forall_congr' fun i => ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩⟩

theorem tuple_perm {j u : ℕ} {t : Fin j → ℕ}
    (hp : ∀ i, (t i).Prime) (he : ∏ i, t i = u) :
    (List.ofFn t).Perm u.primeFactorsList := by
  apply Nat.primeFactorsList_unique (by rw [Fin.prod_ofFn, he])
  intro p h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact hp i

theorem reps_perm {Z j u : ℕ} {t : Fin j → ℕ} (ht : t ∈ reps Z j u) :
    (List.ofFn t).Perm u.primeFactorsList :=
  tuple_perm (fun i => (mem_primeTuples.mp (mem_filter.mp ht).1 i).2) (mem_filter.mp ht).2

theorem reps_length {Z j u : ℕ} {t : Fin j → ℕ} (ht : t ∈ reps Z j u) :
    u.primeFactorsList.length = j := by
  simpa using (reps_perm ht).length_eq.symm

private theorem as_tuple {j : ℕ} (l : List ℕ) (h : l.length = j) :
    ∃ t : Fin j → ℕ, List.ofFn t = l := by
  subst j
  exact ⟨l.get, List.ofFn_get _⟩

theorem reps_image {Z j u : ℕ} (hu : 0 < u) (hz : u ≤ Z)
    (hj : u.primeFactorsList.length = j) :
    (reps Z j u).image List.ofFn = u.primeFactorsList.permutations.toFinset := by
  ext l
  rw [List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact reps_perm ht
  · intro h
    obtain ⟨t,rfl⟩ := as_tuple l (h.length_eq.trans hj)
    refine mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_primeTuples.mpr ?_,?_⟩,rfl⟩
    · intro i
      have hm := h.mem_iff.mp (List.mem_ofFn.mpr ⟨i,rfl⟩)
      have hp := Nat.prime_of_mem_primeFactorsList hm
      have hd := List.dvd_prod hm
      rw [Nat.prod_primeFactorsList hu.ne'] at hd
      exact ⟨(Nat.le_of_dvd hu hd).trans hz,hp⟩
    · rw [← Fin.prod_ofFn, h.prod_eq, Nat.prod_primeFactorsList hu.ne']

theorem reps_card_le {Z j u : ℕ} (hu : 0 < u) (hz : u ≤ Z) :
    (reps Z j u).card ≤ j.factorial := by
  rcases (reps Z j u).eq_empty_or_nonempty with he | ⟨t,ht⟩
  · simp [he]
  have hj := reps_length ht
  rw [← card_image_of_injective _ List.ofFn_injective, reps_image hu hz hj]
  exact (List.toFinset_card_le (l := u.primeFactorsList.permutations)).trans_eq
    ((List.length_permutations _).trans (congrArg Nat.factorial hj))

theorem reps_card_of_squarefree {Z j u : ℕ} (hu : Squarefree u) (hz : u ≤ Z)
    (hj : u.primeFactorsList.length = j) :
    (reps Z j u).card = j.factorial := by
  rw [← card_image_of_injective _ List.ofFn_injective, reps_image (Nat.pos_of_ne_zero hu.ne_zero) hz hj,
      List.toFinset_card_of_nodup (List.nodup_permutations _ hu.nodup_primeFactorsList),
      List.length_permutations, hj]

end FixedLayers.Transfer

