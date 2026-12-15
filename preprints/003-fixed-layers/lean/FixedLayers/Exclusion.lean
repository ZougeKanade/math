module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.Tauto

/-!
# Removing small prime factors in marked divisor sums

An ordered mark consists of distinct prime divisors. The inclusion-exclusion
uses distinct primes even when the complementary integer is not squarefree.
No prime distribution estimates are used here.
-/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace FixedLayers.Exclusion

variable {r K D m d : ℕ}

/-- Ordered selections without replacement, including the empty selection. -/
def marks (s : Finset ℕ) (r : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r => s).filter Function.Injective

theorem mem_marks {s : Finset ℕ} {a : Fin r → ℕ} :
    a ∈ marks s r ↔ (∀ i, a i ∈ s) ∧ Function.Injective a := by
  simp only [marks, mem_filter, Fintype.mem_piFinset]

theorem card_marks_le (s : Finset ℕ) (r : ℕ) :
    (marks s r).card ≤ s.card ^ r := by
  unfold marks
  exact (card_filter_le _ _).trans_eq (Fintype.card_piFinset_const s r)

theorem distinct_le_total (m : ℕ) :
    m.primeFactors.card ≤ ArithmeticFunction.cardFactors m := by
  rw [ArithmeticFunction.cardFactors_apply]
  exact List.toFinset_card_le (l := m.primeFactorsList)

def picked (a : Fin r → ℕ) : Finset ℕ := univ.image a

theorem picked_subset {s : Finset ℕ} {a : Fin r → ℕ} (ha : a ∈ marks s r) :
    picked a ⊆ s := by
  intro q hq
  obtain ⟨i, _, rfl⟩ := mem_image.mp hq
  exact (mem_marks.mp ha).1 i

def smallSet (m : ℕ) (small : ℕ → Prop) := m.primeFactors.filter small

/-- The box test is applied to the marks. Small factors are excluded globally. -/
def roughTagged (m : ℕ) (small : ℕ → Prop) (tag : (Fin r → ℕ) → Prop) : ℝ :=
  if smallSet m small = ∅ then ((marks m.primeFactors r).filter tag).card else 0

/-- Only squarefree moduli with at most K distinct primes are needed. -/
def moduli (K D : ℕ) : Finset ℕ :=
  (Icc 1 D).filter fun d => d.primeFactors.card ≤ K ∧ (∏ q ∈ d.primeFactors, q) = d

def rest (d : ℕ) (a : Fin r → ℕ) := d.primeFactors \ picked a

def keeps (d : ℕ) (a : Fin r → ℕ) (small : ℕ → Prop) (tag : (Fin r → ℕ) → Prop) : Prop :=
  tag a ∧ ∀ q ∈ rest d a, small q

def modulus (a : Fin r → ℕ) (t : Finset ℕ) : ℕ :=
  ∏ q ∈ picked a ∪ t, q

private theorem alternating (s : Finset ℕ) :
    (∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card) = if s = ∅ then 1 else 0 := by
  exact_mod_cast (sum_powerset_neg_one_pow_card (x := s))

private theorem encode_ok {small : ℕ → Prop} {a : Fin r → ℕ} {t : Finset ℕ}
    (hm : m ≠ 0) (hc : m.primeFactors.card ≤ K)
    (ha : a ∈ marks m.primeFactors r) (hlarge : ∀ i, ¬small (a i))
    (ht : t ⊆ smallSet m small) (hbound : modulus a t ≤ D) :
    modulus a t ∈ moduli K D ∧ modulus a t ∣ m ∧
      a ∈ marks (modulus a t).primeFactors r ∧
      (∀ q ∈ rest (modulus a t) a, small q) ∧ rest (modulus a t) a = t := by
  have sub : picked a ∪ t ⊆ m.primeFactors :=
    union_subset (picked_subset ha) (ht.trans (filter_subset _ _))
  have hpr : ∀ q ∈ picked a ∪ t, q.Prime :=
    fun _ hq => Nat.prime_of_mem_primeFactors (sub hq)
  have hpf : (modulus a t).primeFactors = picked a ∪ t := Nat.primeFactors_prod hpr
  have hpos : 0 < modulus a t := prod_pos fun q hq => (hpr q hq).pos
  have hbase : (∏ q ∈ (modulus a t).primeFactors, q) = modulus a t := by
    rw [hpf]
    rfl
  have hrest : rest (modulus a t) a = t := by
    unfold rest
    rw [hpf]
    ext q
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨h | h, hn⟩
      · exact (hn h).elim
      · exact h
    · intro h
      refine ⟨Or.inr h, fun hq => ?_⟩
      obtain ⟨i, _, rfl⟩ := mem_image.mp hq
      exact hlarge i (mem_filter.mp (ht h)).2
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, hbound⟩, ?_, hbase⟩, ?_, ?_, ?_, hrest⟩
  · rw [hpf]
    exact (card_le_card sub).trans hc
  · have h := (Nat.prod_primeFactors_dvd_iff (n := modulus a t) hm).mpr (by rwa [hpf])
    rwa [hbase] at h
  · rw [hpf]
    exact mem_marks.mpr ⟨fun i => mem_union_left _ (mem_image.mpr ⟨i, mem_univ i, rfl⟩),
      (mem_marks.mp ha).2⟩
  · rw [hrest]
    exact fun _ hq => (mem_filter.mp (ht hq)).2

private theorem decode_ok {small : ℕ → Prop} {a : Fin r → ℕ}
    (hm : m ≠ 0) (hd : d ∈ moduli K D) (hdm : d ∣ m)
    (ha : a ∈ marks d.primeFactors r) (hs : ∀ q ∈ rest d a, small q) :
    a ∈ marks m.primeFactors r ∧ rest d a ⊆ smallSet m small ∧
      modulus a (rest d a) = d := by
  have sub := Nat.primeFactors_mono hdm hm
  refine ⟨mem_marks.mpr ⟨fun i => sub ((mem_marks.mp ha).1 i), (mem_marks.mp ha).2⟩,
    fun q hq => mem_filter.mpr ⟨sub (mem_sdiff.mp hq).1, hs q hq⟩, ?_⟩
  have hu : picked a ∪ rest d a = d.primeFactors := by
    ext q
    simp only [rest, mem_union, mem_sdiff]
    have h : q ∈ picked a → q ∈ d.primeFactors := fun hq => picked_subset ha hq
    tauto
  rw [modulus, hu]
  exact (mem_filter.mp hd).2.2

/-- Every inclusion-exclusion term corresponds to exactly one pair
consisting of an admissible modulus and an ordered mark on that modulus.
In particular no absolute value has been taken separately for each source. -/
theorem roughTagged_eq_sum {small : ℕ → Prop} {tag : (Fin r → ℕ) → Prop}
    (hm : m ≠ 0) (hc : m.primeFactors.card ≤ K)
    (hlarge : ∀ a ∈ marks m.primeFactors r, tag a → ∀ i, ¬small (a i))
    (hbound : ∀ a ∈ marks m.primeFactors r, tag a → ∀ t ⊆ smallSet m small, modulus a t ≤ D) :
    roughTagged m small tag =
      ∑ d ∈ moduli K D, ∑ a ∈ marks d.primeFactors r,
        if d ∣ m ∧ keeps d a small tag then (-1 : ℝ) ^ (rest d a).card else 0 := by
  let S := (marks m.primeFactors r).filter tag
  let T := (smallSet m small).powerset
  let V := fun d : ℕ => (marks d.primeFactors r).filter (fun a => d ∣ m ∧ keeps d a small tag)
  calc
    roughTagged m small tag = ∑ _a ∈ S, ∑ t ∈ T, (-1 : ℝ) ^ t.card := by
      simp only [T, alternating, sum_const, nsmul_eq_mul]
      unfold roughTagged
      split <;> simp_all only [S, mul_one, mul_zero]
    _ = ∑ d ∈ moduli K D, ∑ a ∈ V d, (-1 : ℝ) ^ (rest d a).card := by
      rw [sum_sigma' S (fun _ => T) (fun _ t => (-1 : ℝ) ^ t.card),
        sum_sigma' (moduli K D) V (fun d a => (-1 : ℝ) ^ (rest d a).card)]
      refine sum_nbij' (fun x => ⟨modulus x.1 x.2, x.1⟩)
        (fun x => ⟨x.2, rest x.1 x.2⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨a, t⟩ hx
        obtain ⟨ha, ht⟩ := mem_sigma.mp hx
        obtain ⟨ha', htag⟩ := mem_filter.mp ha
        have ht' := mem_powerset.mp ht
        obtain ⟨hd, hdvd, hm', hs, _⟩ :=
          encode_ok hm hc ha' (hlarge a ha' htag) ht' (hbound a ha' htag t ht')
        exact mem_sigma.mpr ⟨hd, mem_filter.mpr ⟨hm', hdvd, htag, hs⟩⟩
      · rintro ⟨d, a⟩ hx
        obtain ⟨hd, ha⟩ := mem_sigma.mp hx
        obtain ⟨ha', hdvd, htag, hs⟩ := mem_filter.mp ha
        obtain ⟨hm', ht, _⟩ := decode_ok hm hd hdvd ha' hs
        exact mem_sigma.mpr ⟨mem_filter.mpr ⟨hm', htag⟩, mem_powerset.mpr ht⟩
      · rintro ⟨a, t⟩ hx
        obtain ⟨ha, ht⟩ := mem_sigma.mp hx
        obtain ⟨ha', htag⟩ := mem_filter.mp ha
        have ht' := mem_powerset.mp ht
        have he := (encode_ok hm hc ha' (hlarge a ha' htag) ht'
          (hbound a ha' htag t ht')).2.2.2.2
        change (⟨a, rest (modulus a t) a⟩ : Σ _ : Fin r → ℕ, Finset ℕ) = ⟨a, t⟩
        rw [he]
      · rintro ⟨d, a⟩ hx
        obtain ⟨hd, ha⟩ := mem_sigma.mp hx
        obtain ⟨ha', hdvd, _, hs⟩ := mem_filter.mp ha
        have he := (decode_ok hm hd hdvd ha' hs).2.2
        change (⟨modulus a (rest d a), a⟩ : Σ _ : ℕ, Fin r → ℕ) = ⟨d, a⟩
        rw [he]
      · rintro ⟨a, t⟩ hx
        obtain ⟨ha, ht⟩ := mem_sigma.mp hx
        obtain ⟨ha', htag⟩ := mem_filter.mp ha
        have ht' := mem_powerset.mp ht
        have he := (encode_ok hm hc ha' (hlarge a ha' htag) ht'
          (hbound a ha' htag t ht')).2.2.2.2
        change (-1 : ℝ) ^ t.card = (-1 : ℝ) ^ (rest (modulus a t) a).card
        rw [he]
    _ = _ := by simp only [V, sum_filter]

end FixedLayers.Exclusion
