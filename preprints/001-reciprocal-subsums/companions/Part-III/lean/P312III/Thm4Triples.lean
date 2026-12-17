import P312III.Thm4Witness
import P312III.Thm4ChooseLemmas

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.deprecated false

@[expose] public section

namespace P312III

open Finset Filter

noncomputable section

/-- `l`-element subsets of `F` that are the exact support of a short difference
with coefficient bound `B`. -/
noncomputable def exactShortSets (x : ℝ) (F : Finset ℕ) (B l : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (F.powersetCard l).filter (fun U =>
    ∃ d : ℕ → ℤ,
      (∀ p ∉ U, d p = 0) ∧ (∀ p ∈ U, d p ≠ 0) ∧
        (∀ p ∈ U, |d p| ≤ (B : ℤ)) ∧
        |recipSumInt U d| ≤ Dstar x * eta x)

lemma mem_exactShortSets {x : ℝ} {F : Finset ℕ} {B l : ℕ} {U : Finset ℕ} :
    U ∈ exactShortSets x F B l ↔
      U ⊆ F ∧ U.card = l ∧
        ∃ d : ℕ → ℤ,
          (∀ p ∉ U, d p = 0) ∧ (∀ p ∈ U, d p ≠ 0) ∧
            (∀ p ∈ U, |d p| ≤ (B : ℤ)) ∧
            |recipSumInt U d| ≤ Dstar x * eta x := by
  classical
  unfold exactShortSets
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, h⟩
    exact ⟨hsub, hcard, h⟩
  · rintro ⟨hsub, hcard, h⟩
    exact ⟨⟨hsub, hcard⟩, h⟩

lemma recipSumInt_union_eq_left {A B : Finset ℕ} {d : ℕ → ℤ}
    (hzero : ∀ p ∉ A, d p = 0) :
    recipSumInt (A ∪ B) d = recipSumInt A d := by
  unfold recipSumInt
  have h := Finset.sum_subset (Finset.subset_union_left : A ⊆ A ∪ B)
    (f := fun p => (d p : ℝ) / (p : ℝ))
    (fun p hp hpA => by
      have hd : d p = 0 := hzero p hpA
      rw [hd]
      simp)
  exact h.symm

lemma linIndep_of_support_ne {U1 U2 : Finset ℕ} {d1 d2 : ℕ → ℤ}
    (h1zero : ∀ p ∉ U1, d1 p = 0) (h1ne : ∀ p ∈ U1, d1 p ≠ 0)
    (h2zero : ∀ p ∉ U2, d2 p = 0) (h2ne : ∀ p ∈ U2, d2 p ≠ 0)
    (hcard1 : U1.card = U2.card) (hne : U1 ≠ U2) :
    LinIndep d1 d2 := by
  rintro ⟨a, a', hne0, hall⟩
  have hsym : ∃ p, (p ∈ U1 ∧ p ∉ U2) ∨ (p ∈ U2 ∧ p ∉ U1) := by
    by_contra h
    apply hne
    ext p
    constructor
    · intro hp1
      by_contra hp2
      exact h ⟨p, Or.inl ⟨hp1, hp2⟩⟩
    · intro hp2
      by_contra hp1
      exact h ⟨p, Or.inr ⟨hp2, hp1⟩⟩
  have hdiff_card : (U1 \ U2).card = (U2 \ U1).card := by
    have h1 := Finset.card_sdiff_add_card_inter U1 U2
    have h2 := Finset.card_sdiff_add_card_inter U2 U1
    have hinter : (U1 ∩ U2).card = (U2 ∩ U1).card := by
      rw [Finset.inter_comm]
    omega
  rcases hsym with ⟨p, hp | hp⟩
  · rcases hp with ⟨hp1, hp2⟩
    have hd2 : d2 p = 0 := h2zero p hp2
    have hd1 : d1 p ≠ 0 := h1ne p hp1
    have ha : a = 0 := by
      have h := hall p
      rw [hd2, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hd1
    have hpos : 0 < (U1 \ U2).card := by
      apply Finset.card_pos.mpr
      exact ⟨p, Finset.mem_sdiff.mpr ⟨hp1, hp2⟩⟩
    have hpos2 : 0 < (U2 \ U1).card := by rw [← hdiff_card]; exact hpos
    rcases Finset.card_pos.mp hpos2 with ⟨q, hq⟩
    rcases Finset.mem_sdiff.mp hq with ⟨hq2, hq1⟩
    have hd1q : d1 q = 0 := h1zero q hq1
    have hd2q : d2 q ≠ 0 := h2ne q hq2
    have ha' : a' = 0 := by
      have h := hall q
      rw [hd1q, mul_zero, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right hd2q
    rcases hne0 with h | h
    · exact h ha
    · exact h ha'
  · rcases hp with ⟨hp2, hp1⟩
    have hd1 : d1 p = 0 := h1zero p hp1
    have hd2 : d2 p ≠ 0 := h2ne p hp2
    have ha' : a' = 0 := by
      have h := hall p
      rw [hd1, mul_zero, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right hd2
    have hpos : 0 < (U2 \ U1).card := by
      apply Finset.card_pos.mpr
      exact ⟨p, Finset.mem_sdiff.mpr ⟨hp2, hp1⟩⟩
    have hpos2 : 0 < (U1 \ U2).card := by rw [hdiff_card]; exact hpos
    rcases Finset.card_pos.mp hpos2 with ⟨q, hq⟩
    rcases Finset.mem_sdiff.mp hq with ⟨hq1, hq2⟩
    have hd2q : d2 q = 0 := h2zero q hq2
    have hd1q : d1 q ≠ 0 := h1ne q hq1
    have ha : a = 0 := by
      have h := hall q
      rw [hd2q, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hd1q
    rcases hne0 with h | h
    · exact h ha
    · exact h ha'

lemma goodUnion_union_of_exactShort {x : ℝ} {F : Finset ℕ} {B l : ℕ}
    {U1 U2 : Finset ℕ} (hB : (0 : ℤ) ≤ (B : ℤ))
    (hU1 : U1 ∈ exactShortSets x F B l) (hU2 : U2 ∈ exactShortSets x F B l)
    (hne : U1 ≠ U2) :
    U1 ∪ U2 ∈ goodUnions x F B (U1 ∪ U2).card := by
  classical
  rw [mem_exactShortSets] at hU1 hU2
  rcases hU1 with ⟨hU1F, hU1c, d1, h1z, h1n, h1b, h1s⟩
  rcases hU2 with ⟨hU2F, hU2c, d2, h2z, h2n, h2b, h2s⟩
  have hUF : U1 ∪ U2 ⊆ F := Finset.union_subset hU1F hU2F
  have hmem : U1 ∪ U2 ∈ (F.powersetCard (U1 ∪ U2).card) :=
    Finset.mem_powersetCard.mpr ⟨hUF, rfl⟩
  unfold goodUnions
  rw [Finset.mem_filter]
  constructor
  · exact hmem
  · unfold GoodUnion
    refine ⟨hUF, rfl, d1, d2, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        apply h1z p
        intro hp1
        exact hp (Finset.mem_union_left U2 hp1)
      · intro p hp
        apply h2z p
        intro hp2
        exact hp (Finset.mem_union_right U1 hp2)
      · intro p hp
        by_cases hp1 : p ∈ U1
        · exact h1b p hp1
        · have hd1 : d1 p = 0 := h1z p hp1
          rw [hd1]
          simpa using hB
      · intro p hp
        by_cases hp2 : p ∈ U2
        · exact h2b p hp2
        · have hd2 : d2 p = 0 := h2z p hp2
          rw [hd2]
          simpa using hB
      · intro p hp
        rcases Finset.mem_union.mp hp with hp1 | hp2
        · exact Or.inl (h1n p hp1)
        · exact Or.inr (h2n p hp2)
      · rw [recipSumInt_union_eq_left h1z]
        exact h1s
      · rw [Finset.union_comm U1 U2,
          recipSumInt_union_eq_left (A := U2) (B := U1) h2z]
        exact h2s
    · apply linIndep_of_support_ne h1z h1n h2z h2n
      · rw [hU1c, hU2c]
      · exact hne

end

end P312III
