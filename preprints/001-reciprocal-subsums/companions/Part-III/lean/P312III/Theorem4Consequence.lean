import P312III.Consequences

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false

@[expose] public section

namespace P312III

open Finset

noncomputable section

/-- `D_* = x^{10^{-6}} ≥ 1` for `x ≥ 1`. -/
lemma one_le_Dstar {x : ℝ} (hx : 1 ≤ x) : 1 ≤ Dstar x := by
  unfold Dstar
  exact Real.one_le_rpow hx (by norm_num)

/-- Condition (1.5) implies the full-box separation consequence on every
coordinate subset `I ⊆ S` of size at most `β |S|`. -/
lemma boxSeparated_of_noShortDiff {x : ℝ} (hx : 1 ≤ x) {S : Finset ℕ}
    (hno : NoShortDiff x S) {I : Finset ℕ} (hIS : I ⊆ S)
    (hcard : (I.card : ℝ) ≤ beta * (S.card : ℝ)) :
    BoxSeparated x I := by
  classical
  intro a b ha hb hab
  let d : ℕ → ℤ := fun p =>
    if hp : p ∈ I then ((a ⟨p, hp⟩ : ℕ) : ℤ) - ((b ⟨p, hp⟩ : ℕ) : ℤ) else 0
  have hDge : 1 ≤ Dstar x := one_le_Dstar hx
  have hHnonneg : ∀ p ∈ S, 0 ≤ (H x p : ℝ) := fun p hp => Nat.cast_nonneg _
  have hsupp : suppIn S d ⊆ I := by
    intro p hp
    have hpm := mem_filter.mp hp
    by_contra hpI
    apply hpm.2
    simp [d, hpI]
  have hsuppCard : (suppIn S d).card ≤ beta * (S.card : ℝ) := by
    have hnat : (suppIn S d).card ≤ I.card := card_le_card hsupp
    have hreal : ((suppIn S d).card : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hnat
    exact hreal.trans hcard
  have hbound : ∀ p ∈ S, |(d p : ℝ)| ≤ Dstar x * (H x p : ℝ) := by
    intro p hp
    by_cases hpI : p ∈ I
    · have had : (a ⟨p, hpI⟩ : ℝ) ≤ (H x p : ℝ) := by exact_mod_cast ha ⟨p, hpI⟩
      have hbd : (b ⟨p, hpI⟩ : ℝ) ≤ (H x p : ℝ) := by exact_mod_cast hb ⟨p, hpI⟩
      have han : (0 : ℝ) ≤ a ⟨p, hpI⟩ := Nat.cast_nonneg _
      have hbn : (0 : ℝ) ≤ b ⟨p, hpI⟩ := Nat.cast_nonneg _
      have hdiff : |(d p : ℝ)| ≤ (H x p : ℝ) := by
        have hdp : d p = ((a ⟨p, hpI⟩ : ℕ) : ℤ) - ((b ⟨p, hpI⟩ : ℕ) : ℤ) := by
          simp [d, hpI]
        rw [hdp]
        have hcast : ((((a ⟨p, hpI⟩ : ℕ) : ℤ) - ((b ⟨p, hpI⟩ : ℕ) : ℤ) : ℤ) : ℝ) =
            (a ⟨p, hpI⟩ : ℝ) - (b ⟨p, hpI⟩ : ℝ) := by push_cast; rfl
        rw [hcast, abs_le]
        constructor <;> linarith
      have hHle : (H x p : ℝ) ≤ Dstar x * (H x p : ℝ) := by
        have := mul_le_mul_of_nonneg_right hDge (hHnonneg p hp)
        simpa using this
      exact hdiff.trans hHle
    · have hd0 : d p = 0 := by simp [d, hpI]
      rw [hd0]
      simp only [Int.cast_zero, abs_zero]
      exact mul_nonneg (by linarith) (hHnonneg p hp)
  have hsumEq : recipSumInt S d = coeffHSum I a - coeffHSum I b := by
    classical
    let aExt : ℕ → ℕ := fun p => if hp : p ∈ I then a ⟨p, hp⟩ else 0
    let bExt : ℕ → ℕ := fun p => if hp : p ∈ I then b ⟨p, hp⟩ else 0
    have hA : (∑ p : I, (a p : ℝ) / ((p : ℕ) : ℝ)) =
        ∑ p ∈ I, (aExt p : ℝ) / (p : ℝ) := by
      rw [← Finset.sum_coe_sort I (fun p : ℕ => (aExt p : ℝ) / (p : ℝ))]
      apply sum_congr rfl
      intro p hp
      have hpI : (p : ℕ) ∈ I := p.2
      simp [aExt, hpI]
    have hB : (∑ p : I, (b p : ℝ) / ((p : ℕ) : ℝ)) =
        ∑ p ∈ I, (bExt p : ℝ) / (p : ℝ) := by
      rw [← Finset.sum_coe_sort I (fun p : ℕ => (bExt p : ℝ) / (p : ℝ))]
      apply sum_congr rfl
      intro p hp
      have hpI : (p : ℕ) ∈ I := p.2
      simp [bExt, hpI]
    have hsum_sub : (∑ p ∈ S, (d p : ℝ) / (p : ℝ)) =
        ∑ p ∈ I, ((aExt p : ℝ) - (bExt p : ℝ)) / (p : ℝ) := by
      rw [← Finset.sum_subset hIS]
      · apply sum_congr rfl
        intro p hpI
        have hdp : d p = ((a ⟨p, hpI⟩ : ℕ) : ℤ) - ((b ⟨p, hpI⟩ : ℕ) : ℤ) := by
          simp [d, hpI]
        rw [hdp]
        have hae : aExt p = a ⟨p, hpI⟩ := by simp [aExt, hpI]
        have hbe : bExt p = b ⟨p, hpI⟩ := by simp [bExt, hpI]
        rw [hae, hbe]
        push_cast
        rfl
      · intro p hpS hpI
        have hd0 : d p = 0 := by simp [d, hpI]
        rw [hd0]
        simp
    unfold recipSumInt coeffHSum
    rw [hsum_sub, hA, hB]
    rw [← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    ring
  by_contra hnot
  have hshort : |recipSumInt S d| ≤ Dstar x * eta x := by
    rw [hsumEq]
    exact le_of_not_gt hnot
  have hdzero : ∀ p ∈ S, d p = 0 := hno d hsuppCard hbound hshort
  apply hab
  funext p
  have hd0 : d (p : ℕ) = 0 := hdzero (p : ℕ) (hIS p.2)
  have hz : (a p : ℤ) - (b p : ℤ) = 0 := by
    simpa [d, p.2] using hd0
  have hEqZ : (a p : ℤ) = (b p : ℤ) := sub_eq_zero.mp hz
  exact_mod_cast hEqZ

end

end P312III
