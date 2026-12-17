module

public import P312II.TailBand

/-! Summing the light dyadic weight bands below an arbitrary threshold. -/

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option maxHeartbeats 800000

/-- The sharp right-hand side of the common-interval band estimate. -/
def bandBound (D x y a : ℝ) : ℝ :=
  D * (1 + a * x) +
    (D * (D * (3 * ((x / y) * a * x))) +
      D * (3 * D * ((x / y) * Real.sqrt (a * x))) + D * (3 * (x / y) * a))

lemma light_mass_aux {D x y : ℝ} (hD : 0 < D) (hx : 1 ≤ x) (hy : 0 < y)
    (hi : P312.IntervalEstimate D x) :
    ∀ (j : ℕ) (β : ℝ) (s : Multiset ℕ), 0 < β → β ≤ 1 →
      P312.Bad x s → P312.Stable x s →
      (∀ p ∈ s, p.Prime ∧ Real.exp y ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp x) →
      (∀ p ∈ s, weight s p ≤ β) →
      β / (2 : ℝ) ^ j ≤ Real.exp (-x) →
      P312.mass s ≤ ∑ i ∈ Finset.range j, bandBound D x y (β / (2 : ℝ) ^ i) := by
  intro j
  induction j with
  | zero =>
    intro β s hβ0 hβ1 hB hSt hspec hw hsmall
    have hβle : β ≤ Real.exp (-x) := by simpa using hsmall
    have hempty : s = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro p hp
      have hsp := hspec p hp
      have hst := hSt p hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
      have hcnt : 0 < (s.count p : ℝ) := by
        exact_mod_cast (Multiset.count_pos.mpr hp)
      have hcnt1 : (1 : ℝ) ≤ (s.count p : ℝ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Multiset.count_pos.mpr hp)))
      have hlower : (p : ℝ)⁻¹ ≤ weight s p := by
        have h := div_le_div_of_nonneg_right hcnt1 hp0.le
        simpa [weight, one_div] using h
      have hinv : Real.exp (-x) < (p : ℝ)⁻¹ := by
        rw [Real.exp_neg, ← one_div]
        simpa [one_div] using (one_div_lt_one_div_of_lt hp0 hsp.2.2)
      have hle := hw p hp
      linarith
    rw [hempty]
    simp [P312.mass]
  | succ j ih =>
    intro β s hβ0 hβ1 hB hSt hspec hw hsmall
    let f : ℕ → Prop := fun p => β / 2 < weight s p
    let s1 : Multiset ℕ := s.filter f
    let s2 : Multiset ℕ := s.filter (fun p => ¬ f p)
    have hB1 : P312.Bad x s1 := P312.Bad.sub hB (Multiset.filter_le _ _)
    have hB2 : P312.Bad x s2 := P312.Bad.sub hB (Multiset.filter_le _ _)
    have hSt1 : P312.Stable x s1 := by
      intro n hn
      obtain ⟨hns, hf⟩ := Multiset.mem_filter.mp hn
      rw [Multiset.count_filter_of_pos hf]
      exact hSt n hns
    have hSt2 : P312.Stable x s2 := by
      intro n hn
      obtain ⟨hns, hf⟩ := Multiset.mem_filter.mp hn
      dsimp [s2] at hn ⊢
      rw [Multiset.count_filter_of_pos (s := s) (a := n) (p := fun q => ¬ f q) hf]
      exact hSt n hns
    have hspec1 : ∀ p ∈ s1, p.Prime ∧ Real.exp y ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp x := by
      intro p hp
      exact hspec p (Multiset.mem_filter.mp hp).1
    have hspec2 : ∀ p ∈ s2, p.Prime ∧ Real.exp y ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp x := by
      intro p hp
      exact hspec p (Multiset.mem_filter.mp hp).1
    have hlo : ∀ p ∈ s1, β / 4 < weight s1 p := by
      intro p hp
      have hf := (Multiset.mem_filter.mp hp).2
      have heq := weight_filter_eq (s := s) (f := f) hp
      change β / 4 < weight s1 p
      rw [heq]
      linarith
    have hhi : ∀ p ∈ s1, weight s1 p ≤ β := by
      intro p hp
      have hps := (Multiset.mem_filter.mp hp).1
      have heq := weight_filter_eq (s := s) (f := f) hp
      rw [heq]
      exact hw p hps
    have hband := band_mass_le hD hx hy hi hB1 hSt1 (fun p hp => (hspec1 p hp).1)
      (fun p hp => (hspec1 p hp).2.1) hlo hhi hβ0 hβ1
    have hw2 : ∀ p ∈ s2, weight s2 p ≤ β / 2 := by
      intro p hp
      have hps := (Multiset.mem_filter.mp hp).1
      have hnf := (Multiset.mem_filter.mp hp).2
      have heq := weight_filter_eq (s := s) (f := fun q => ¬ f q) hp
      rw [heq]
      exact le_of_not_gt hnf
    have hsmall2 : (β / 2) / (2 : ℝ) ^ j ≤ Real.exp (-x) := by
      have hpow : (β / 2) / (2 : ℝ) ^ j = β / (2 : ℝ) ^ (j + 1) := by
        rw [pow_succ]
        ring
      rwa [hpow]
    have hih := ih (β / 2) s2 (by linarith) (by linarith) hB2 hSt2 hspec2 hw2 hsmall2
    have hsumshift : (∑ i ∈ Finset.range j, bandBound D x y ((β / 2) / (2 : ℝ) ^ i)) =
        ∑ i ∈ Finset.range j, bandBound D x y (β / (2 : ℝ) ^ (i + 1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      rw [pow_succ]
      ring
    rw [hsumshift] at hih
    have hmasssplit : P312.mass s1 + P312.mass s2 = P312.mass s := by
      dsimp [s1, s2]
      rw [P312.mass, P312.mass, ← Multiset.sum_add, ← Multiset.map_add]
      exact congrArg P312.mass (Multiset.filter_add_not f s)
    have hsumsplit : bandBound D x y β +
        ∑ i ∈ Finset.range j, bandBound D x y (β / (2 : ℝ) ^ (i + 1)) =
        ∑ i ∈ Finset.range (j + 1), bandBound D x y (β / (2 : ℝ) ^ i) := by
      rw [Finset.sum_range_succ']
      ring
    calc
      P312.mass s = P312.mass s1 + P312.mass s2 := by linarith
      _ ≤ bandBound D x y β + ∑ i ∈ Finset.range j, bandBound D x y (β / (2 : ℝ) ^ (i + 1)) :=
        add_le_add hband hih
      _ = ∑ i ∈ Finset.range (j + 1), bandBound D x y (β / (2 : ℝ) ^ i) := hsumsplit

end
end P312II
