module

public import P312.IntervalDef
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# From a majority of denominators to a common interval mass estimate

The remaining analytic premise asks for an interval containing multiples
of at least half the chosen distinct large denominators.
-/

namespace P312

open scoped Classical

/-- The covering conclusion needed from the one-scale Fourier argument.
The set `E` consists of large denominators with enough copies available.
The interval counts distinct hits, so no multiplicity upper bound is required here. -/
def MajorityInterval : Prop :=
  ∃ B W : ℝ, 0 < B ∧ 0 < W ∧ ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
    ∀ α : ℝ, 0 < α → α ≤ 1 →
    ∀ s : Multiset ℕ, Bad x s → Stable x s →
    ∀ E : Finset ℕ,
      (∀ n ∈ E, n ∈ s ∧ 2 * (B * max x (1/α)) ≤ (n : ℝ) ∧
        α/4 < (s.count n : ℝ) / n) →
      8 * (B * max x (1/α)) ≤ (E.card : ℝ) →
      ∃ a b : ℝ, 1 ≤ a ∧ a ≤ b ∧ b ≤ Real.exp (3*x) ∧
        b-a ≤ W * Real.sqrt (x * max x (1/α)) ∧
        (E.card : ℝ) ≤ 2 * ((intervalPart s a b).toFinset.card : ℝ)

/-- Sum the contribution at each distinct denominator. -/
theorem mass_eq_count_sum (s : Multiset ℕ) :
    mass s = ∑ n ∈ s.toFinset, (s.count n : ℝ) / n := by
  simp only [mass, Finset.sum_multiset_map_count, nsmul_eq_mul, div_eq_mul_inv]

private theorem part_lower {s : Multiset ℕ} {α : ℝ}
    (h : ∀ n ∈ s, α / 4 < (s.count n : ℝ) / n) (a b : ℝ) :
    ((intervalPart s a b).toFinset.card : ℝ) * (α/4) ≤ mass (intervalPart s a b) := by
  rw [mass_eq_count_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  unfold intervalPart
  refine Finset.sum_le_sum fun n hn => ?_
  obtain ⟨hm,hf⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hn)
  rw [Multiset.count_filter_of_pos
    (p := fun m : ℕ => ∃ q : ℕ, a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧ m ∣ q) (a := n) hf]
  exact (h n hm).le

private theorem short_count {x ℓ : ℝ} {s : Multiset ℕ} (hs : Stable x s) (hℓ : 0 ≤ ℓ) :
    ((s.toFinset.filter (fun n : ℕ => ¬ 2*ℓ ≤ (n : ℝ))).card : ℝ) ≤ 2*ℓ := by
  have hsub : s.toFinset.filter (fun n : ℕ => ¬ 2*ℓ ≤ (n : ℝ)) ⊆ Finset.Icc 1 ⌊2*ℓ⌋₊ := by
    intro n hn
    obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hn
    have hn2 := (hs n (Multiset.mem_toFinset.mp hm)).1
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor (lt_of_not_ge hn).le⟩
  have hcard := Finset.card_le_card hsub
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))

theorem commonInterval_of_majority (H : MajorityInterval) : CommonInterval := by
  obtain ⟨B,W,hB,hW,X,hX⟩ := H
  let D := 10*B + 8 + W
  refine ⟨D, by unfold D; positivity, max X 1, ?_⟩
  intro x hx α hα hα1 s hb hs hr
  obtain ⟨hxX,hx1⟩ := max_le_iff.mp hx
  have hx0 : 0 < x := by linarith
  let ℓ := B * max x (1/α)
  have hℓ : 0 < ℓ := by unfold ℓ; positivity
  let large := fun n : ℕ => 2*ℓ ≤ (n : ℝ)
  let E := s.toFinset.filter large
  have hcount : (s.toFinset.card : ℝ) ≤ 2*ℓ + (E.card : ℝ) := by
    have hshort := short_count hs hℓ.le
    change ((s.toFinset.filter (fun n => ¬ large n)).card : ℝ) ≤ 2*ℓ at hshort
    rw [← Finset.card_filter_add_card_filter_not large, Nat.cast_add]
    unfold E
    linarith
  have hex : ∃ a b : ℝ, 1 ≤ a ∧ a ≤ b ∧ b ≤ Real.exp (3*x) ∧
      b-a ≤ W * Real.sqrt (x * max x (1/α)) ∧
      (E.card : ℝ) ≤ 8*ℓ + 2 * ((intervalPart s a b).toFinset.card : ℝ) := by
    by_cases he : 8*ℓ ≤ (E.card : ℝ)
    · have hE : ∀ n ∈ E, n ∈ s ∧ 2*ℓ ≤ (n : ℝ) ∧ α/4 < (s.count n : ℝ) / n := by
        intro n hn
        obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hn
        have hm' := Multiset.mem_toFinset.mp hm
        exact ⟨hm',hn,(hr n hm').1⟩
      obtain ⟨a,b,ha,hab,hb',hw,hm⟩ := hX x hxX α hα hα1 s hb hs E hE he
      exact ⟨a,b,ha,hab,hb',hw,by linarith⟩
    · refine ⟨1,1,le_rfl,le_rfl,Real.one_le_exp_iff.mpr (by linarith),?_,?_⟩
      · rw [sub_self]
        positivity
      · exact (lt_of_not_ge he).le.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨a,b,ha,hab,hb',hw,hc⟩ := hex
  refine ⟨a,b,ha,hab,hb',hw.trans (mul_le_mul_of_nonneg_right
    (show W ≤ D by unfold D; linarith) (Real.sqrt_nonneg _)),?_⟩
  have hpart := part_lower (fun n hn => (hr n hn).1) a b
  have hpart0 : 0 ≤ mass (intervalPart s a b) := le_trans (by positivity) hpart
  have hℓα : ℓ*α ≤ B*(1+α*x) := by
    unfold ℓ
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hB.le
    rcases le_total x (1/α) with h|h
    · rw [max_eq_right h, div_mul_cancel₀ _ hα.ne']
      nlinarith
    · rw [max_eq_left h]
      linarith
  have hmass : mass s ≤ (s.toFinset.card : ℝ) * α := by
    rw [mass_eq_count_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun n hn => (hr n (Multiset.mem_toFinset.mp hn)).2
  have htotal : (s.toFinset.card : ℝ) ≤ 10*ℓ + 2*((intervalPart s a b).toFinset.card : ℝ) :=
    by linarith
  have hbase : 0 ≤ 1 + α*x := by positivity
  have h1 := mul_le_mul_of_nonneg_right (show 10*B ≤ D by unfold D; linarith) hbase
  have h2 := mul_le_mul_of_nonneg_right (show 8 ≤ D by unfold D; linarith) hpart0
  linarith [mul_le_mul_of_nonneg_right htotal hα.le]

end P312
