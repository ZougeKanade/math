module

public import P312.Basic

@[expose] public section

/-! The common interval estimate in Section 3, isolated as a proposition. -/

namespace P312

/-- Keep denominators with an integer multiple in the closed interval. -/
noncomputable def intervalPart (s : Multiset ℕ) (a b : ℝ) : Multiset ℕ := by
  classical
  exact s.filter (fun n => ∃ q : ℕ, a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧ n ∣ q)

def IntervalEstimate (D x : ℝ) : Prop :=
  ∀ (α : ℝ), 0 < α → α ≤ 1 → ∀ s : Multiset ℕ, Bad x s → Stable x s →
    (∀ n ∈ s, α / 4 < (s.count n : ℝ) / n ∧ (s.count n : ℝ) / n ≤ α) →
      ∃ a b : ℝ, 1 ≤ a ∧ a ≤ b ∧ b ≤ Real.exp (3 * x) ∧
        b - a ≤ D * Real.sqrt (x * max x (1 / α)) ∧
        mass s ≤ D * (1 + α * x + mass (intervalPart s a b))

def CommonInterval : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∃ X : ℝ, ∀ x : ℝ, X ≤ x → IntervalEstimate D x

end P312
