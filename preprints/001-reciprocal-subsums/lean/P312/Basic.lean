module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Data.Multiset.Replicate
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-! Reciprocal subsums. Multiplicities are retained, including at 0. -/
@[expose] public section

namespace P312

noncomputable def mass (s : Multiset ℕ) : ℝ := (s.map fun n : ℕ => (n : ℝ)⁻¹).sum

def Good (x : ℝ) (s : Multiset ℕ) : Prop :=
  ∃ t ≤ s, 1 - Real.exp (-x) < mass t ∧ mass t ≤ 1

def Bad (x : ℝ) (s : Multiset ℕ) : Prop := ¬ Good x s

def Stable (x : ℝ) (s : Multiset ℕ) : Prop :=
  ∀ n ∈ s, 2 ≤ n ∧ (n : ℝ) < Real.exp x ∧ s.count n < n.minFac

def Restricted (x : ℝ) (s : Multiset ℕ) : Prop :=
  ∀ p ∈ s, p.Prime ∧ x * Real.log x < (p : ℝ) ∧
    (p : ℝ) < Real.exp (Real.sqrt x) ∧
    Real.log x / x < (s.count p : ℝ) / (p : ℝ) ∧
    (s.count p : ℝ) / (p : ℝ) < 1

def LinearBound (P : ℝ → Multiset ℕ → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ s, Bad x s → P x s → mass s ≤ C * x

def QuadraticBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ s, Bad x s →
    mass s ≤ C * (x / Real.log x)^2

def LinearGood : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 < K → ∀ s, K < mass s → Good (c * K) s

def GeneralGood : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 < K → ∀ s, K < mass s →
    Good (c * Real.sqrt K * Real.log K) s

end P312
