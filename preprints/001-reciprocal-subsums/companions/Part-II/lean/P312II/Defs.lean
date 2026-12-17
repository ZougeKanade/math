module

public import P312.Basic
public import P312.Manuscript
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
open Filter

@[expose] public section

namespace P312II

noncomputable section

/-- Reciprocal weight of the integer `p` in the multiset `A`. -/
def weight (A : Multiset ℕ) (p : ℕ) : ℝ := (A.count p : ℝ) / (p : ℝ)

/-- The prime tail mass `M_A(y)`: prime denominators whose logarithm is at least `y`. -/
def tailMass (A : Multiset ℕ) (y : ℝ) : ℝ :=
  ∑ p ∈ A.toFinset, if p.Prime ∧ y ≤ Real.log p then weight A p else 0

/-- `L = log x`. -/
def L (x : ℝ) : ℝ := Real.log x

/-- `ell = log log x`. -/
def ell (x : ℝ) : ℝ := Real.log (L x)

/-- `B = sqrt (2 L (ell + 20))`. -/
def B (x : ℝ) : ℝ := Real.sqrt (2 * L x * (ell x + 20))

/-- `Y(x) = exp(B(x))`. -/
def Y (x : ℝ) : ℝ := Real.exp (B x)

/-- The sharp restricted support of Corollary 1.2, with both strict endpoints. -/
def InRange (x : ℝ) (A : Multiset ℕ) : Prop :=
  ∀ p ∈ A, p.Prime ∧ x * L x < (p : ℝ) ∧ (p : ℝ) < Real.exp (Y x) ∧
    L x / x < weight A p ∧ weight A p < 1

/-- Theorem 1.1: linear bound for the prime tail above denominator `exp (Y x)`. -/
def TailEstimate : Prop :=
  ∃ C x0 : ℝ, 0 < C ∧ 0 < x0 ∧ ∀ x : ℝ, x0 ≤ x → ∀ A : Multiset ℕ,
    (∀ n ∈ A, 0 < n) → P312.Bad x A → tailMass A (Y x) ≤ C * x

/-- The sharpened restricted mass bound in Corollary 1.2. -/
def SharpReduction : Prop :=
  ∃ C x0 : ℝ, 0 < C ∧ 0 < x0 ∧ ∀ x : ℝ, x0 ≤ x → ∀ A : Multiset ℕ,
    P312.Bad x A → InRange x A → P312.mass A ≤ C * x

/-- The failure-sequence form in Corollary 1.2. -/
def SharpEscaping : Prop :=
  ∃ x : ℕ → ℝ, ∃ A : ℕ → Multiset ℕ,
    Tendsto x atTop atTop ∧ Tendsto (fun j => P312.mass (A j) / x j) atTop atTop ∧
    ∀ j, 0 < x j ∧ P312.Bad (x j) (A j) ∧ InRange (x j) (A j)

/-- Theorem 1.3, for each fixed integer `k ≥ 1`, with the original closed interval
and the original exponents. -/
def FixedIterationEstimate (k : ℕ) : Prop :=
  ∃ D x0 : ℝ, 0 < D ∧ 0 < x0 ∧ ∀ x : ℝ, x0 ≤ x → ∀ y : ℝ,
    D * (L x) ^ (k + 1 : ℕ) ≤ y → y ≤ Real.sqrt x →
    ∀ A : Multiset ℕ, (∀ n ∈ A, 0 < n) → P312.Bad x A →
      tailMass A y ≤ D * (x + Real.rpow (x / y) (1 + 1 / ((k : ℝ) + 1)) *
        Real.rpow (L x) (1 + (k : ℝ) / 2))

end

end P312II
