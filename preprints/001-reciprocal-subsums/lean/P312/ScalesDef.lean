module

public import P312.Bands
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace P312

open scoped Real Classical

def PrimeRange (x h P : ℝ) : Prop :=
  (h = x / Real.log x ∧ P = scale x) ∨
  (h = Real.sqrt x ∧ P = Real.exp (Real.sqrt x))

/-- Primes with a multiple within distance H of t/(2π). -/
noncomputable def closePrimes (E : Finset ℕ) (t H : ℝ) : Finset ℕ :=
  E.filter fun p => ∃ k : ℤ, |t/(2*π) - (k : ℝ)*(p : ℝ)| ≤ H

def FrequencyCover : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
    ∀ h P : ℝ, PrimeRange x h P →
    ∀ E : Finset ℕ, E.card = ⌈A*h^2⌉₊ → (∀ p ∈ E, p.Prime ∧ P ≤ (p : ℝ)) →
    ∀ H : ℝ, A*h/128 ≤ H → H ≤ 2*B*x →
      ∃ Q : Finset ℕ, (Q.card : ℝ) ≤ Real.exp (400*h*(1 + Real.log (H/(A*h/128)))) ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ Real.exp (3*x) → E.card ≤ 2*(closePrimes E t H).card →
          ∃ q ∈ Q, |t/(2*π) - (q : ℝ)| ≤ 1

end P312
