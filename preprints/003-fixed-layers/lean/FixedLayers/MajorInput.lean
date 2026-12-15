module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Log

/-! # The exact logarithmic prime progression input -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace FixedLayers.Major

def classMass (m q b : ℕ) : ℝ :=
  ∑ k ∈ (range m).filter (fun k => k % q = b), if k.Prime then Real.log k else 0

def LogSW : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B →
    ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
      ∀ N q b : ℕ, x₀ ≤ N → 0 < q → (q : ℝ) ≤ Real.log N ^ B →
        b < q → b.Coprime q →
        |classMass (N+1) q b - (N : ℝ) / q.totient| ≤
          M * N * Real.log N ^ (-A) + (Nat.log 2 N : ℝ) * Real.log q +
            2 * Real.sqrt N * Real.log N

end FixedLayers.Major
