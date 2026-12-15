module

public import FixedLayers.TransferProfile
public import FixedLayers.TransferStatement
public import FixedLayers.ExclusionBridge

/-! # Precisely stated major and minor arc estimates

Both predicates concern the same unrestricted prime tuples. Their combination
uses Dirichlet approximation with the denominator cutoff in MinorEstimate.
-/

@[expose] public section
noncomputable section
open Finset Filter
namespace FixedLayers.Transfer
open Exclusion

def primeTuples (Z j : ℕ) : Finset (Fin j → ℕ) :=
  Fintype.piFinset fun _ => (Icc 1 Z).filter Nat.Prime

/-- One fixed list of primes representing the divisor, in arbitrary order. -/
def Marks {r : ℕ} (d : ℕ) (a : Fin r → ℕ) : Prop :=
  (∀ i, (a i).Prime) ∧ ∏ i, a i = d

def tupleValue (F : Factors) {r j : ℕ} (d : ℕ) (a : Fin r → ℕ)
    (t : Fin j → ℕ) : ℝ :=
  F (r+j) (coord (d * ∏ i, t i) ∘ Fin.append a t)

/-- The free primes are unrestricted except for the product interval.
In particular there is no mutual coprimality constraint in this sum. -/
def orderedSum (K : ℕ) (F : Factors) {r : ℕ} (d R Z : ℕ)
    (a : Fin r → ℕ) (ξ : ℝ) : ℂ :=
  ∑ j ∈ Icc 1 (K-r),
    (∑ t ∈ primeTuples Z j with (∏ i, t i) ∈ Ioc R Z,
      (tupleValue F d a t : ℂ) * exponential ξ (∏ i, t i)) / (j.factorial : ℂ)

def lowerCut (Y T : ℝ) (d : ℕ) : ℕ :=
  ⌊Y / Real.log Y ^ (T+3) / d⌋₊

def upperCut (Y : ℝ) (d : ℕ) : ℕ :=
  (⌈2*Y⌉₊ - 1) / d

def MajorEstimate (K : ℕ) (θ : ℝ) (F : ℝ → Factors) : Prop :=
  ∀ T L : ℝ, 0 < T → 0 < L → ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop,
    ∀ d ∈ Icc 1 (level ⌈2*Y⌉₊ θ), Squarefree d →
    ∀ r < K, ∀ a : Fin r → ℕ, Marks d a →
    ∀ ξ : ℝ, ∀ s : ℤ, ∀ q : ℕ, 0 < q → Nat.Coprime s.natAbs q →
    (q : ℝ) ≤ Real.log Y ^ L →
    |ξ - (s : ℝ)/q| ≤ 2 * Real.log Y ^ L / (q * (2*Y/d)) →
      ‖orderedSum K (F Y) d (lowerCut Y T d) (upperCut Y d) a ξ‖ ≤
        c * (2*Y/d) / Real.log Y ^ T

def MinorEstimate (K : ℕ) (θ : ℝ) (F : ℝ → Factors) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ L c : ℝ, 0 < L ∧ 0 < c ∧ ∀ᶠ Y : ℝ in atTop,
    ∀ d ∈ Icc 1 (level ⌈2*Y⌉₊ θ), Squarefree d →
    ∀ r < K, ∀ a : Fin r → ℕ, Marks d a →
    ∀ ξ : ℝ, ∀ s : ℤ, ∀ q : ℕ, 0 < q → Nat.Coprime s.natAbs q →
    Real.log Y ^ L < (q : ℝ) → (q : ℝ) ≤ (2*Y/d) / Real.log Y ^ L →
    |ξ - (s : ℝ)/q| ≤ 1 / (q : ℝ)^2 →
      ‖orderedSum K (F Y) d (lowerCut Y T d) (upperCut Y d) a ξ‖ ≤
        c * (2*Y/d) / Real.log Y ^ T

end FixedLayers.Transfer

