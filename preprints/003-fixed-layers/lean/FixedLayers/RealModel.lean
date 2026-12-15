module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# The arithmetic feasibility problem

The source consists of all primes below the target. Each divisor may use a
different interval and progression. The uniform weight bound precedes all
three accuracy parameters.
-/

@[expose] public section

noncomputable section
open Finset Filter
namespace FixedLayers

def row (N d l u q h : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ p ∈ range N, if p.Prime ∧ l ≤ p ∧ p ≤ u ∧ p % q = h ∧ d ∣ N - p
    then w p - 1 else 0

def RowsAt (N D Q : ℕ) (w : ℕ → ℝ) (R : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, (∀ d ∈ Icc 1 D, 0 ≤ e d ∧ ∀ l u q h : ℕ,
    1 ≤ q → q ≤ Q → h < q → |row N d l u q h w| ≤ e d) ∧
    ∑ d ∈ Icc 1 D, e d ≤ R

def Admissible (K N : ℕ) (C : ℝ) (w : ℕ → ℝ) : Prop :=
  ∀ p < N, p.Prime → 0 ≤ w p ∧ w p ≤ C ∧
    ((N-p).Prime → w p = 0) ∧ (K < (N-p).primeFactorsList.length → w p = 1)

def targets (Y : ℝ) : Finset ℕ :=
  (range ⌈2*Y⌉₊).filter fun N => Even N ∧ Y ≤ (N : ℝ) ∧ (N : ℝ) < 2*Y

def Typically (J : ℝ) (P : ℝ → ℕ → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop, ∃ S : Finset ℕ,
    (S.card : ℝ) ≤ c * Y / Real.log Y ^ J ∧
    ∀ N ∈ targets Y, N ∉ S → P Y N

def level (N : ℕ) (θ : ℝ) : ℕ := ⌊(N : ℝ) ^ θ⌋₊

def period (N : ℕ) (B : ℝ) : ℕ := ⌊Real.log N ^ B⌋₊

def Arithmetic (K : ℕ) (θ : ℝ) : Prop :=
  θ ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ C : ℝ, 0 < C ∧
  ∀ A B J : ℝ, 0 < A → 0 < B → 0 < J →
  ∃ c : ℝ, 0 < c ∧ Typically J (fun Y N =>
    ∃ w, Admissible K N C w ∧
      RowsAt N (level N θ) (period N B) w (c * Y / Real.log Y ^ A))

def singularSeries (N : ℕ) : ℝ :=
  2 * (∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p.val : ℝ) - 1)^2)) *
    ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)

def goldbachScale (N : ℕ) : ℝ :=
  singularSeries N * N / Real.log N ^ 2

/-- The quantitative obstruction above the threshold uses only ordinary intervals. -/
def TypicalLoss (K : ℕ) (θ : ℝ) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ c : ℝ, 0 < c ∧ ∀ J : ℝ, 0 < J →
    Typically J (fun _ N => ∀ w, Admissible K N C w →
      ¬ RowsAt N (level N θ) 1 w (c * goldbachScale N))

end FixedLayers
