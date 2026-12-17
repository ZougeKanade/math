import P312.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Part III definitions

This file fixes the notation of the revised 12 December 2026 manuscript
`companions/Part-III/Manuscript.md`.  We work with finite sets of distinct
primes, explicit integer coefficient boxes, and finite sums of reciprocal
integers.  Statistical statements are expressed as exact finite cardinality
ratios, so no probability-space conventions enter the definitions.
-/

@[expose] public section

namespace P312III

open Finset

noncomputable section

/-- The fixed exponent increment `δ = 10^{-5}` of (1.2). -/
def delta : ℝ := (1 : ℝ) / 100000

/-- Natural logarithm, abbreviated as in the manuscript. -/
def L (x : ℝ) : ℝ := Real.log x

/-- Exponential separation scale `η = e^{-x}`. -/
def eta (x : ℝ) : ℝ := Real.exp (-x)

/-- The sample size `N = ceil(ceil(x^{2-δ}) / L)` of (1.2). -/
def N (x : ℝ) : ℕ :=
  ⌈((⌈x ^ (2 - delta)⌉₊ : ℝ) / L x)⌉₊

/-- The exponent function `θ(a)`. -/
def theta (a : ℝ) : ℝ := 1 - (delta + a) / (1 / 2 - delta - a)

/-- The scale `λ(a) = x^{-a} L^{-2}`. -/
def lam (x a : ℝ) : ℝ := x ^ (-a) / (L x) ^ 2

/-- The number of primes `m = ceil(100 x)` in Theorem 2. -/
def m2 (x : ℝ) : ℕ := ⌈100 * x⌉₊

/-- The reciprocal sum of a real coefficient vector supported on `S`. -/
def recipSum (S : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ p ∈ S, a p / (p : ℝ)

/-- The reciprocal sum of an integer coefficient vector on `S`. -/
def recipSumInt (S : Finset ℕ) (d : ℕ → ℤ) : ℝ :=
  ∑ p ∈ S, (d p : ℝ) / (p : ℝ)

/-- The hypothesis (1.2) on a real parameter `x` and a finite set `E` of primes. -/
def Config (x : ℝ) (E : Finset ℕ) : Prop :=
  0 < x ∧ (∀ p ∈ E, p.Prime) ∧ E.card = N x ∧
    ∀ p ∈ E, (N x : ℝ) * (L x) ^ 2 ≤ (p : ℝ)

/-- A real number set is `h`-separated if distinct members are strictly farther than `h`. -/
def Separated (h : ℝ) (A : Set ℝ) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, u ≠ v → h < |u - v|

/-- Closed interval of radius `h` around a centre `z`. -/
def closedInterval (h z : ℝ) : Set ℝ := {y : ℝ | |y - z| ≤ h}

/-- The coefficient cap `floor(λ p / m)` in Theorem 2. -/
def cap2 (x a : ℝ) (p : ℕ) : ℕ :=
  ⌊(lam x a * (p : ℝ)) / (m2 x : ℝ)⌋₊

/-- The product box `B_S` of Theorem 2, represented by functions on the subtype `S`. -/
def box (x a : ℝ) (S : Finset ℕ) : Finset (S → ℕ) :=
  Fintype.piFinset fun p : S => Finset.range (cap2 x a (p : ℕ) + 1)

/-- Reciprocal sum of a box element. -/
def boxSum (S : Finset ℕ) (u : S → ℕ) : ℝ :=
  ∑ p : S, (u p : ℝ) / ((p : ℕ) : ℝ)

/-- Exact finite probability that a uniformly random box element lies in `[z-h,z+h]`. -/
def boxProb (x a : ℝ) (S : Finset ℕ) (h z : ℝ) : ℝ :=
  (((box x a S).filter fun u => |boxSum S u - z| ≤ h).card : ℝ) /
    ((box x a S).card : ℝ)

/-- The arithmetic-progression coefficient cap of Theorem 3. -/
def apCap (x : ℝ) (b : ℝ) (Q p : ℕ) : ℕ :=
  ⌊(p : ℝ) / ((⌊b * x / Real.log (Q : ℝ)⌋₊ : ℝ) * (Q : ℝ) * (L x) ^ 2)⌋₊

/-- The arithmetic-progression step bound `floor(p/(m Q L^2))` with explicit `m`. -/
def apStepCap (x : ℝ) (m Q p : ℕ) : ℕ :=
  ⌊(p : ℝ) / ((m : ℝ) * (Q : ℝ) * (L x) ^ 2)⌋₊

/-- The separated sums of Theorem 3. -/
def apSum (S : Finset ℕ) (w j : ℕ → ℕ) : ℝ :=
  ∑ p ∈ S, (((j p * w p : ℕ) : ℝ) / (p : ℝ))

/-- `Q`-original arithmetic progression box on `S`. -/
def apBox (S : Finset ℕ) (Q : ℕ) : Finset (S → ℕ) :=
  Fintype.piFinset fun _ : S => Finset.range Q

/-- Coefficient cap `H_p = floor(p/(b_0 L^2))` in (1.4), with `b_0 = ceil(3x/L)`. -/
def b0 (x : ℝ) : ℕ := ⌈3 * x / L x⌉₊

def H (x : ℝ) (p : ℕ) : ℕ :=
  ⌊(p : ℝ) / ((b0 x : ℝ) * (L x) ^ 2)⌋₊

/-- `D_* = x^{10^{-6}}`. -/
def Dstar (x : ℝ) : ℝ := x ^ ((1 : ℝ) / 1000000)

/-- `β = 0.5714 = 2857/5000`. -/
def beta : ℝ := 2857 / 5000

/-- Product `V = ∏ (H_p + 1)` measuring the number of coefficient rows. -/
def V (x : ℝ) (S : Finset ℕ) : ℕ :=
  ∏ p ∈ S, (H x p + 1)

/-- Support of an integer vector restricted to `S`. -/
def suppIn (S : Finset ℕ) (d : ℕ → ℤ) : Finset ℕ :=
  S.filter fun p => d p ≠ 0

/-- Condition (1.5): there is no nonzero short integer difference on `S`. -/
def NoShortDiff (x : ℝ) (S : Finset ℕ) : Prop :=
  ∀ d : ℕ → ℤ,
    (suppIn S d).card ≤ beta * (S.card : ℝ) →
    (∀ p ∈ S, |(d p : ℝ)| ≤ Dstar x * (H x p : ℝ)) →
    |recipSumInt S d| ≤ Dstar x * eta x →
    ∀ p ∈ S, d p = 0

/-- The full coefficient box `0 ≤ a_p ≤ H_p` on a subset `I`. -/
def coeffBoxH (x : ℝ) (I : Finset ℕ) : Finset (I → ℕ) :=
  Fintype.piFinset fun p : I => Finset.range (H x (p : ℕ) + 1)

/-- Sum attached to a coefficient vector on `I`. -/
def coeffHSum (I : Finset ℕ) (a : I → ℕ) : ℝ :=
  ∑ p : I, (a p : ℝ) / ((p : ℕ) : ℝ)

/-! ### Section 7 sets and occupied intervals -/

/-- `α = x^{-2δ}`. -/
def alpha (x : ℝ) : ℝ := x ^ (-(2 * delta))

/-- The coefficient set `V_λ(E)` of Section 7. -/
def Vset (x : ℝ) (E : Finset ℕ) (l : ℝ) : Set ℝ :=
  {y : ℝ | ∃ a : ℕ → ℤ,
    (∑ p ∈ E, |(a p : ℝ)| / (p : ℝ)) ≤ l ∧
    (∀ p ∈ E, |(a p : ℝ)| / (p : ℝ) ≤ alpha x * l) ∧
    y = recipSumInt E a}

/-- The larger coefficient set `W_λ(E)` imposing only the total mass bound. -/
def Wset (_x : ℝ) (E : Finset ℕ) (l : ℝ) : Set ℝ :=
  {y : ℝ | ∃ a : ℕ → ℤ,
    (∑ p ∈ E, |(a p : ℝ)| / (p : ℝ)) ≤ l ∧
    y = recipSumInt E a}

/-- Number of half-open intervals `[j η, (j+1) η)` meeting a set `F`. -/
def occCount (h : ℝ) (F : Set ℝ) : ℕ :=
  Set.ncard {j : ℤ | ∃ y ∈ F, (j : ℝ) * h ≤ y ∧ y < ((j : ℝ) + 1) * h}

/-- Translates of a set by a real number. -/
def translate (v : ℝ) (F : Set ℝ) : Set ℝ := {y : ℝ | y - v ∈ F}

/-- Reciprocal sum of a natural coefficient vector. -/
def recipSumNat (S : Finset ℕ) (a : ℕ → ℕ) : ℝ :=
  ∑ p ∈ S, (a p : ℝ) / (p : ℝ)

/-- Avoidance condition (7.1): no bounded integer subsum lies in `(1-η, 1]`. -/
def Avoids (x : ℝ) (E : Finset ℕ) (b : ℕ → ℕ) : Prop :=
  ∀ a : ℕ → ℕ,
    (∀ p ∈ E, a p ≤ b p) →
    ¬ (1 - eta x < recipSumNat E a ∧ recipSumNat E a ≤ 1)

end
end P312III
