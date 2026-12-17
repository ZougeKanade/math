import P312III.Defs
import P312III.Elementary
import Mathlib.Data.List.Permutation

set_option linter.unusedVariables false

@[expose] public section

namespace P312III

open Finset

noncomputable section

/-! ## Theorem 1 -/

/-- All orderings of a finite set, as lists. -/
def orderings (E : Finset ℕ) : Finset (List ℕ) :=
  (E.sort (· ≤ ·)).permutations.toFinset

/-- Deletion of at most `ε m` terms from the first `m` terms of an ordering. -/
def deletionOK (m : ℕ) (ε : ℝ) (l : List ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ (l.take m).toFinset ∧
    (((l.take m).toFinset.card : ℝ) - (S.card : ℝ) ≤ ε * (m : ℝ))

/-- The approximation conclusion for one ordering at one length `m`. -/
def GoodAt (P : ℝ) (c : ℝ) (m : ℕ) (ε : ℝ) (l : List ℕ) : Prop :=
  ∀ S : Finset ℕ, deletionOK m ε l S → ∀ τ : ℝ,
    1 / 2 ≤ τ → τ ≤ 3 / 2 →
    ∃ a : ℕ → ℕ,
      (∀ p ∈ S, a p ≤ ⌊2 * (p : ℝ) / (m : ℝ)⌋₊) ∧
      τ - P ^ (-(c * (m : ℝ))) < recipSumNat S a ∧
      recipSumNat S a < τ

/-- Probability that a uniform random ordering fails at length `m`, allowing
all deletions of at most `ε m` terms and all targets. -/
def failureProb (E : Finset ℕ) (P c : ℝ) (m : ℕ) (ε : ℝ) : ℝ := by
  classical
  exact (((orderings E).filter fun l => ¬ GoodAt P c m ε l).card : ℝ) /
    ((orderings E).card : ℝ)

/-- Theorem 1 (robust approximation), including its uniform failure probability. -/
def Thm1 : Prop :=
  ∀ C0 : ℝ, 0 < C0 →
    ∃ c : ℝ, 0 < c ∧ ∃ c' : ℝ, 0 < c' ∧ ∃ ε : ℝ, 0 < ε ∧
      ∃ m0 N0 : ℕ, 1 ≤ N0 ∧
        ∀ N : ℕ, N0 ≤ N → ∀ E : Finset ℕ, E.card = N →
          (∀ p ∈ E, p.Prime) → ∀ P : ℕ, P ∈ E → (∀ p ∈ E, P ≤ p) →
            (N : ℝ) ≤ (P : ℝ) →
            (∃ l : List ℕ, l.Nodup ∧ l.toFinset = E ∧ l.length = N ∧
              ∀ m : ℕ, m0 ≤ m → (m : ℝ) ≤ C0 * Real.sqrt (N : ℝ) →
                GoodAt (P : ℝ) c m ε l) ∧
            (∀ m : ℕ, m0 ≤ m → (m : ℝ) ≤ C0 * Real.sqrt (N : ℝ) →
              failureProb E (P : ℝ) c m ε ≤ Real.exp (-(c' * (m : ℝ))))

/-! ## Theorem 2 -/

/-- Theorem 2 (uniform concentration bound) with one support for all centres and
all fixed `B`; the factor `2 x^B` is absorbed into the manuscript's `o(1)`. -/
def Thm2 (a : ℝ) : Prop :=
  0 ≤ a → a < 1 / 2 - delta →
    ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ E : Finset ℕ,
      Config x E →
      ∃ S : Finset ℕ, S ⊆ E ∧ S.card = m2 x ∧
        ∀ B : ℝ, 0 ≤ B → ∀ z : ℝ,
          boxProb x a S (x ^ B * eta x) z ≤
            2 * x ^ B * Real.exp (-(theta a - ε) * x)

/-- The greedy-separation corollary of Theorem 2. -/
def Thm2Greedy (a : ℝ) : Prop :=
  0 ≤ a → a < 1 / 2 - delta → 0 < theta a →
    ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ E : Finset ℕ,
      Config x E →
      ∃ S : Finset ℕ, S ⊆ E ∧ S.card = m2 x ∧
        ∃ A : Finset (S → ℕ), A ⊆ box x a S ∧
          Real.exp ((theta a - ε) * x) ≤ (A.card : ℝ) ∧
          ∀ u ∈ A, ∀ v ∈ A, u ≠ v → eta x < |boxSum S u - boxSum S v|

/-! ## Theorem 3 -/

/-- The `o(1)` clause for the logarithm of the progression count. -/
def APLogCount (b : ℝ) (Q : ℕ) (x : ℝ) : Prop :=
  let m : ℕ := ⌊b * x / Real.log (Q : ℝ)⌋₊
  |((m : ℝ) * Real.log (Q : ℝ)) - b * x| ≤ Real.log (Q : ℝ)

/-- Separation and mass bound for one progression product. -/
def APProductGood (x : ℝ) (b : ℝ) (B : ℝ) (Q : ℕ) (E : Finset ℕ) : Prop :=
  let m : ℕ := ⌊b * x / Real.log (Q : ℝ)⌋₊
  ∃ S : Finset ℕ, S ⊆ E ∧ S.card = m ∧
    ∃ w : ℕ → ℕ,
      (∀ p ∈ S, 1 ≤ w p ∧ w p ≤ apStepCap x m Q p) ∧
      (∀ j j' : ℕ → ℕ,
        (∀ p ∈ S, j p < Q) → (∀ p ∈ S, j' p < Q) →
        (∃ p ∈ S, j p ≠ j' p) →
        x ^ B * eta x < |apSum S w j - apSum S w j'|) ∧
      (∀ j : ℕ → ℕ, (∀ p ∈ S, j p < Q) →
        apSum S w j ≤ (L x) ^ (-(2 : ℝ)))

/-- Theorem 3 (arithmetic progressions). -/
def Thm3 (b : ℝ) : Prop :=
  0 < b → b < theta 0 →
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ B : ℝ, 0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ E : Finset ℕ, Config x E →
        APProductGood x b B Q E ∧ APLogCount b Q x

/-! ## Theorem 4 -/

/-- `k` is the first stopping index of `l` for the product `V ≥ e^x`. -/
def FirstStop (x : ℝ) (l : List ℕ) (k : ℕ) : Prop :=
  k ≤ l.length ∧
    (∀ j : ℕ, j < k → V x (l.take j).toFinset < Real.exp x) ∧
    Real.exp x ≤ V x (l.take k).toFinset

/-- Pairwise separation of the full coefficient box on an index set `I`. -/
def BoxSeparated (x : ℝ) (I : Finset ℕ) : Prop :=
  ∀ a b : I → ℕ,
    (∀ p : I, a p ≤ H x (p : ℕ)) → (∀ p : I, b p ≤ H x (p : ℕ)) →
    a ≠ b → Dstar x * eta x < |coeffHSum I a - coeffHSum I b|

/-- Theorem 4 (consecutive coefficients), including the small-coordinate-set
separation consequence from (1.5). -/
def Thm4 : Prop :=
  ∀ C1 : ℝ, 0 < C1 →
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ E : Finset ℕ,
      Config x E → (∀ p ∈ E, Real.log (p : ℝ) ≤ C1 * (L x) ^ 2) →
      ∃ l : List ℕ, l.Nodup ∧ l.toFinset = E ∧
        ∃ k : ℕ, FirstStop x l k ∧
          let S : Finset ℕ := (l.take k).toFinset
          S.card ≤ b0 x ∧ x ≤ Real.log (V x S) ∧
            Real.log (V x S) ≤ x + C * (L x) ^ 2 ∧
            NoShortDiff x S ∧
            (∀ I : Finset ℕ, I ⊆ S → (I.card : ℝ) ≤ beta * (S.card : ℝ) →
              BoxSeparated x I)

/-- The `(β+o(1))x` size clause for the consecutive-coefficient box. -/
def Thm4LogCount : Prop :=
  ∀ C1 : ℝ, 0 < C1 → ∀ ε : ℝ, 0 < ε →
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ E : Finset ℕ,
      Config x E → (∀ p ∈ E, Real.log (p : ℝ) ≤ C1 * (L x) ^ 2) →
      ∃ l : List ℕ, l.Nodup ∧ l.toFinset = E ∧
        ∃ k : ℕ, FirstStop x l k ∧
          let S : Finset ℕ := (l.take k).toFinset
          ∀ I : Finset ℕ, I ⊆ S → I.card = ⌊beta * (S.card : ℝ)⌋₊ →
            |Real.log (∏ p ∈ I, ((H x p + 1 : ℕ) : ℝ)) - beta * x| ≤ ε * x

/-- Collision rate of the full consecutive-coefficient box on `S`. -/
def WholeBoxRate (x : ℝ) (S : Finset ℕ) : ℝ :=
  let B : Finset (S → ℕ) := Fintype.piFinset fun p : S => Finset.range (H x (p : ℕ) + 1)
  let pairs : Finset ((S → ℕ) × (S → ℕ)) :=
    (B.product B).filter fun uv =>
      |coeffHSum S uv.1 - coeffHSum S uv.2| ≤ eta x
  (pairs.card : ℝ) / (V x S : ℝ)

/-- The whole-box collision consequence at the end of Section 6. -/
def Thm4WholeBox : Prop :=
  ∀ C1 : ℝ, 0 < C1 → ∀ ε : ℝ, 0 < ε →
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ E : Finset ℕ,
      Config x E → (∀ p ∈ E, Real.log (p : ℝ) ≤ C1 * (L x) ^ 2) →
      ∃ l : List ℕ, l.Nodup ∧ l.toFinset = E ∧
        ∃ k : ℕ, FirstStop x l k ∧
          let S : Finset ℕ := (l.take k).toFinset
          ∃ J : Finset ℕ, J ⊆ S ∧
            J.card = ⌈(1 - beta) * (S.card : ℝ)⌉₊ ∧
            WholeBoxRate x S ≤ Real.exp ((1 - beta + ε) * x)

end

end P312III
