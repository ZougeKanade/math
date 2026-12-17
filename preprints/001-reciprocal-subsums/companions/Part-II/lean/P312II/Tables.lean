module

public import P312II.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Tables and polynomial evaluation ranks for Part II. -/

@[expose] public section

open scoped BigOperators Classical

namespace P312II

noncomputable section

/-- A table consists of a finite set of prime columns, a finite set of integer
labels, and integer entries indexed by columns and labels. -/
structure TableData where
  P : Finset ℕ
  Q : Finset ℕ
  v : ℕ → ℕ → ℤ
  deriving DecidableEq

/-- Admissibility of a table at parameters `x,y` (Definition 2.1). -/
def TableData.Admissible (T : TableData) (x y : ℝ) : Prop :=
  T.P.Nonempty ∧ T.Q.Nonempty ∧
  (T.P.card : ℝ) ≤ x ^ 2 ∧
  (∀ p ∈ T.P, p.Prime ∧ Real.exp y ≤ (p : ℝ)) ∧
  (∀ q ∈ T.Q, 0 ≤ q ∧ (q : ℝ) ≤ Real.exp (4 * x)) ∧
  (∀ p ∈ T.P, ∀ q ∈ T.Q,
    (T.v p q : ℤ) ≡ (q : ℤ) [ZMOD (p : ℤ)] ∧
    (T.v p q).natAbs ≤ ⌊x ^ 4⌋₊)

@[simp] lemma TableData.admissible_P {T : TableData} {x y : ℝ}
    (h : T.Admissible x y) : T.P.Nonempty := h.1
@[simp] lemma TableData.admissible_Q {T : TableData} {x y : ℝ}
    (h : T.Admissible x y) : T.Q.Nonempty := h.2.1
@[simp] lemma TableData.admissible_cardP {T : TableData} {x y : ℝ}
    (h : T.Admissible x y) : (T.P.card : ℝ) ≤ x ^ 2 := h.2.2.1
@[simp] lemma TableData.admissible_prime {T : TableData} {x y : ℝ}
    (h : T.Admissible x y) {p : ℕ} (hp : p ∈ T.P) : p.Prime := (h.2.2.2.1 p hp).1
@[simp] lemma TableData.admissible_col {T : TableData} {x y : ℝ}
    (h : T.Admissible x y) {p : ℕ} (hp : p ∈ T.P) : Real.exp y ≤ (p : ℝ) :=
  (h.2.2.2.1 p hp).2
@[simp] lemma TableData.admissible_row {T : TableData} {x y : ℝ}
    (h : T.Admissible x y) {q : ℕ} (hq : q ∈ T.Q) :
    0 ≤ q ∧ (q : ℝ) ≤ Real.exp (4 * x) := h.2.2.2.2.1 q hq
@[simp] lemma TableData.admissible_entry {T : TableData} {x y : ℝ}
    (h : T.Admissible x y) {p q : ℕ} (hp : p ∈ T.P) (hq : q ∈ T.Q) :
    (T.v p q : ℤ) ≡ (q : ℤ) [ZMOD (p : ℤ)] ∧
    (T.v p q).natAbs ≤ ⌊x ^ 4⌋₊ := h.2.2.2.2.2 p hp q hq

/-- The table parameter `a(T)=log |Q|`. -/
def tableA (T : TableData) : ℝ := Real.log (T.Q.card : ℝ)

lemma tableA_nonneg {T : TableData} {x y : ℝ} (h : T.Admissible x y) :
    0 ≤ tableA T := by
  rw [tableA]
  apply Real.log_nonneg
  exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr h.2.1)

lemma tableA_le_log_card (T : TableData) :
    tableA T ≤ Real.log (T.Q.card : ℝ) := le_rfl

/-- The columns of a table, as a type. -/
abbrev Col (T : TableData) := T.P

/-- Evaluation of a polynomial at the residue point of a column. -/
noncomputable def evalAt (T : TableData) (p : ℕ) (f : MvPolynomial T.Q ℚ) : ℚ :=
  MvPolynomial.eval (fun q : T.Q => (T.v p q.val : ℚ)) f

/-- Evaluation map from degree `≤ d` polynomials to vectors on a column set `I`. -/
noncomputable def evalMap (T : TableData) (I : Finset ℕ) (d : ℕ) :
    (MvPolynomial.restrictTotalDegree T.Q ℚ d) →ₗ[ℚ] (I → ℚ) :=
  LinearMap.pi (fun p : I =>
    (MvPolynomial.aeval (R := ℚ) (fun q : T.Q => (T.v p.val q.val : ℚ))).toLinearMap.comp
      (MvPolynomial.restrictTotalDegree T.Q ℚ d).subtype)

/-- `H_d(I)`: rank over `ℚ` of the evaluation vectors on the columns `I`. -/
noncomputable def Hd (T : TableData) (I : Finset ℕ) (d : ℕ) : ℕ :=
  Module.finrank ℚ (LinearMap.range (evalMap T I d))

/-- Shorthand for the rank on all columns of the table. -/
noncomputable def H (T : TableData) (d : ℕ) : ℕ := Hd T T.P d

end

end P312II