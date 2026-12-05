module

public import P312.DivisorDef
public import P312.Bands
public import P312.Interval
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace P312.Composite
open Finset
noncomputable section

def Y (i : ℕ) : ℝ := Real.log (2 * ((2:ℕ)^i : ℕ))
def beta (x y : ℝ) := Real.exp 8 * x / y
def lam (x y : ℝ) := Real.log (beta x y)
def cut (x y : ℝ) := y / (1000 * lam x y)
def ratio (P u : ℕ) : ℝ := 2 * (u:ℝ) / P
def height (x : ℝ) : ℕ := ⌊x / Real.log 2⌋₊ + 1

def Hits (a b : ℝ) (n : ℕ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ a ≤ q ∧ (q:ℝ) ≤ b ∧ n ∣ q

/-- A dyadic cell after the common interval has been chosen. If the
relative weight is large, retain the full cell without requesting coverage. -/
structure Group (D x : ℝ) (P u : ℕ) (F : Finset ℕ) : Prop where
  pp : 0 < P
  up : 0 < u
  small : (P:ℝ) < Real.exp x
  square : (u:ℝ)^2 < 2 * P
  members : ∀ n ∈ F, P ≤ n ∧ n < 2*P ∧ Rough u n ∧ ¬ n.Prime ∧ 2 ≤ n
  covered : ratio P u * x ≤ 1 →
    ∃ a b : ℝ, b ≤ Real.exp (3*x) ∧ b-a ≤ D * Real.sqrt (x/ratio P u) ∧
      ∀ n ∈ F, Hits a b n

def CellBound (D x : ℝ) (cost : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, j ≤ i → 0 ≤ cost i j ∧
    ∀ F : Finset ℕ, Group D x (2^i) (2^j) F →
      ratio (2^i) (2^j) * F.card ≤ cost i j

def Budget : Prop :=
  ∀ D : ℝ, 0 < D → ∃ C X : ℝ, 0 < C ∧ ∀ x : ℝ, X ≤ x →
    ∃ cost, CellBound D x cost ∧
      (∑ i ∈ range (height x), ∑ j ∈ range (i+1), cost i j) ≤ C*x

theorem Y_eq (i : ℕ) : Y i = ((i:ℝ)+1) * Real.log 2 := by
  simp only [Y,Nat.cast_pow,Nat.cast_ofNat]
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  ring

theorem log2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem below_height {n : ℕ} {x : ℝ} (hn : n ≠ 0) (hx : (n:ℝ) < Real.exp x) :
    Nat.log 2 n < height x := by
  have hl : (2:ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn
  have h := Real.log_lt_log (by positivity) (hl.trans_lt hx)
  rw [Real.log_pow,Real.log_exp] at h
  exact Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ log2pos).mpr h.le))

theorem height_le {x : ℝ} (hx : 1 ≤ x) :
    (height x : ℝ) ≤ (1 / Real.log 2 + 1)*x := by
  have hl := log2pos
  have ht := Nat.floor_le (show 0 ≤ x / Real.log 2 by
    exact div_nonneg (by linarith) hl.le)
  unfold height
  push_cast
  rw [add_mul,div_mul_eq_mul_div,one_mul]
  linarith

end
end P312.Composite
