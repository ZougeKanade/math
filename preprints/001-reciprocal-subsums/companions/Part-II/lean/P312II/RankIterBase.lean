module

public import P312II.IterArith
public import P312II.ConstantCols

/-! Levels for the rank-iteration induction and the base estimate H_1 >= 4. -/

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section

/-- A table is at level i for the fixed parameters (x,y,T0,a0). -/
def Level (x y : ℝ) (T0 a0 : ℝ) (i : ℕ) (S : TableData) : Prop :=
  S.Admissible x y ∧ (2 : ℝ) ^ i * T0 ≤ (S.P.card : ℝ) ∧
    (2 : ℝ) ^ i * a0 ≤ tableA S

lemma Level.admissible {x y : ℝ} {T0 a0 : ℝ} {i : ℕ} {S : TableData}
    (h : Level x y T0 a0 i S) : S.Admissible x y := h.1

lemma one_le_two_pow (i : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)

lemma level_Hd_one_ge_four (S : TableData) {x y T0 a0 : ℝ} {i : ℕ}
    (hS : Level x y T0 a0 i S) (hx : 1 < x) (hy : 0 < y) (hL : 2 ≤ L x)
    (ha0 : 20 * L x ≤ a0) (hT0 : (Nat.ceil (7 * (x / y)) : ℝ) ≤ T0) :
    (4 : ℝ) ≤ (Hd S S.P 1 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hy
  have hLpos : 0 < L x := by linarith
  have hT0pos : 0 < T0 := by
    have hle := Nat.le_ceil (7 * (x / y))
    have hpos : (0 : ℝ) < 7 * (x / y) := by positivity
    linarith
  have ha0nonneg : 0 ≤ a0 := by linarith
  have hpow1 := one_le_two_pow i
  have hcard : 7 * (x / y) ≤ (S.P.card : ℝ) := by
    calc 7 * (x / y) ≤ (Nat.ceil (7 * (x / y)) : ℝ) := Nat.le_ceil _
      _ ≤ T0 := hT0
      _ ≤ (2 : ℝ) ^ i * T0 := le_mul_of_one_le_left hT0pos.le hpow1
      _ ≤ (S.P.card : ℝ) := hS.2.1
  have htable : a0 ≤ tableA S := by
    have h := le_mul_of_one_le_left ha0nonneg hpow1
    exact h.trans hS.2.2
  have htab := tableA_le_five_mul_H hS.admissible hx hy
    (le_trans log_three_le_two hL) hcard
  have htab' : tableA S ≤ 5 * L x * (Hd S S.P 1 : ℝ) := by
    simpa [H] using htab
  have hden : (0 : ℝ) < 5 * L x := by linarith
  have h4 : (4 : ℝ) ≤ a0 / (5 * L x) := by
    rw [le_div_iff₀ hden]
    nlinarith
  have hdiv : a0 / (5 * L x) ≤ (Hd S S.P 1 : ℝ) := by
    rw [div_le_iff₀ hden]
    nlinarith
  linarith


lemma level_Hd_one_ge_a0_div (S : TableData) {x y T0 a0 : ℝ} {i : ℕ}
    (hS : Level x y T0 a0 i S) (hx : 1 < x) (hy : 0 < y) (hL : 2 ≤ L x)
    (ha0 : 20 * L x ≤ a0) (hT0 : (Nat.ceil (7 * (x / y)) : ℝ) ≤ T0) :
    a0 / (5 * L x) ≤ (Hd S S.P 1 : ℝ) := by
  have hLpos : 0 < L x := by linarith
  have hT0pos : 0 < T0 := by
    have hle := Nat.le_ceil (7 * (x / y))
    have hpos : (0 : ℝ) < 7 * (x / y) := by positivity
    linarith
  have ha0nonneg : 0 ≤ a0 := by linarith
  have hpow1 := one_le_two_pow i
  have hcard : 7 * (x / y) ≤ (S.P.card : ℝ) := by
    calc 7 * (x / y) ≤ (Nat.ceil (7 * (x / y)) : ℝ) := Nat.le_ceil _
      _ ≤ T0 := hT0
      _ ≤ (2 : ℝ) ^ i * T0 := le_mul_of_one_le_left hT0pos.le hpow1
      _ ≤ (S.P.card : ℝ) := hS.2.1
  have htable : a0 ≤ tableA S := by
    have h := le_mul_of_one_le_left ha0nonneg hpow1
    exact h.trans hS.2.2
  have htab := tableA_le_five_mul_H hS.admissible hx hy
    (le_trans log_three_le_two hL) hcard
  have htab' : tableA S ≤ 5 * L x * (Hd S S.P 1 : ℝ) := by
    simpa [H] using htab
  have hden : (0 : ℝ) < 5 * L x := by linarith
  rw [div_le_iff₀ hden]
  nlinarith

end
end P312II
