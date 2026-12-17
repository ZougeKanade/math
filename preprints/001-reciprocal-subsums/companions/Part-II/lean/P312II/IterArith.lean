module

public import P312II.RankNumerics
public import P312II.IterDeg
public import P312II.ShrinkTable

/-! Arithmetic lemmas used by the rank-iteration argument. -/

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section

lemma iterDeg_mono {x : ℝ} (hL : 1 ≤ L x) {i j : ℕ} (hij : i ≤ j) :
    iterDeg x i ≤ iterDeg x j := by
  have hLpos : 0 < L x := by linarith
  induction j with
  | zero =>
      have : i = 0 := Nat.eq_zero_of_le_zero hij
      subst this
      rfl
  | succ j ih =>
      by_cases hle : i ≤ j
      · have hprev := ih hle
        have hstep : iterDeg x j ≤ iterDeg x (j + 1) := by
          rw [iterDeg_succ]
          have hd1 := iterDeg_pos hLpos j
          have hdR : (1 : ℝ) ≤ (iterDeg x j : ℝ) := by exact_mod_cast hd1
          have hLe : (iterDeg x j : ℝ) ≤ 10000 * L x * (iterDeg x j : ℝ) := by
            nlinarith
          have hle2 : (iterDeg x j : ℝ) ≤ (Nat.ceil (10000 * L x * (iterDeg x j : ℝ)) : ℝ) :=
            hLe.trans (Nat.le_ceil _)
          exact_mod_cast hle2
        exact hprev.trans hstep
      · have : i = j + 1 := by omega
        subst this
        rfl

lemma log_two_bounds : Real.log 2 ≤ 7 / 10 ∧ (69 / 100 : ℝ) < Real.log 2 := by
  refine ⟨?_, ?_⟩
  · have h := Real.log_two_lt_d9
    norm_num1 at h ⊢
    linarith [h]
  · have h := Real.log_two_gt_d9
    norm_num1 at h ⊢
    linarith [h]

lemma hash_bound {x : ℝ} (hx : 1 ≤ x) (hL : 1 ≤ L x) :
    4 * (x ^ 2) ^ 2 < (2 : ℝ) ^ (Nat.ceil (10 * L x)) := by
  have hlog2 := log_two_bounds
  have hceil : 10 * L x ≤ (Nat.ceil (10 * L x) : ℝ) := Nat.le_ceil _
  have hposL : 0 < L x := by linarith
  have hpos4 : 0 < 4 * (x ^ 2) ^ 2 := by positivity
  apply (Real.log_lt_log_iff hpos4 (by positivity)).mp
  have hLeft : Real.log (4 * (x ^ 2) ^ 2) = 2 * Real.log 2 + 4 * L x := by
    have h4log : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have h : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h, Real.log_pow]
      norm_num
    have hlsq : Real.log (x ^ 2) = 2 * Real.log x := by
      rw [Real.log_pow]
      norm_num
    have hx4 : Real.log ((x ^ 2) ^ 2) = 4 * Real.log x := by
      rw [Real.log_pow, hlsq]
      ring
    rw [Real.log_mul (by norm_num) (by positivity), h4log, hx4]
    rw [L]
  have hRight : Real.log ((2 : ℝ) ^ (Nat.ceil (10 * L x))) =
      (Nat.ceil (10 * L x) : ℝ) * Real.log 2 := by
    rw [Real.log_pow]
  rw [hLeft, hRight]
  have hmain : 2 * Real.log 2 + 4 * L x < 10 * L x * Real.log 2 := by
    nlinarith [hlog2.1, hlog2.2, hL]
  have hmul : 10 * L x * Real.log 2 ≤ (Nat.ceil (10 * L x) : ℝ) * Real.log 2 := by
    exact mul_le_mul_of_nonneg_right hceil (by linarith [hlog2.2])
  linarith

lemma shrinkE_le_real (r h : ℕ) (hr : 0 < r) :
    (shrinkE r h : ℝ) ≤ 40 * (1 + (h : ℝ) / (r : ℝ)) := by
  have hh := Nat.cast_div_le (α := ℝ) (m := 40 * (r + h)) (n := r)
  have hh' : (shrinkE r h : ℝ) ≤ ((40 * (r + h) : ℕ) : ℝ) / (r : ℝ) := by
    simpa [shrinkE] using hh
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  calc (shrinkE r h : ℝ) ≤ ((40 * (r + h) : ℕ) : ℝ) / (r : ℝ) := hh'
    _ = 40 * (1 + (h : ℝ) / (r : ℝ)) := by
      push_cast
      field_simp

lemma shrink_params {x : ℝ} (hx : 1 ≤ x) (hL : 1 ≤ L x) (d : ℕ) (hd : 1 ≤ d) :
    let u := Nat.ceil (10 * L x)
    let M := Nat.ceil (100 * (d : ℝ) * L x)
    4 * (x ^ 2) ^ 2 < (2 : ℝ) ^ u ∧
      100 * (d : ℝ) * L x ≤ (M : ℝ) ∧
      (0 : ℝ) < 2 * ((M : ℝ) + (u : ℝ)) ∧
      d + 2 * (M + u) ≤ Nat.ceil (10000 * L x * (d : ℝ)) := by
  intro u M
  have hlog2 := log_two_bounds
  have hx0 : 0 < x := by linarith
  have hLpos : 0 < L x := by linarith
  have hu0 : 0 ≤ u := Nat.zero_le _
  refine ⟨hash_bound hx hL, Nat.le_ceil _, ?_, ?_⟩
  · have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hMlower : (100 : ℝ) ≤ (M : ℝ) := by
      have := Nat.le_ceil (100 * (d : ℝ) * L x)
      nlinarith
    have huR : (0 : ℝ) ≤ (u : ℝ) := by positivity
    have hMuR : (0 : ℝ) < (M : ℝ) + (u : ℝ) := by linarith
    have hmult := mul_pos (by norm_num : (0 : ℝ) < 2) hMuR
    simpa [Nat.cast_add] using hmult
  · have hMlt : (M : ℝ) < 100 * (d : ℝ) * L x + 1 := by
      exact Nat.ceil_lt_add_one (by positivity)
    have hult : (u : ℝ) < 10 * L x + 1 := by
      exact Nat.ceil_lt_add_one (by positivity)
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hDR : (d : ℝ) + 2 * ((M : ℝ) + (u : ℝ)) ≤ 10000 * L x * (d : ℝ) := by
      nlinarith
    have hceil : 10000 * L x * (d : ℝ) ≤ (Nat.ceil (10000 * L x * (d : ℝ)) : ℝ) := Nat.le_ceil _
    have hgoalR : ((d + 2 * (M + u) : ℕ) : ℝ) ≤ (Nat.ceil (10000 * L x * (d : ℝ)) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hgoalR

end
end P312II
