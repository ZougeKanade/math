module

public import P312II.Defs

/-! The recursively chosen degrees d_0=1 and d_{i+1}=ceil(10^4 L d_i). -/

@[expose] public section
open scoped BigOperators
namespace P312II
noncomputable section

def iterDeg (x : ℝ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => Nat.ceil (10000 * L x * (iterDeg x i : ℝ))

@[simp] lemma iterDeg_zero (x : ℝ) : iterDeg x 0 = 1 := rfl

@[simp] lemma iterDeg_succ (x : ℝ) (i : ℕ) :
    iterDeg x (i + 1) = Nat.ceil (10000 * L x * (iterDeg x i : ℝ)) := rfl

lemma iterDeg_pos {x : ℝ} (hL : 0 < L x) (i : ℕ) : 1 ≤ iterDeg x i := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [iterDeg_succ]
      have hd : (0 : ℝ) < (iterDeg x i : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one ih)
      apply Nat.one_le_ceil_iff.mpr
      positivity

lemma iterDeg_le_pow {x : ℝ} (hL : 1 ≤ L x) (i : ℕ) :
    (iterDeg x i : ℝ) ≤ (10001 * L x) ^ i := by
  have hLpos : 0 < L x := by linarith
  induction i with
  | zero => simp
  | succ i ih =>
      rw [iterDeg_succ]
      have hd : 1 ≤ iterDeg x i := iterDeg_pos hLpos i
      have hdR : (1 : ℝ) ≤ iterDeg x i := by exact_mod_cast hd
      have hle : (iterDeg x (i + 1) : ℝ) ≤ 10000 * L x * (iterDeg x i : ℝ) + 1 := by
        exact Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 10000 * L x * (iterDeg x i : ℝ)) |>.le
      have h1 : (1 : ℝ) ≤ L x * (iterDeg x i : ℝ) := by nlinarith
      have hle2 : 10000 * L x * (iterDeg x i : ℝ) + 1 ≤
          10001 * L x * (iterDeg x i : ℝ) := by nlinarith
      calc (iterDeg x (i + 1) : ℝ) ≤ 10001 * L x * (iterDeg x i : ℝ) := hle.trans hle2
        _ ≤ 10001 * L x * (10001 * L x) ^ i := by gcongr
        _ = (10001 * L x) ^ (i + 1) := by ring

lemma log10001_le_ten : Real.log 10001 ≤ 10 := by
  have hpos : (0 : ℝ) < 10001 := by norm_num
  have hle : (10001 : ℝ) ≤ 2 ^ 14 := by norm_num
  have hl2 : Real.log 2 ≤ 7 / 10 := by
    have h := Real.log_two_lt_d9
    norm_num1 at h ⊢
    linarith [h]
  calc Real.log 10001 ≤ Real.log (2 ^ 14 : ℝ) := Real.log_le_log hpos hle
    _ = 14 * Real.log 2 := by rw [Real.log_pow]; norm_num
    _ ≤ 10 := by nlinarith

lemma log_iterDeg_le {x : ℝ} (hL : 1 ≤ L x) (i : ℕ) :
    Real.log (iterDeg x i : ℝ) ≤ i * (ell x + 10) := by
  have hLpos : (0 : ℝ) < L x := by linarith
  induction i with
  | zero => simp
  | succ i ih =>
      have hdpos : (0 : ℝ) < (iterDeg x i : ℝ) := by
        have := iterDeg_pos hLpos i
        exact_mod_cast (lt_of_lt_of_le zero_lt_one this)
      have hle : (iterDeg x (i + 1) : ℝ) ≤ 10001 * L x * (iterDeg x i : ℝ) := by
        have hle0 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 10000 * L x * (iterDeg x i : ℝ))
        have hd : (1 : ℝ) ≤ iterDeg x i := by exact_mod_cast iterDeg_pos hLpos i
        have h1 : (1 : ℝ) ≤ L x * (iterDeg x i : ℝ) := by nlinarith
        rw [iterDeg_succ]
        nlinarith
      have hsuccpos : (0 : ℝ) < (iterDeg x (i + 1) : ℝ) := by
        have := iterDeg_pos hLpos (i + 1)
        exact_mod_cast (lt_of_lt_of_le zero_lt_one this)
      have hlog := Real.log_le_log hsuccpos hle
      have hsplit : Real.log (10001 * L x * (iterDeg x i : ℝ)) =
          Real.log 10001 + ell x + Real.log (iterDeg x i : ℝ) := by
        rw [Real.log_mul (by positivity) hdpos.ne', Real.log_mul (by norm_num) hLpos.ne']
        rfl
      rw [hsplit] at hlog
      have hlogconst := log10001_le_ten
      have hgoal : ((i + 1 : ℕ) : ℝ) * (ell x + 10) =
          (i : ℝ) * (ell x + 10) + (ell x + 10) := by push_cast; ring
      rw [hgoal]
      linarith

end
end P312II
