import P312III.Thm4Cover
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.deprecated false

@[expose] public section

namespace P312III

open Finset Filter

noncomputable section

/-- Eventually `log x ≤ c x` for every fixed `c > 0`. -/
lemma eventually_log_le_mul_four (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ c * x := by
  have h := (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).bound hc
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hx' : |Real.log x| ≤ c * |x ^ (1 : ℝ)| := by
    simpa [Real.norm_eq_abs] using hx
  rw [Real.rpow_one, abs_of_pos hxpos] at hx'
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hle : Real.log x ≤ |Real.log x| := le_abs_self _
  linarith

/-- Eventually every fixed power of `log x` is at most `c x`. -/
lemma eventually_log_pow_le_mul (K : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ K ≤ c * x := by
  have hso := (isLittleO_log_rpow_rpow_atTop (r := (K : ℝ)) (s := (1 : ℝ) / 2)
    (by norm_num)).bound hc
  filter_upwards [hso, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hx' : |Real.log x ^ (K : ℝ)| ≤ c * |x ^ ((1 : ℝ) / 2)| := by
    simpa [Real.norm_eq_abs] using hx
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog_pow_eq : Real.log x ^ (K : ℝ) = (Real.log x) ^ K := by
    rw [Real.rpow_natCast]
  rw [hlog_pow_eq, abs_of_nonneg (pow_nonneg hlog_nonneg K)] at hx'
  have hxhalf_le : x ^ ((1 : ℝ) / 2) ≤ x := by
    have hle : x ^ ((1 : ℝ) / 2) ≤ x ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    simpa using hle
  rw [abs_of_nonneg (Real.rpow_nonneg (le_of_lt hxpos) (1 / 2))] at hx'
  have hc_nonneg : 0 ≤ c := le_of_lt hc
  calc (Real.log x) ^ K ≤ c * x ^ ((1 : ℝ) / 2) := hx'
    _ ≤ c * x := mul_le_mul_of_nonneg_left hxhalf_le hc_nonneg

/-- Eventually `log (log x) ≤ c log x`. -/
lemma eventually_log_log_le_mul_log (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.log (Real.log x) ≤ c * Real.log x := by
  have hcomp : Tendsto (fun x : ℝ => Real.log x) atTop atTop := Real.tendsto_log_atTop
  exact hcomp.eventually (eventually_log_le_mul_four c hc)

/-- Eventually every fixed power of `log x` is at most `c log x`. -/
lemma eventually_log_pow_le_mul_log (K : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, (Real.log (Real.log x)) ^ K ≤ c * Real.log x := by
  have hcomp : Tendsto (fun x : ℝ => Real.log x) atTop atTop := Real.tendsto_log_atTop
  exact hcomp.eventually (eventually_log_pow_le_mul K c hc)

/-- Lower and upper elementary bounds for `log (n!)`. -/
lemma log_factorial_bounds_pos {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (Nat.factorial n : ℝ) ∧
      Real.log (Nat.factorial n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
      simp
  | succ m hm ih =>
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hfac : Real.log (Nat.factorial (m + 1) : ℝ) =
          Real.log ((m : ℝ) + 1) + Real.log (Nat.factorial m : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        push_cast
        rw [Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos m).ne')]
      have hlog_le : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) + 1) :=
        Real.log_le_log hmpos (by linarith)
      have hratio : Real.log (((m : ℝ) + 1) / (m : ℝ)) ≤ 1 / (m : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (show 0 < ((m : ℝ) + 1) / (m : ℝ) by positivity)
        have heq : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
          field_simp [hmpos.ne']
          ring
        linarith
      have hlogdiv : Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) =
          Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
        rw [Real.log_div (ne_of_gt hm1pos) (ne_of_gt hmpos)]
      have hmul_log : (m : ℝ) * (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) ≤ 1 := by
        rw [hlogdiv]
        have := mul_le_mul_of_nonneg_left hratio (le_of_lt hmpos)
        have hcancel : (m : ℝ) * (1 / (m : ℝ)) = 1 := by
          field_simp [hmpos.ne']
        linarith
      rw [hfac]
      push_cast
      constructor
      · nlinarith [ih.1, ih.2, hlog_le, hmul_log]
      · nlinarith [ih.2, hlog_le, hmpos]

lemma log_factorial_bounds (n : ℕ) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (Nat.factorial n : ℝ) ∧
      Real.log (Nat.factorial n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · exact log_factorial_bounds_pos hpos

/-- Upper bound for the logarithm of a binomial coefficient. -/
lemma log_choose_upper {N k : ℕ} (hk : 1 ≤ k) (hkle : k ≤ N) :
    Real.log (Nat.choose N k : ℝ) ≤
      (k : ℝ) * Real.log (N : ℝ) - (k : ℝ) * Real.log (k : ℝ) + (k : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hchoose_pos : 0 < Nat.choose N k := Nat.choose_pos hkle
  have hchoose_posR : (0 : ℝ) < (Nat.choose N k : ℝ) := by exact_mod_cast hchoose_pos
  have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hchoose_le : (Nat.choose N k : ℝ) ≤ (N : ℝ) ^ k / (Nat.factorial k : ℝ) :=
    Nat.choose_le_pow_div k N
  have hlog_le := Real.log_le_log hchoose_posR hchoose_le
  have hlog_rhs : Real.log ((N : ℝ) ^ k / (Nat.factorial k : ℝ)) =
      (k : ℝ) * Real.log (N : ℝ) - Real.log (Nat.factorial k : ℝ) := by
    rw [Real.log_div (by positivity) (ne_of_gt hfact_pos)]
    rw [Real.log_pow]
  rw [hlog_rhs] at hlog_le
  have hfac := (log_factorial_bounds k).1
  have hk_logk : (k : ℝ) * Real.log (k : ℝ) ≤ Real.log (Nat.factorial k : ℝ) + (k : ℝ) := by
    linarith
  linarith

/-- Lower bound for the logarithm of a binomial coefficient. -/
lemma log_choose_lower {N k : ℕ} (hk : 1 ≤ k) (hkle : k ≤ N) :
    (k : ℝ) * Real.log ((N + 1 - k : ℕ) : ℝ) - (k : ℝ) * Real.log (k : ℝ) ≤
      Real.log (Nat.choose N k : ℝ) := by
  have hbase_pos : (0 : ℝ) < ((N + 1 - k : ℕ) : ℝ) := by
    have : 0 < N + 1 - k := by omega
    exact_mod_cast this
  have hchoose_pos : 0 < Nat.choose N k := Nat.choose_pos hkle
  have hchoose_posR : (0 : ℝ) < (Nat.choose N k : ℝ) := by exact_mod_cast hchoose_pos
  have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hchoose_ge : ((N + 1 - k : ℕ) : ℝ) ^ k / (Nat.factorial k : ℝ) ≤
      (Nat.choose N k : ℝ) := by
    simpa using Nat.pow_le_choose k N
  have hleft_pos : (0 : ℝ) < ((N + 1 - k : ℕ) : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    positivity
  have hlog_ge := Real.log_le_log hleft_pos hchoose_ge
  have hlog_left : Real.log (((N + 1 - k : ℕ) : ℝ) ^ k / (Nat.factorial k : ℝ)) =
      (k : ℝ) * Real.log ((N + 1 - k : ℕ) : ℝ) - Real.log (Nat.factorial k : ℝ) := by
    rw [Real.log_div (by positivity) (ne_of_gt hfact_pos), Real.log_pow]
  rw [hlog_left] at hlog_ge
  have hfac := (log_factorial_bounds k).2
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlogk := Real.log_nonneg (show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk)
  have hfac_le : Real.log (Nat.factorial k : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) := hfac
  linarith

end

end P312III
