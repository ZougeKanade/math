module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.LSeries.WeakPNT

/-! # The prime number theorem used by the reference estimates -/

public section
open Filter Asymptotics
open scoped Topology

namespace FixedLayers.Exclusion

/-- This isolates the analytic dependency from the elementary estimates. -/
theorem actual_prime_counting :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x)
      atTop (𝓝 1) := by
  have h := Nat.isEquivalent_primeCounting
  rw [isEquivalent_iff_tendsto_one] at h
  · exact h.congr (fun x => by simp only [Pi.div_apply, div_div_eq_mul_div])
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (zero_lt_one.trans hx).ne' (Real.log_pos hx).ne'

end FixedLayers.Exclusion
