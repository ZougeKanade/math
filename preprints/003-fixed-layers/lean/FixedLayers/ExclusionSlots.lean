module

public import FixedLayers.ExclusionPrime
public import FixedLayers.Bernstein
import Mathlib.Tactic.FunProp

/-!
# A beta-integral majorant for discrete logarithmic moments

We give each large prime a disjoint interval of logarithmic prime ranks.
The weight of that prime is dominated by an integral on its own interval.
Summing the inequalities and filling in the gaps costs only positivity.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory
open scoped Nat Classical

namespace FixedLayers.Exclusion

variable {L T : ℝ} {p : ℕ}

theorem Slot.left_nonneg (h : Slot L p) : 0 ≤ leftEnd p := by
  have hn : 0 < Nat.primeCounting' p := by exact_mod_cast h.pos
  exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ Nat.primeCounting' p from hn))

theorem Slot.ordered (h : Slot L p) : leftEnd p ≤ rightEnd p := by
  exact Real.log_le_log h.pos (by
    exact_mod_cast (show Nat.primeCounting' p ≤ Nat.primeCounting p from
      Nat.monotone_primeCounting' (Nat.le_succ p)))

private theorem term_le (a b : ℕ) (hL : 0 < L) (h : Slot L p) (hp : p.Prime)
    (ht : Real.log p ≤ T) :
    Real.log p ^ (a+1) / p * (T - Real.log p)^b ≤
      L ^ (a+1) * (∫ t in leftEnd p..rightEnd p, t^a * (T-t)^b) := by
  have hp0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  let c := Real.log p ^ a * (T - Real.log p)^b
  have hc : 0 ≤ c := mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr ht) _)
  have hi : (rightEnd p - leftEnd p) * c ≤
      L^a * (∫ t in leftEnd p..rightEnd p, t^a * (T-t)^b) := by
    rw [← intervalIntegral.integral_const_mul]
    have he : (rightEnd p - leftEnd p) * c = ∫ _t in leftEnd p..rightEnd p, c := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [he]
    apply intervalIntegral.integral_mono_on h.ordered intervalIntegrable_const
      ((show Continuous (fun t : ℝ => L^a * (t^a * (T-t)^b)) by fun_prop).intervalIntegrable _ _)
    intro t ht'
    have h1 := h.lower.trans (mul_le_mul_of_nonneg_left ht'.1 hL.le)
    have h2 : T - Real.log p ≤ T - t := sub_le_sub_left (ht'.2.trans h.upper) _
    rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ hp0 h1 _) (pow_le_pow_left₀ (sub_nonneg.mpr ht) h2 _)
      (pow_nonneg (sub_nonneg.mpr ht) _) (pow_nonneg (hp0.trans h1) _)
  calc
    _ = Real.log p / p * c := by unfold c; rw [pow_succ]; ring
    _ ≤ L * (rightEnd p - leftEnd p) * c := mul_le_mul_of_nonneg_right h.width hc
    _ ≤ _ := by
      rw [mul_assoc, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hi hL.le

private theorem disjoint_integrals (a b : ℕ) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ Slot L p)
    (z : ℝ) (hz : 0 ≤ z) (hzt : z ≤ T) (hend : ∀ p ∈ S, rightEnd p ≤ z) :
    (∑ p ∈ S, ∫ t in leftEnd p..rightEnd p, t^a * (T-t)^b) ≤
      ∫ t in (0 : ℝ)..z, t^a * (T-t)^b := by
  have hc : Continuous (fun t : ℝ => t^a * (T-t)^b) := by fun_prop
  have hn : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ T → 0 ≤ ∫ t in u..v, t^a * (T-t)^b := by
    intro u v hu huv hv
    exact intervalIntegral.integral_nonneg huv (fun _ ht =>
      mul_nonneg (pow_nonneg (hu.trans ht.1) _) (pow_nonneg (sub_nonneg.mpr (ht.2.trans hv)) _))
  induction S using Finset.induction_on_max generalizing z with
  | empty =>
    rw [sum_empty]
    exact hn _ _ le_rfl hz hzt
  | insert p S hlt ih =>
    have hp := (hs p (mem_insert_self _ _)).2
    have hr := hend p (mem_insert_self _ _)
    have hh := ih (fun q hq => hs q (mem_insert_of_mem hq)) (leftEnd p) hp.left_nonneg
      (hp.ordered.trans (hr.trans hzt))
      (fun q hq => ordered_slots (hs q (mem_insert_of_mem hq)).1 (hlt q hq))
    rw [sum_insert (fun h => (hlt p h).false), add_comm]
    apply (add_le_add_left hh _).trans
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    exact (le_add_of_nonneg_right (hn _ _ (hp.left_nonneg.trans hp.ordered) hr hzt)).trans_eq
      (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _))

/-- The cost of replacing the prime sum by its beta integral is L^(a+1).
For fixed exponents L can be chosen arbitrarily close to one. -/
theorem slot_moment (a b : ℕ) (S : Finset ℕ) (hL : 0 < L) (hT : 0 < T)
    (hs : ∀ p ∈ S, p.Prime ∧ Slot L p ∧ Real.log p ≤ T) :
    (∑ p ∈ S, Real.log p ^ (a+1) / p * (T - Real.log p)^b) ≤
      L^(a+1) * (T^(a+b+1) * (((a ! : ℝ) * (b ! : ℝ)) / ((a+b+1)! : ℝ))) := by
  rw [← Bernstein.beta_moment _ _ hT, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hT.le]
  have hi := disjoint_integrals (L := L) a b S (fun p hp =>
    ⟨(hs p hp).1,(hs p hp).2.1⟩) T hT.le le_rfl
    (fun p hp => (hs p hp).2.1.upper.trans (hs p hp).2.2)
  apply le_trans _ (mul_le_mul_of_nonneg_left hi (pow_nonneg hL.le _))
  rw [mul_sum]
  exact sum_le_sum fun p hp =>
    term_le a b hL (hs p hp).2.1 (hs p hp).1 (hs p hp).2.2

end FixedLayers.Exclusion
