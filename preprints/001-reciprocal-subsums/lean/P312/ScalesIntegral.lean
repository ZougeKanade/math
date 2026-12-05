module

public import P312.FourierDef
import Mathlib.Tactic.Ring

/-! Integrate a finite cover. A window around an integer frequency costs
at most 16 in the unscaled Fourier variable. -/

@[expose] public section

namespace P312.Layers

open MeasureTheory Finset
open scoped Real

private noncomputable def window (q : ℕ) := Set.Icc (2*π*q-8) (2*π*q+8)

private theorem window_mem {t : ℝ} {q : ℕ} (h : |t/(2*π) - q| ≤ 1) : t ∈ window q := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have hp : 0 < 2*π := by positivity
  have hu := (div_le_iff₀ hp).mp (show t/(2*π) ≤ (q : ℝ)+1 by linarith)
  have hl := (le_div_iff₀ hp).mp (show (q : ℝ)-1 ≤ t/(2*π) by linarith)
  exact ⟨by linarith [Real.pi_le_four], by linarith [Real.pi_le_four]⟩

private theorem cost_sum (k : ℕ) : (∑ j ∈ range k, 1/(8*(2:ℝ)^j)) ≤ 1/4 := by
  have he : (∑ j ∈ range k, 1/(8*(2:ℝ)^j)) = 1/4 - 1/(4*2^k) := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [he]
  exact sub_le_self _ (by positivity)

theorem integral_small {x R : ℝ} (hx : 1 ≤ x) (hR : 0 < R) (hRx : R ≤ Real.exp (3*x))
    (J : ℕ) (Q : ℕ → Finset ℕ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hc : ∀ j ≤ J, (Q j).card * (16*b j) ≤ 1/(8*(2:ℝ)^j))
    (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ f t)
    (hp : ∀ t, R ≤ t → t ≤ Real.exp (3*x) →
      f t ≤ Real.exp (-4*x) ∨ ∃ j ≤ J, ∃ q ∈ Q j, |t/(2*π) - q| ≤ 1 ∧ f t ≤ b j) :
    (∫ t in R..Real.exp (3*x), f t) < 1 := by
  classical
  let U := Set.Ioc R (Real.exp (3*x))
  let μ := volume.restrict U
  have : IsFiniteMeasure μ := by unfold μ U; infer_instance
  let g := fun j q => (window q).indicator (fun _ : ℝ => b j)
  let G := fun j t => ∑ q ∈ Q j, g j q t
  have hm (q : ℕ) : MeasurableSet (window q) := measurableSet_Icc
  have hg (j q : ℕ) : Integrable (g j q) μ := (integrable_const _).indicator (hm q)
  have hG (j : ℕ) : Integrable (G j) μ := integrable_finsetSum _ (fun q _ => hg j q)
  have hg0 (j q : ℕ) (t : ℝ) : 0 ≤ g j q t :=
    Set.indicator_nonneg (fun _ _ => hb j) _
  have hG0 (j : ℕ) (t : ℝ) : 0 ≤ G j t := sum_nonneg (fun q _ => hg0 j q t)
  have hbound (j q : ℕ) : (∫ t, g j q t ∂μ) ≤ 16*b j := by
    unfold g
    rw [integral_indicator_const _ (hm q), smul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hb j)
    unfold μ
    rw [measureReal_restrict_apply (hm q)]
    refine (measureReal_mono Set.inter_subset_left (by rw [window, Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).trans ?_
    unfold window
    rw [Real.volume_real_Icc_of_le (by linarith)]
    linarith
  have htotal : (∫ t, ∑ j ∈ range (J+1), G j t ∂μ) ≤ 1/4 := by
    rw [integral_finsetSum _ (fun j _ => hG j)]
    refine le_trans (sum_le_sum ?_) (cost_sum (J+1))
    intro j hj
    unfold G
    rw [integral_finsetSum _ (fun q _ => hg j q)]
    refine (sum_le_sum (fun q _ => hbound j q)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact hc j (Nat.le_of_lt_succ (mem_range.mp hj))
  have hbase : (∫ _t : ℝ, Real.exp (-4*x) ∂μ) ≤ 1/2 := by
    rw [integral_const, smul_eq_mul]
    unfold μ U
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hRx]
    calc
      _ ≤ Real.exp (3*x)*Real.exp (-4*x) :=
        mul_le_mul_of_nonneg_right (sub_le_self _ hR.le) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add, show 3*x + -4*x = -x by ring, Real.exp_neg,
          ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2)]
        linarith [Real.add_one_le_exp x]
  rw [intervalIntegral.integral_of_le hRx]
  have hsum := integrable_finsetSum (μ := μ) (range (J+1)) (fun j _ => hG j)
  have hdom : (∫ t, f t ∂μ) ≤
      ∫ t, Real.exp (-4*x) + ∑ j ∈ range (J+1), G j t ∂μ := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall hf)
      ((integrable_const _).add hsum) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := U) measurableSet_Ioc] with t ht
    change f t ≤ Real.exp (-4*x) + ∑ j ∈ range (J+1), G j t
    rcases hp t ht.1.le ht.2 with h|⟨j,hj,q,hq,hm',h⟩
    · exact h.trans (le_add_of_nonneg_right (sum_nonneg (fun i _ => hG0 i t)))
    · refine (h.trans ?_).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
      refine le_trans ?_ (single_le_sum (fun i _ => hG0 i t)
        (mem_range.mpr (Nat.lt_succ_of_le hj)))
      unfold G
      refine le_trans ?_ (single_le_sum (fun k _ => hg0 j k t) hq)
      exact le_of_eq (Set.indicator_of_mem (window_mem hm') (fun _ => b j)).symm
  rw [integral_add (integrable_const _) hsum] at hdom
  change (∫ t, f t ∂μ) < 1
  linarith

end P312.Layers
