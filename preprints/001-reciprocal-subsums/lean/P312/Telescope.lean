module

public import P312.GroupDef
import Mathlib.Algebra.BigOperators.Intervals

/-! Both costs telescope against a single bounded increasing function of Y. -/

@[expose] public section

namespace P312.Composite

open Finset

private lemma inv_step {a b y c : ℝ} (hy : 0 < y) (hc : 0 < c) (hcy : c ≤ y)
    (hb : 0 < b) (hab : c/(y+c) ≤ a-b) :
    c/y/a^2 ≤ 2/b - 2/a := by
  have hd := div_pos hc (add_pos hy hc)
  have hba : b ≤ a := by linarith
  have ha := hb.trans_le hba
  have he : c/y ≤ 2*(a-b) := by
    rw [div_le_iff₀ hy]
    have ht := (div_le_iff₀ (add_pos hy hc)).mp hab
    nlinarith [mul_le_mul_of_nonneg_left hcy (sub_nonneg.mpr hba)]
  calc
    _ ≤ (2*(a-b))/a^2 := div_le_div_of_nonneg_right he (sq_nonneg _)
    _ ≤ (2*(a-b))/(a*b) := div_le_div_of_nonneg_left (by linarith)
      (by positivity) (by nlinarith)
    _ = _ := by field_simp

private lemma sqrt_step {L y c : ℝ} (hL : 0 < L) (hy : 0 < y)
    (hc : 0 < c) (hcy : c ≤ y) :
    c/y * Real.sqrt (L/y) ≤ 4*(Real.sqrt (L/y) - Real.sqrt (L/(y+c))) := by
  let p := Real.sqrt (L/y)
  let q := Real.sqrt (L/(y+c))
  have hp : 0 < p := by unfold p; positivity
  have hq : q ≤ p := Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_left hL.le hy (by linarith))
  have he : (p-q)*(p+q) = p^2*(c/(y+c)) := by
    rw [mul_comm (p-q), ← sq_sub_sq]
    unfold p q
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hr : c/y ≤ 2*(c/(y+c)) := by field_simp; nlinarith
  apply le_of_mul_le_mul_right _ hp
  change c/y*p*p ≤ 4*(p-q)*p
  nlinarith [mul_le_mul_of_nonneg_left hr (sq_nonneg p), sq_nonneg (p-q)]

private noncomputable def potential (x : ℝ) (i : ℕ) :=
  2 / lam x (Y i) - 4 * Real.sqrt (Real.log x / Y i)

private lemma Y_next (i : ℕ) : Y (i+1) = Y i + Real.log 2 := by
  rw [Y_eq, Y_eq, Nat.cast_add, Nat.cast_one]
  ring

private lemma Y_mono : Monotone Y := by
  intro i j hij
  rw [Y_eq, Y_eq]
  exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hij) _) log2pos.le

private lemma lam_lower {x y : ℝ} (hx : 2 ≤ x) (hy : 0 < y)
    (hy' : y ≤ x + 2 * Real.log 2) : 1 ≤ lam x y := by
  have hx0 : 0 < x := by linarith
  have hy2 : y ≤ 2*x := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have he : Real.exp 1 ≤ beta x y := by
    unfold beta
    rw [le_div_iff₀ hy, show (8:ℝ) = 1+7 by norm_num, Real.exp_add]
    nlinarith [mul_pos (Real.exp_pos 1) hx0, mul_le_mul_of_nonneg_left hy2 (Real.exp_pos 1).le,
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp 7) (mul_pos (Real.exp_pos 1) hx0).le]
  simpa [lam] using Real.log_le_log (Real.exp_pos _) he

private lemma potential_bounds {x : ℝ} (hx : 2 ≤ x) {i : ℕ}
    (hl : Real.log x ≤ Y i) (hr : Y i ≤ x + 2 * Real.log 2) :
    -4 ≤ potential x i ∧ potential x i ≤ 2 := by
  have hL := Real.log_pos (show 1 < x by linarith)
  have hy := hL.trans_le hl
  have hb := lam_lower hx hy hr
  have hb' : 0 < lam x (Y i) := by linarith
  have ht : 2/lam x (Y i) ≤ 2 := (div_le_iff₀ hb').mpr (by linarith)
  have hs : Real.sqrt (Real.log x / Y i) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt ((div_le_one hy).mpr hl)
  unfold potential
  constructor <;> linarith [Real.sqrt_nonneg (Real.log x / Y i),
    div_pos (by norm_num : (0:ℝ)<2) hb']

private lemma step {x : ℝ} (hx : 2 ≤ x) {i : ℕ}
    (hl : Real.log x ≤ Y i) (hr : Y i ≤ x + Real.log 2) :
    x / Y i / (lam x (Y i))^2 + x / Y i * Real.sqrt (Real.log x / Y i) ≤
      x / Real.log 2 * (potential x (i+1) - potential x i) := by
  have hL := Real.log_pos (show 1 < x by linarith)
  have hx0 : 0 < x := by linarith
  have hy := hL.trans_le hl
  have hc := log2pos
  have hcy := (Real.log_le_log (by norm_num) hx).trans hl
  have hb := lam_lower hx (add_pos hy hc) (by linarith)
  have hab : Real.log 2 / (Y i + Real.log 2) ≤ lam x (Y i) - lam x (Y i + Real.log 2) := by
    have ht := Real.log_le_sub_one_of_pos (div_pos hy (add_pos hy hc))
    rw [Real.log_div hy.ne' (add_pos hy hc).ne'] at ht
    unfold lam beta
    rw [Real.log_div (by positivity) hy.ne', Real.log_div (by positivity) (add_pos hy hc).ne']
    have he : Y i / (Y i + Real.log 2) + Real.log 2 / (Y i + Real.log 2) = 1 := by
      rw [← add_div, div_self (add_pos hy hc).ne']
    linarith
  have h₁ := inv_step hy hc hcy (zero_lt_one.trans_le hb) hab
  have h₂ := sqrt_step hL hy hc hcy
  unfold potential
  rw [Y_next]
  have he := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (div_pos hx0 hc).le
  rw [show x / Y i / (lam x (Y i))^2 + x / Y i * Real.sqrt (Real.log x / Y i) =
    x / Real.log 2 * (Real.log 2 / Y i / (lam x (Y i))^2 +
      Real.log 2 / Y i * Real.sqrt (Real.log x / Y i)) by field_simp]
  linarith

theorem telescope : ∃ C X : ℝ, 0 < C ∧ ∀ x : ℝ, X ≤ x → ∀ A : Finset ℕ,
    (∀ i ∈ A, 10^6 * Real.log x < Y i ∧ Y i ≤ x + Real.log 2) →
    (∑ i ∈ A, (x / Y i / (lam x (Y i))^2 +
      x / Y i * Real.sqrt (Real.log x / Y i))) ≤ C*x := by
  have hc := log2pos
  refine ⟨6 / Real.log 2, 2, by positivity, ?_⟩
  intro x hx A hA
  have hx0 : 0 < x := by linarith
  have hL := Real.log_pos (show 1 < x by linarith)
  rcases A.eq_empty_or_nonempty with rfl | ha
  · rw [sum_empty]; positivity
  let l := A.min' ha
  let r := A.max' ha
  have hl : Real.log x ≤ Y l := by
    unfold l
    linarith [(hA _ (min'_mem A ha)).1]
  have hr : Y r ≤ x + Real.log 2 := (hA _ (max'_mem A ha)).2
  have hlr : l ≤ r := min'_le A _ (max'_mem A ha)
  have hsub : A ⊆ Ico l (r+1) := fun i hi =>
    mem_Ico.mpr ⟨min'_le A i hi, Nat.lt_succ_of_le (le_max' A i hi)⟩
  have hb := (potential_bounds hx hl ((Y_mono hlr).trans (by linarith))).1
  have ht := (potential_bounds hx (hl.trans (Y_mono (Nat.le_succ_of_le hlr)))
    (by rw [Y_next]; linarith)).2
  apply (sum_le_sum_of_subset_of_nonneg hsub (by
    intro i hi _
    have hy := hL.trans_le (hl.trans (Y_mono (mem_Ico.mp hi).1))
    positivity)).trans
  apply (sum_le_sum (fun i hi => step hx (hl.trans (Y_mono (mem_Ico.mp hi).1))
    ((Y_mono (Nat.le_of_lt_succ (mem_Ico.mp hi).2)).trans hr))).trans
  rw [← mul_sum, sum_Ico_eq_sub _ (Nat.le_succ_of_le hlr), sum_range_sub, sum_range_sub]
  apply le_trans (mul_le_mul_of_nonneg_left
    (show potential x (r+1) - potential x 0 - (potential x l - potential x 0) ≤ 6 by linarith)
    (div_pos hx0 hc).le)
  exact le_of_eq (by ring)

end P312.Composite
