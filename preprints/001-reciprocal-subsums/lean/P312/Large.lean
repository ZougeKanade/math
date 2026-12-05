module

public import P312.LargeCost
public import P312.Dyadic
import Mathlib.Tactic.Ring

/-! Sum the cell costs in one large row. -/

@[expose] public section
namespace P312.Composite

open Finset

private theorem low_sum (A : Finset ℕ) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    (∑ j ∈ A, if (2:ℝ)^j ≤ t then c*2^j else 0) ≤ c*(2*t) := by
  rw [← sum_filter,← mul_sum]
  exact mul_le_mul_of_nonneg_left (dyadic_sum _ ht (fun _ hj => (mem_filter.mp hj).2)) hc

private theorem high_sum (A : Finset ℕ) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 < t) :
    (∑ j ∈ A, if t < (2:ℝ)^j then c*((2:ℝ)^j)⁻¹ else 0) ≤ c*(2/t) := by
  rw [← sum_filter,← mul_sum]
  exact mul_le_mul_of_nonneg_left (dyadic_inv_sum _ ht (fun _ hj => (mem_filter.mp hj).2.le)) hc

private noncomputable def rowConstant (C : ℝ) :=
  8*Real.exp 8 + (2000*C/Real.log 2 + 1120000*10^6*Real.exp 8)

private theorem sum_rowCost {C x : ℝ} {i : ℕ} (hC : 0 < C) (r : LargeRow x i) :
    (∑ j ∈ range (i+1), rowCost C x i j) ≤
      rowConstant C * (x/Y i/(lam x (Y i))^2 + x/Y i*rho x (Y i)) := by
  have hb := r.bpos
  have hl := r.lpos
  have hy : 0 < Y i := by linarith [r.y1]
  have hx : 0 < x := by linarith [r.x1]
  have h2 := log2pos
  have hr : 0 ≤ rho x (Y i) := Real.sqrt_nonneg _
  have hz : 0 < zeta x (Y i) := by unfold zeta; positivity
  have hd : (∑ j ∈ range (i+1), directCost x (Y i) (2^j)) ≤ 8*threshold x (Y i) := by
    refine (low_sum _ (show (0:ℝ) ≤ 4 by norm_num)
      (show 0 ≤ threshold x (Y i) by unfold threshold; positivity)).trans_eq ?_
    ring
  have hm : (∑ j ∈ range (i+1), middleCost x (Y i) (2^j)) ≤
      1024000*rho x (Y i)*zeta x (Y i) := by
    refine (low_sum _ (show 0 ≤ 256000*rho x (Y i) by positivity)
      (show 0 ≤ 2*zeta x (Y i) by positivity)).trans_eq ?_
    ring
  have ht : (∑ j ∈ range (i+1), tailCost x (Y i) (2^j)) ≤
      96000*rho x (Y i)*zeta x (Y i) := by
    refine (high_sum _ (show 0 ≤ 96000*rho x (Y i)*(zeta x (Y i))^2 by positivity)
      (show 0 < 2*zeta x (Y i) by positivity)).trans_eq ?_
    field_simp
  have hf : (∑ _j ∈ range (i+1), few C x (Y i)) ≤
      (2000*C/Real.log 2) * (x/Y i*rho x (Y i)) := by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
    exact r.few_sum C hC
  simp only [rowCost,sum_add_distrib]
  refine (add_le_add (add_le_add (add_le_add hd hf) hm) ht).trans ?_
  have h1 : 0 ≤ 8*Real.exp 8*(x/Y i*rho x (Y i)) := by positivity
  have h3 : 0 ≤ (2000*C/Real.log 2 + 1120000*10^6*Real.exp 8)*(x/Y i/(lam x (Y i))^2) :=
    by positivity
  unfold rowConstant threshold zeta beta
  simp only [div_eq_mul_inv] at h1 h3 ⊢
  linarith only [h1,h3]

theorem large_rows (hv : DivisorEstimate) :
    ∀ D : ℝ, 0 < D → ∃ C X : ℝ, 0 < C ∧ ∀ x : ℝ, X ≤ x → ∀ i : ℕ,
      10^6 * Real.log x < Y i → Y i ≤ x + Real.log 2 →
      ∃ cost : ℕ → ℝ, (∀ j : ℕ, j ≤ i → 0 ≤ cost j ∧ ∀ F : Finset ℕ,
        Group D x (2^i) (2^j) F → ratio (2^i) (2^j) * F.card ≤ cost j) ∧
        (∑ j ∈ Finset.range (i+1), cost j) ≤
          C * (x / Y i / (lam x (Y i))^2 + x / Y i * Real.sqrt (Real.log x / Y i)) := by
  intro D hD
  obtain ⟨C,X,hC,h⟩ := hv D hD
  have := log2pos
  refine ⟨rowConstant C,max X (Real.exp 8),by unfold rowConstant; positivity,?_⟩
  intro x hx i hi hi'
  have r : LargeRow x i := ⟨(max_le_iff.mp hx).2,hi,hi'⟩
  exact ⟨rowCost C x i,fun j _ => r.cell hC (h x (max_le_iff.mp hx).1) j,sum_rowCost hC r⟩

end P312.Composite
