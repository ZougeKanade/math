module

public import P312.SmallCell
public import P312.Dyadic

/-! Summation of the three pointwise costs for the small-Y rows (§4.1). -/

@[expose] public section

namespace P312.Composite
open Finset

private noncomputable def truncPow (t : ℝ) (j : ℕ) : ℝ :=
  if (2:ℝ)^j ≤ t then (2:ℝ)^j else 0

private theorem trunc_nonneg (t : ℝ) (j : ℕ) : 0 ≤ truncPow t j := by
  unfold truncPow
  split <;> positivity

private theorem trunc_sum (S : Finset ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∑ j ∈ S, truncPow t j) ≤ 2*t := by
  unfold truncPow
  rw [← sum_filter]
  exact dyadic_sum _ ht (fun _ hj => (mem_filter.mp hj).2)

private noncomputable def smallCost (D x : ℝ) (j : ℕ) : ℝ :=
  4 * truncPow (Real.sqrt x) j +
    (80000000 / Real.log x) * truncPow ((4+D^2)*x) j +
    480000000 * x / (Real.log x)^2

private theorem cost_le {D x U : ℝ} (hu2 : 2 ≤ U) (hU : SmallRough U)
    (hx : 0 < x) (hxU : U^2 ≤ x) (hl : 1 ≤ Real.log x)
    {i : ℕ} (hy : Y i ≤ 10^6 * Real.log x) (j : ℕ) :
    0 ≤ smallCost D x j ∧ ∀ F : Finset ℕ, Group D x (2^i) (2^j) F →
      ratio (2^i) (2^j) * F.card ≤ smallCost D x j := by
  have hl0 : 0 < Real.log x := by linarith
  have h₁ : 0 ≤ 4 * truncPow (Real.sqrt x) j :=
    mul_nonneg (by norm_num) (trunc_nonneg _ _)
  have h₂ : 0 ≤ (80000000 / Real.log x) * truncPow ((4+D^2)*x) j :=
    mul_nonneg (by positivity) (trunc_nonneg _ _)
  have h₃ : 0 ≤ 480000000 * x / (Real.log x)^2 := by positivity
  unfold smallCost
  refine ⟨add_nonneg (add_nonneg h₁ h₂) h₃, ?_⟩
  intro F g
  by_cases hs : (2:ℝ)^j ≤ Real.sqrt x
  · have h := group_trivial g
    push_cast at h
    have he : truncPow (Real.sqrt x) j = (2:ℝ)^j := ite_eq_left hs
    linarith only [h, he, h₂, h₃]
  have hs' : Real.sqrt x ≤ ((2^j : ℕ) : ℝ) := by
    push_cast
    exact (lt_of_not_ge hs).le
  have hu : U ≤ ((2^j : ℕ) : ℝ) :=
    (Real.le_sqrt (by linarith) hx.le |>.mpr hxU).trans hs'
  have hu1 : 1 < (2^j : ℕ) := by
    exact_mod_cast (show (1:ℝ) < ((2^j : ℕ) : ℝ) by linarith)
  have hv := Real.log_le_log (Real.sqrt_pos_of_pos hx) hs'
  rw [Real.log_sqrt hx.le] at hv
  change Real.log (2 * ((2^i : ℕ) : ℝ)) ≤ _ at hy
  by_cases hm : (2:ℝ)^j ≤ (4+D^2)*x
  · have h := group_rough g hU hl hy hu hu1 hv
    rw [mul_div_right_comm] at h
    push_cast at h
    have he : truncPow ((4+D^2)*x) j = (2:ℝ)^j := ite_eq_left hm
    rw [← he] at h
    linarith only [h, h₁, h₃]
  · have h := group_covered g hU hx hl hy hu hu1 hv (by
      push_cast
      exact lt_of_not_ge hm)
    linarith only [h, h₁, h₂]

private theorem sum_cost_le {D x : ℝ} (hx : 0 < x) (hl : 1 ≤ Real.log x)
    {i : ℕ} (hy : Y i ≤ 10^6 * Real.log x) :
    (∑ j ∈ range (i+1), smallCost D x j) ≤
      (16 + 160000000 * (4+D^2) + 480000000 * (10^6 / Real.log 2)) * x / Real.log x := by
  have hl0 : 0 < Real.log x := by linarith
  have hs : Real.sqrt x ≤ 2*x / Real.log x := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hx)
    rw [Real.log_sqrt hx.le] at h
    apply (le_div_iff₀ hl0).mpr
    nlinarith [Real.sq_sqrt hx.le, Real.sqrt_nonneg x]
  have hi : (i:ℝ)+1 ≤ (10^6 / Real.log 2) * Real.log x := by
    rw [Y_eq] at hy
    rwa [div_mul_eq_mul_div, le_div_iff₀ log2pos]
  unfold smallCost
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const,
    nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]
  have h₁ := trunc_sum (range (i+1)) (Real.sqrt_nonneg x)
  have h₂ := trunc_sum (range (i+1)) (show 0 ≤ (4+D^2)*x by positivity)
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left hs (by norm_num)))
      (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 80000000 / Real.log x)))
    (mul_le_mul_of_nonneg_right hi (by positivity))).trans_eq ?_
  field_simp
  ring

theorem small_rows : ∀ D : ℝ, 0 < D → ∃ C X : ℝ, 0 < C ∧
    ∀ x : ℝ, X ≤ x → ∀ i : ℕ, Y i ≤ 10^6 * Real.log x →
    ∃ cost : ℕ → ℝ,
      (∀ j : ℕ, j ≤ i → 0 ≤ cost j ∧ ∀ F : Finset ℕ, Group D x (2^i) (2^j) F →
        ratio (2^i) (2^j) * F.card ≤ cost j) ∧
      (∑ j ∈ Finset.range (i+1), cost j) ≤ C*x/Real.log x := by
  intro D _
  obtain ⟨U, hu2, hU⟩ := small_rough_exists
  have := log2pos
  refine ⟨16 + 160000000 * (4+D^2) + 480000000 * (10^6 / Real.log 2),
    max (Real.exp 1) (U^2), by positivity, ?_⟩
  intro x hx i hy
  obtain ⟨hx, hxU⟩ := max_le_iff.mp hx
  have hx0 := (Real.exp_pos _).trans_le hx
  have hl : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos _) hx
  exact ⟨smallCost D x, fun j _ => cost_le hu2 hU hx0 hxU hl hy j,
    sum_cost_le hx0 hl hy⟩

end P312.Composite
