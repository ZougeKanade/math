module

public import FixedLayers.TransferFourier
public import FixedLayers.TransferGrid

/-!
# Finite transfer from uniform Fourier estimates to all ordinary rows

The divisor, interval and progression maxima are inside the good-target
conclusion. One exceptional set works for all these choices.
-/

@[expose] public section
noncomputable section
open Finset

namespace FixedLayers.Transfer

/-- Restrict the target-independent difference variable by the divisor. -/
def slice (d : ℕ) (F : ℕ → ℝ) (m : ℕ) : ℂ :=
  if d ∣ m then F m else 0

/-- It suffices to test the finitely many additive frequencies of this modulus. -/
def Spectrum (L D : ℕ) (F : ℕ → ℝ) (U : ℝ) : Prop :=
  ∀ d ∈ Icc 1 D, ∀ k : ZMod (2 * L + 1),
    ‖∑ m ∈ range L, slice d F m * ZMod.stdAddChar (-((m : ZMod (2 * L + 1)) * k))‖ ≤ U / d

/-- Source mask fixed independently of the target. -/
def mask (t q h p : ℕ) : ℂ :=
  if p.Prime ∧ p < t ∧ p % q = h then 1 else 0

theorem prefix_eq (N d t q h : ℕ) (F : ℕ → ℝ) :
    (prefixSum N d t q h F : ℂ) =
      ∑ p ∈ range N, mask t q h p * slice d F (N - p) := by
  rw [prefixSum, Complex.ofReal_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime <;> by_cases ht : p < t <;> by_cases hq : p % q = h <;>
    by_cases hd : d ∣ N - p <;> simp [mask, slice, hp, ht, hq, hd]

theorem prefix_l1 {L D d : ℕ} {F : ℕ → ℝ} {U : ℝ}
    (h0 : F 0 = 0) (hs : Spectrum L D F U) (hd : d ∈ Icc 1 D) (t q h : ℕ) :
    ∑ N ∈ range L, |prefixSum N d t q h F| ≤ ((2 * L + 1 : ℕ) : ℝ) * (U / d) := by
  have hm (p : ℕ) : ‖mask t q h p‖ ≤ 1 := by
    unfold mask
    split <;> simp
  have hb : slice d F 0 = 0 := by simp [slice, h0]
  have he (N : ℕ) : |prefixSum N d t q h F| =
      ‖∑ p ∈ range N, mask t q h p * slice d F (N-p)‖ := by
    rw [← prefix_eq, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [he]
  exact reflected_l1 (M := 2 * L + 1) (by omega) _ _ hb hm (hs d hd)

/-- Loss from taking all coarse endpoints and all masks. -/
def cost (L H Q : ℕ) : ℝ :=
  ((L / H + 1 : ℕ) : ℝ) * ((Q + 1 : ℕ) : ℝ) ^ 2 * ((2 * L + 1 : ℕ) : ℝ)

theorem cost_nonneg (L H Q : ℕ) : 0 ≤ cost L H Q := by
  unfold cost
  positivity

theorem grid_l1 {L D d : ℕ} {F : ℕ → ℝ} {U : ℝ}
    (h0 : F 0 = 0) (hs : Spectrum L D F U) (hd : d ∈ Icc 1 D) (H Q : ℕ) :
    ∑ N ∈ range L, grid L H Q N d F ≤ cost L H Q * (U / d) := by
  let r := range (Q + 1)
  let s := range (L / H + 1)
  calc
    _ ≤ ∑ _j ∈ s, ∑ _q ∈ r, ∑ _h ∈ r, ((2 * L + 1 : ℕ) : ℝ) * (U / d) := by
      unfold grid
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun q _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun h _ => prefix_l1 h0 hs hd (j * H) q h
    _ = _ := by
      simp only [s, r, sum_const, nsmul_eq_mul, card_range, cost]
      ring

theorem grid_total {L D : ℕ} {F : ℕ → ℝ} {U : ℝ}
    (h0 : F 0 = 0) (hu : 0 ≤ U) (hs : Spectrum L D F U) (H Q : ℕ) :
    ∑ N ∈ range L, ∑ d ∈ Icc 1 D, grid L H Q N d F ≤
      cost L H Q * U * (1 + Real.log D) := by
  rw [sum_comm]
  calc
    _ ≤ ∑ d ∈ Icc 1 D, cost L H Q * (U / d) :=
      sum_le_sum fun _ hd => grid_l1 h0 hs hd H Q
    _ = cost L H Q * U * ∑ d ∈ Icc 1 D, (d : ℝ)⁻¹ := by
      simp only [div_eq_mul_inv, ← mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_sum D)
      (mul_nonneg (cost_nonneg _ _ _) hu)

/-- Complete finite implication, with the source running over all primes
strictly below the target in the conclusion. -/
theorem finite_transfer {L H D Q : ℕ} {C U T : ℝ} {F : ℕ → ℝ}
    (hH : 0 < H) (hC : 0 ≤ C) (h0 : F 0 = 0) (hF : ∀ m < L, |F m| ≤ C)
    (hu : 0 ≤ U) (ht : 0 < T) (hs : Spectrum L D F U) :
    ∃ S : Finset ℕ,
      (S.card : ℝ) ≤ cost L H Q * U * (1 + Real.log D) / T ∧
      ∀ N < L, N ∉ S → ∀ D' ≤ D, ∀ Q' ≤ Q,
        RowsAt N D' Q' (shifted N F)
          (2 * (T + ((H : ℝ) * (1 + Real.log D) + D) * C)) := by
  let G (N : ℕ) := ∑ d ∈ Icc 1 D, grid L H Q N d F
  let S := (range L).filter fun N => T < G N
  refine ⟨S, (le_div_iff₀ ht).mpr ?_, ?_⟩
  · calc
      _ = ∑ _N ∈ S, T := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ N ∈ S, G N := sum_le_sum fun _ hn => (mem_filter.mp hn).2.le
      _ ≤ ∑ N ∈ range L, G N := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        exact fun _ _ _ => sum_nonneg fun _ _ => grid_nonneg _ _ _ _ _ _
      _ ≤ _ := grid_total h0 hu hs H Q
  · intro N hn hns _ hd _ hq
    have hg : G N ≤ T := le_of_not_gt fun h => hns (mem_filter.mpr ⟨mem_range.mpr hn, h⟩)
    exact rows_of_grid hn hH hd hq hC hF hg

end FixedLayers.Transfer

