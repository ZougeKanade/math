module

public import FixedLayers.RealModel
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# A common interval bound for ordinary reflected rows

Take two prefix sums at coarse grid points. For each divisor, moving a
prefix endpoint only costs the number of integers in a single residue class.
The error is charged once per divisor, with no union bound over fine endpoints.
-/

@[expose] public section
noncomputable section
open Finset

namespace FixedLayers.Transfer

/-- Change the source by a function of the positive reflected difference. -/
def shifted (N : ℕ) (F : ℕ → ℝ) (p : ℕ) : ℝ := 1 + F (N - p)

/-- Prefix with strict upper endpoint. -/
def prefixSum (N d t q h : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ p ∈ range N, if p.Prime ∧ p < t ∧ p % q = h ∧ d ∣ N - p then F (N - p) else 0

theorem row_eq_diff {N d l u q h : ℕ} (hlu : l ≤ u) (F : ℕ → ℝ) :
    row N d l u q h (shifted N F) =
      prefixSum N d (min (u + 1) N) q h F - prefixSum N d (min l N) q h F := by
  unfold row prefixSum
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hpN := mem_range.mp hp
  by_cases hl : l ≤ p
  · simp [lt_min_iff, hpN, hl, not_lt.mpr hl, shifted]
  · have hp' : p < l := by omega
    simp [lt_min_iff, hpN, hl, hp', show p < u + 1 by omega]

theorem row_empty {N d l u q h : ℕ} (hlu : ¬ l ≤ u) (w : ℕ → ℝ) :
    row N d l u q h w = 0 := by
  apply sum_eq_zero
  intro p _
  apply ite_eq_right
  rintro ⟨_, hl, hu, _⟩
  exact hlu (hl.trans hu)

/-- Uniform in the residue, including intervals shorter than one period. -/
theorem edge_card {s t H d : ℕ} (hd : 0 < d) (ht : t ≤ s + H) (N : ℕ) :
    (((Ico s t).filter (fun p => Nat.ModEq d p N)).card : ℝ) ≤ (H : ℝ) / d + 1 := by
  let e := (Ico s t).filter (fun p => Nat.ModEq d p N)
  have hd' : 0 < (d : ℚ) := by positivity
  have hst : (t : ℚ) ≤ s + (H : ℚ) := by exact_mod_cast ht
  have h : (e.card : ℚ) ≤ (H : ℚ) / d + 1 := by
    have hcount : (e.card : ℤ) = max
        (⌈((t : ℚ) - N) / d⌉ - ⌈((s : ℚ) - N) / d⌉) 0 :=
      Nat.Ico_filter_modEq_card s t hd N
    rw [← Int.cast_natCast, hcount, Int.cast_max, Int.cast_sub, Int.cast_zero]
    apply max_le _ (by positivity)
    have h₁ := Int.ceil_lt_add_one (((t : ℚ) - N) / d)
    have h₂ := Int.le_ceil (((s : ℚ) - N) / d)
    have h₃ : ((t : ℚ) - N) / d - ((s : ℚ) - N) / d ≤ (H : ℚ) / d := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hd'.le
    linarith
  have h' : ((e.card : ℚ) : ℝ) ≤ (((H : ℚ) / d + 1 : ℚ) : ℝ) := Rat.cast_le.mpr h
  simpa using h'

theorem prefix_edge {N L d s t H q h : ℕ} {F : ℕ → ℝ} {C : ℝ}
    (hN : N < L) (hd : 0 < d) (hs : s ≤ t) (ht : t ≤ s + H)
    (hC : 0 ≤ C) (hF : ∀ m < L, |F m| ≤ C) :
    |prefixSum N d t q h F - prefixSum N d s q h F| ≤ ((H : ℝ) / d + 1) * C := by
  let e := (Ico s t).filter (fun p => Nat.ModEq d p N)
  let a (p : ℕ) : ℝ := if p.Prime ∧ p % q = h ∧ d ∣ N - p then F (N-p) else 0
  have he : prefixSum N d t q h F - prefixSum N d s q h F =
      ∑ p ∈ range N, if p ∈ e then a p else 0 := by
    unfold prefixSum
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hp' := mem_range.mp hp
    have hm : Nat.ModEq d p N ↔ d ∣ N - p := Nat.modEq_iff_dvd' hp'.le
    simp only [a, e, mem_filter, mem_Ico, hm]
    grind
  rw [he, ← sum_filter]
  calc
    _ ≤ ∑ p ∈ (range N).filter (· ∈ e), |a p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ (range N).filter (· ∈ e), C := by
      refine sum_le_sum fun p _ => ?_
      unfold a
      split
      · exact hF _ (by omega)
      · simpa using hC
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hC
      have hc : ((range N).filter (· ∈ e)).card ≤ e.card :=
        card_le_card fun p hp => (mem_filter.mp hp).2
      exact le_trans (Nat.cast_le.mpr hc) (edge_card hd ht N)

/-- Sum of absolute prefix values over all coarse endpoints and progression masks. -/
def grid (L H Q N d : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (L / H + 1), ∑ q ∈ range (Q + 1), ∑ h ∈ range (Q + 1),
    |prefixSum N d (j * H) q h F|

theorem grid_nonneg (L H Q N d : ℕ) (F : ℕ → ℝ) : 0 ≤ grid L H Q N d F := by
  unfold grid
  positivity

theorem prefix_le_grid {N L d t H Q q h : ℕ} {F : ℕ → ℝ} {C : ℝ}
    (hN : N < L) (hd : 0 < d) (ht : t ≤ L) (hH : 0 < H) (hq : q ≤ Q) (hh : h < q)
    (hC : 0 ≤ C) (hF : ∀ m < L, |F m| ≤ C) :
    |prefixSum N d t q h F| ≤ grid L H Q N d F + ((H : ℝ) / d + 1) * C := by
  have hlt : t ≤ t / H * H + H := by
    have h₁ := Nat.mod_add_div t H
    have h₂ := Nat.mod_lt t hH
    rw [mul_comm] at h₁
    omega
  have hsmall := prefix_edge (q := q) (h := h) hN hd (Nat.div_mul_le_self t H) hlt hC hF
  have hg : |prefixSum N d (t / H * H) q h F| ≤ grid L H Q N d F := by
    have hj : t / H ∈ range (L / H + 1) :=
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ht))
    unfold grid
    refine le_trans ?_ (single_le_sum (fun _ _ => by positivity) hj)
    refine le_trans ?_ (single_le_sum (fun _ _ => by positivity)
      (mem_range.mpr (show q < Q + 1 by omega)))
    exact single_le_sum (f := fun r => |prefixSum N d (t / H * H) q r F|)
      (fun _ _ => abs_nonneg _)
      (mem_range.mpr (show h < Q + 1 by omega))
  exact (abs_le.mpr (by
    obtain ⟨h₁, h₂⟩ := abs_le.mp hsmall
    obtain ⟨h₃, h₄⟩ := abs_le.mp hg
    constructor <;> linarith))

theorem reciprocal_sum (D : ℕ) :
    ∑ d ∈ Icc 1 D, (d : ℝ)⁻¹ ≤ 1 + Real.log D := by
  induction D with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      simp
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    have hs := Real.log_le_sub_one_of_pos (div_pos hn' hn1)
    rw [Real.log_div hn'.ne' hn1.ne'] at hs
    have hi : (n : ℝ) / (n + 1) - 1 = -((n : ℝ) + 1)⁻¹ := by
      field_simp
      ring
    rw [hi] at hs
    have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, sum_insert (by simp), Nat.cast_add, Nat.cast_one]
    linarith

/-- From a bound on total coarse-grid mass to all interval and progression
choices. The actual divisor and progression cutoffs may vary with the target. -/
theorem rows_of_grid {L H D Q N D' Q' : ℕ} {C T : ℝ} {F : ℕ → ℝ}
    (hN : N < L) (hH : 0 < H) (hd' : D' ≤ D) (hq' : Q' ≤ Q)
    (hC : 0 ≤ C) (hF : ∀ m < L, |F m| ≤ C)
    (ht : ∑ d ∈ Icc 1 D, grid L H Q N d F ≤ T) :
    RowsAt N D' Q' (shifted N F)
      (2 * (T + ((H : ℝ) * (1 + Real.log D) + D) * C)) := by
  let e (d : ℕ) := 2 * (grid L H Q N d F + ((H : ℝ) / d + 1) * C)
  have en (d : ℕ) : 0 ≤ e d := by
    unfold e
    have := grid_nonneg L H Q N d F
    positivity
  refine ⟨e, ?_, ?_⟩
  · intro d hd
    refine ⟨en d, ?_⟩
    intro l u q h _ hq hh
    by_cases hlu : l ≤ u
    · rw [row_eq_diff hlu]
      have hk (t : ℕ) : |prefixSum N d (min t N) q h F| ≤
          grid L H Q N d F + ((H : ℝ) / d + 1) * C :=
        prefix_le_grid hN (mem_Icc.mp hd).1 ((min_le_right t N).trans hN.le) hH
          (hq.trans hq') hh hC hF
      exact (abs_sub _ _).trans (by unfold e; linarith [hk (u+1), hk l])
    · rw [row_empty hlu]
      simpa using en d
  · have hsub : Icc 1 D' ⊆ Icc 1 D := by
      intro d hd
      exact mem_Icc.mpr ⟨(mem_Icc.mp hd).1, (mem_Icc.mp hd).2.trans hd'⟩
    apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => en d))
    unfold e
    simp only [div_eq_mul_inv, ← mul_sum, sum_add_distrib, ← sum_mul, sum_const,
      nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_one]
    exact mul_le_mul_of_nonneg_left
      (add_le_add ht (mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left (reciprocal_sum D) (Nat.cast_nonneg H)) le_rfl)
        hC)) (by norm_num)

end FixedLayers.Transfer

