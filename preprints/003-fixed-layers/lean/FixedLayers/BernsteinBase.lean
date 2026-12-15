module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
section

/-!
# Multinomial sampling and the positive Dirichlet reconstruction

All coordinates are labelled.  The base density includes the reciprocal of
the factorial of the number of labels.  We keep the total sample size explicit
to distinguish a common grid from a union of grids of different sizes.
-/

open Finset
open scoped Nat BigOperators
noncomputable section

namespace FixedLayers.Bernstein

variable {ι : Type*} [Fintype ι] {n : ℕ} {k : ι → ℕ} {x y : ι → ℝ}

/-- Multinomial sampling probability at a given count vector. -/
def bern (k : ι → ℕ) (x : ι → ℝ) : ℝ :=
  (Nat.multinomial univ k : ℝ) * ∏ i, x i ^ k i

/-- Grid mass for an ordered composition. -/
def gridMass (n : ℕ) (k : ι → ℕ) : ℝ :=
  (n : ℝ) / (((Fintype.card ι)! : ℝ) * ∏ i, (k i : ℝ))

/-- Reference density in coordinates omitting one component. -/
def density (x : ι → ℝ) : ℝ :=
  1 / (((Fintype.card ι)! : ℝ) * ∏ i, x i)

/-- Dirichlet density for positive integer parameters of total size n. -/
def dir (n : ℕ) (k : ι → ℕ) (x : ι → ℝ) : ℝ :=
  (((n - 1)! : ℝ) / ∏ i, ((k i - 1)! : ℝ)) * ∏ i, x i ^ (k i - 1)

/-- Reconstruction relative to the reference density, before truncation. -/
def smooth (n : ℕ) (s : Finset (ι → ℕ)) (z : (ι → ℕ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ k ∈ s, (z k / gridMass n k) * bern k x

theorem bern_eq (hs : ∑ i, k i = n) :
    bern k x = ((n ! : ℝ) / ∏ i, ((k i)! : ℝ)) * ∏ i, x i ^ k i := by
  have h : (∏ i, ((k i)! : ℝ)) * (Nat.multinomial univ k : ℝ) = (n ! : ℝ) := by
    exact_mod_cast (Nat.multinomial_spec univ k).trans (congrArg Nat.factorial hs)
  have hp : 0 < ∏ i, ((k i)! : ℝ) := by positivity
  unfold bern
  rw [← h, mul_div_cancel_left₀ _ hp.ne']

theorem bern_nonneg (hx : ∀ i, 0 ≤ x i) (k : ι → ℕ) : 0 ≤ bern k x := by
  unfold bern
  exact mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun i _ => pow_nonneg (hx i) _)

theorem bern_mono (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) (k : ι → ℕ) :
    bern k x ≤ bern k y := by
  unfold bern
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ ?_ ?_) (Nat.cast_nonneg _)
  · exact fun i _ => pow_nonneg (hx i) _
  · exact fun i _ => pow_le_pow_left₀ (hx i) (hxy i) _

theorem sum_bern [DecidableEq ι] (n : ℕ) (x : ι → ℝ) :
    ∑ k ∈ piAntidiag univ n, bern k x = (∑ i, x i) ^ n :=
  (sum_pow_eq_sum_piAntidiag univ x n).symm

theorem sum_bern_le (hx : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1)
    {s : Finset (ι → ℕ)} (hs : ∀ k ∈ s, ∑ i, k i = n) :
    ∑ k ∈ s, bern k x ≤ 1 := by
  classical
  have hsub : s ⊆ piAntidiag univ n := fun k hk => mem_piAntidiag.mpr
    ⟨hs k hk, fun i _ => mem_univ i⟩
  calc
    _ ≤ ∑ k ∈ piAntidiag univ n, bern k x :=
      sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => bern_nonneg hx k
    _ = 1 := by rw [sum_bern, hx1, one_pow]

theorem gridMass_pos (hn : 0 < n) (hk : ∀ i, 0 < k i) : 0 < gridMass n k := by
  have hp : 0 < ∏ i, (k i : ℝ) := prod_pos fun i _ => Nat.cast_pos.mpr (hk i)
  unfold gridMass
  positivity

private lemma cast_factorial_pred {a : ℕ} (ha : 0 < a) :
    (a ! : ℝ) = (a : ℝ) * ((a - 1)! : ℝ) := by
  cases a with
  | zero => omega
  | succ a => simp [Nat.factorial_succ]

/-- Exact density identity on the open simplex, including dimension zero. -/
theorem gridMass_mul_dir (hn : 0 < n) (hk : ∀ i, 0 < k i)
    (hs : ∑ i, k i = n) (hx : ∀ i, 0 < x i) :
    gridMass n k * dir n k x = bern k x * density x := by
  have hp : (∏ i, ((k i)! : ℝ)) =
      (∏ i, (k i : ℝ)) * ∏ i, ((k i - 1)! : ℝ) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => cast_factorial_pred (hk i)
  have hq : (∏ i, x i ^ k i) = (∏ i, x i) * ∏ i, x i ^ (k i - 1) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simpa [Nat.sub_add_cancel (hk i)] using pow_succ' (x i) (k i - 1)
  have h₁ : 0 < ∏ i, (k i : ℝ) := prod_pos fun i _ => Nat.cast_pos.mpr (hk i)
  have h₂ : 0 < ∏ i, x i := prod_pos fun i _ => hx i
  have h₃ : 0 < ∏ i, ((k i - 1)! : ℝ) := by positivity
  rw [bern_eq hs, hp, hq, cast_factorial_pred hn]
  unfold gridMass dir density
  field_simp

theorem smooth_mul_density (hn : 0 < n) (hx : ∀ i, 0 < x i)
    {s : Finset (ι → ℕ)} (hs : ∀ k ∈ s, ∑ i, k i = n)
    (hk : ∀ k ∈ s, ∀ i, 0 < k i) (z : (ι → ℕ) → ℝ) :
    smooth n s z x * density x = ∑ k ∈ s, z k * dir n k x := by
  rw [smooth, sum_mul]
  refine sum_congr rfl fun k h => ?_
  have hm := (gridMass_pos hn (hk k h)).ne'
  rw [mul_assoc, ← gridMass_mul_dir hn (hk k h) (hs k h) hx, ← mul_assoc,
    div_mul_cancel₀ _ hm]

/-- Any subset of the positive count vectors can be retained.  This is
useful when deleting grid points close to a coordinate hyperplane. -/
theorem smooth_bounds (hn : 0 < n) (hx : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1)
    {s : Finset (ι → ℕ)} (hs : ∀ k ∈ s, ∑ i, k i = n)
    (hk : ∀ k ∈ s, ∀ i, 0 < k i) {C : ℝ} (hC : 0 ≤ C)
    {z : (ι → ℕ) → ℝ}
    (hz : ∀ k ∈ s, -gridMass n k ≤ z k ∧ z k ≤ C * gridMass n k) :
    -1 ≤ smooth n s z x ∧ smooth n s z x ≤ C := by
  have h := sum_bern_le hx hx1 hs
  constructor
  · calc
      -1 ≤ -(∑ k ∈ s, bern k x) := neg_le_neg h
      _ = ∑ k ∈ s, -1 * bern k x := by simp
      _ ≤ smooth n s z x := by
        refine sum_le_sum fun k hk' => mul_le_mul_of_nonneg_right ?_ (bern_nonneg hx k)
        rw [le_div_iff₀ (gridMass_pos hn (hk k hk'))]
        simpa using (hz k hk').1
  · calc
      smooth n s z x ≤ ∑ k ∈ s, C * bern k x := by
        refine sum_le_sum fun k hk' => mul_le_mul_of_nonneg_right ?_ (bern_nonneg hx k)
        exact (div_le_iff₀ (gridMass_pos hn (hk k hk'))).mpr (hz k hk').2
      _ = C * ∑ k ∈ s, bern k x := (mul_sum ..).symm
      _ ≤ C := by simpa using mul_le_mul_of_nonneg_left h hC

end FixedLayers.Bernstein

end
end

section

/-!
# Sampling commutes with taking an ordered subtuple

The proof uses the generating polynomial of the marked counts. It treats
empty markings and count vectors with zero entries in the same calculation.
-/

open Finset
noncomputable section

namespace FixedLayers.Bernstein

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ]

section Generating

open MvPolynomial

private def tag (e : ρ ↪ ι) (i : ι) : MvPolynomial ρ ℝ :=
  Function.extend e X (fun _ => 1) i

omit [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ] in
private theorem tag_marked (e : ρ ↪ ι) (r : ρ) : tag e (e r) = X r :=
  e.injective.extend_apply _ _ r

omit [Fintype ι] [DecidableEq ι] [DecidableEq ρ] in
private theorem tag_other (e : ρ ↪ ι) {i : ι} (hi : i ∉ univ.map e) :
    tag e i = 1 := by
  refine Function.extend_apply' _ _ _ ?_
  exact fun ⟨r, hr⟩ => hi (mem_map.mpr ⟨r, mem_univ _, hr⟩)

private theorem tag_sum (e : ρ ↪ ι) {x : ι → ℝ} (hx : ∑ i, x i = 1) :
    ∑ i, C (x i) * tag e i =
      1 + ∑ r, C (x (e r)) * (X r - 1) := by
  have h : ∑ i, C (x i) * (tag e i - 1) =
      ∑ r, C (x (e r)) * (X r - 1) := by
    rw [← sum_subset (f := fun i => C (x i) * (tag e i - 1))
      (subset_univ (univ.map e)) (fun i _ hi => by
      rw [tag_other e hi, sub_self, mul_zero]), sum_map]
    simp only [tag_marked]
  rw [← h]
  simp_rw [mul_sub, mul_one, sum_sub_distrib, ← map_sum, hx, map_one]
  ring

private theorem tag_prod (e : ρ ↪ ι) (k : ι → ℕ) :
    ∏ i, (tag e i) ^ k i = ∏ r, X r ^ k (e r) := by
  rw [← prod_subset (f := fun i => (tag e i) ^ k i)
    (subset_univ (univ.map e)) (fun i _ hi => by
    rw [tag_other e hi, one_pow]), prod_map]
  simp only [tag_marked]

private theorem marked_pgf (e : ρ ↪ ι) (n : ℕ) {x : ι → ℝ} (hx : ∑ i, x i = 1) :
    ∑ k ∈ piAntidiag univ n, C (bern k x) * ∏ r, X r ^ k (e r) =
      (1 + ∑ r, C (x (e r)) * (X r - 1)) ^ n := by
  rw [← tag_sum e hx, sum_pow_eq_sum_piAntidiag]
  refine sum_congr rfl fun k _ => ?_
  rw [← tag_prod e k, bern, map_mul, map_natCast, map_prod]
  simp only [mul_pow, prod_mul_distrib, map_pow, mul_assoc]

private def exponent (u : ρ → ℕ) : ρ →₀ ℕ :=
  Finsupp.indicator univ fun i _ => u i

private theorem exponent_inj : Function.Injective (exponent (ρ := ρ)) := by
  intro a b h
  funext i
  simpa [exponent, Finsupp.indicator_apply] using DFunLike.congr_fun h i

private theorem test_poly (e : ρ ↪ ι) (n : ℕ) (x : ι → ℝ)
    (f : (ρ → ℕ) → ℝ) (s : Finset (ρ → ℕ))
    (hs : ∀ k ∈ piAntidiag univ n, k ∘ e ∈ s) :
    ∑ k ∈ piAntidiag univ n, bern k x * f (k ∘ e) =
      ∑ u ∈ s, (∑ k ∈ piAntidiag univ n,
        C (bern k x) * ∏ r, X r ^ k (e r)).coeff (exponent u) * f u := by
  simp_rw [coeff_sum, sum_mul]
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun k hk => ?_
  have h (u : ρ → ℕ) :
      (C (bern k x) * ∏ r, X r ^ k (e r)).coeff (exponent u) =
        bern k x * (if u = k ∘ e then 1 else 0) := by
    rw [coeff_C_mul, coeff_prod_X_pow]
    change bern k x * (if exponent u = exponent (k ∘ e) then 1 else 0) = _
    simp only [exponent_inj.eq_iff]
  simp_rw [h]
  simp [mul_ite, ite_mul, hs k hk]

end Generating

/-- Equality of all marked count laws when the marked parameters agree.
The two ambient label sets may have different sizes. -/
theorem marked_law (e : ρ ↪ ι) (d : ρ ↪ κ) (n : ℕ) {x : ι → ℝ} {y : κ → ℝ}
    (hx : ∑ i, x i = 1) (hy : ∑ i, y i = 1) (he : ∀ r, x (e r) = y (d r))
    (f : (ρ → ℕ) → ℝ) :
    ∑ k ∈ piAntidiag univ n, bern k x * f (k ∘ e) =
      ∑ k ∈ piAntidiag univ n, bern k y * f (k ∘ d) := by
  let s := (piAntidiag univ n).image (fun k => k ∘ e) ∪
    (piAntidiag univ n).image (fun k => k ∘ d)
  have h₁ : ∀ k ∈ piAntidiag univ n, k ∘ e ∈ s :=
    fun k hk => mem_union_left _ (mem_image.mpr ⟨k, hk, rfl⟩)
  have h₂ : ∀ k ∈ piAntidiag univ n, k ∘ d ∈ s :=
    fun k hk => mem_union_right _ (mem_image.mpr ⟨k, hk, rfl⟩)
  rw [test_poly e n x f s h₁, test_poly d n y f s h₂, marked_pgf e n hx, marked_pgf d n hy]
  simp only [he]

end FixedLayers.Bernstein

end
end
