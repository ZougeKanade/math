module

public import FixedLayers.BernsteinBase
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section

/-!
# Integer moments on an open simplex

We use ordinary Lebesgue measure in the last coordinates, with the first
coordinate equal to the prescribed total minus their sum. This convention
gives mass one in dimension zero and introduces no Euclidean surface factor.
-/

open Finset MeasureTheory Set
open scoped Nat BigOperators
noncomputable section

namespace FixedLayers.Bernstein

/-- The chart for a simplex with total mass t, excluding its faces. -/
def openChart (j : ℕ) (t : ℝ) : Set (Fin j → ℝ) :=
  {y | (∀ i, 0 < y i) ∧ (∑ i, y i) < t}

/-- Restore the omitted first coordinate. -/
def fill {j : ℕ} (t : ℝ) (y : Fin j → ℝ) : Fin (j + 1) → ℝ :=
  Fin.cons (t - ∑ i, y i) y

variable {j : ℕ} {t : ℝ}

theorem openChart_isOpen (j : ℕ) (t : ℝ) : IsOpen (openChart j t) := by
  have h : IsOpen (⋂ i : Fin j, {y : Fin j → ℝ | 0 < y i}) :=
    isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have h' : IsOpen {y : Fin j → ℝ | (∑ i, y i) < t} :=
    isOpen_lt (by fun_prop) continuous_const
  have he : openChart j t = (⋂ i : Fin j, {y : Fin j → ℝ | 0 < y i}) ∩
      {y : Fin j → ℝ | (∑ i, y i) < t} := by
    ext y
    simp [openChart]
  rw [he]
  exact h.inter h'

theorem openChart_measurable (j : ℕ) (t : ℝ) : MeasurableSet (openChart j t) :=
  (openChart_isOpen j t).measurableSet

theorem openChart_subset (j : ℕ) (t : ℝ) :
    openChart j t ⊆ Icc 0 (fun _ => t) := by
  intro y hy
  refine ⟨fun i => (hy.1 i).le, fun i => le_trans ?_ hy.2.le⟩
  exact single_le_sum (f := y) (fun i _ => (hy.1 i).le) (mem_univ i)

theorem integrableOn_openChart {f : (Fin j → ℝ) → ℝ} (hf : Continuous f) (t : ℝ) :
    IntegrableOn f (openChart j t) volume :=
  hf.integrableOn_Icc.mono_set (openChart_subset j t)

theorem fill_pos {y : Fin j → ℝ} (hy : y ∈ openChart j t) :
    ∀ i, 0 < fill t y i := by
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa [fill] using sub_pos.mpr hy.2
  · simpa [fill] using hy.1 i

theorem sum_fill (t : ℝ) (y : Fin j → ℝ) : ∑ i, fill t y i = t := by
  simp [Fin.sum_univ_succ, fill]

private theorem beta_step (a b : ℕ) (t : ℝ) :
    ((a : ℝ) + 1) * (∫ x in (0 : ℝ)..t, x ^ a * (t - x) ^ b) =
      t ^ (a + 1) * (0 : ℝ) ^ b +
      (b : ℝ) * (∫ x in (0 : ℝ)..t, x ^ (a+1) * (t - x) ^ (b-1)) := by
  have hu (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ (a+1)) (((a : ℝ) + 1) * x ^ a) x := by
    simpa using hasDerivAt_pow (a+1) x
  have hv (x : ℝ) : HasDerivAt (fun x : ℝ => (t-x) ^ b)
      (-(b : ℝ) * (t-x) ^ (b-1)) x := by
    simpa using ((hasDerivAt_id' x).const_sub t).fun_pow b
  have hu' : Continuous (fun x : ℝ => ((a : ℝ) + 1) * x ^ a) := by fun_prop
  have hv' : Continuous (fun x : ℝ => -(b : ℝ) * (t-x) ^ (b-1)) := by fun_prop
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := t)
    (u := fun x : ℝ => x ^ (a+1)) (v := fun x : ℝ => (t-x) ^ b)
    (u' := fun x => ((a : ℝ) + 1) * x ^ a) (v' := fun x => -(b : ℝ) * (t-x) ^ (b-1))
    (by fun_prop) (by fun_prop) (fun x _ => hu x) (fun x _ => hv x)
    (hu'.intervalIntegrable _ _) (hv'.intervalIntegrable _ _)
  have h₁ (x : ℝ) : x ^ (a+1) * (-(b : ℝ) * (t-x) ^ (b-1)) =
      -(b : ℝ) * (x ^ (a+1) * (t-x) ^ (b-1)) := by ring
  simp only [h₁, mul_assoc, intervalIntegral.integral_const_mul, sub_self,
    zero_pow (Nat.succ_ne_zero a), zero_mul, sub_zero] at he
  linarith

/-- The scaled beta integral for nonnegative integer exponents. -/
theorem beta_moment (a b : ℕ) (ht : 0 < t) :
    ∫ x in Ioo 0 t, x ^ a * (t - x) ^ b =
      t ^ (a + b + 1) * (((a ! : ℝ) * (b ! : ℝ)) / ((a + b + 1)! : ℝ)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
  induction b generalizing a with
  | zero =>
    apply mul_left_cancel₀ (by positivity : ((a : ℝ) + 1) ≠ 0)
    rw [beta_step]
    simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
    field_simp
  | succ b ih =>
    apply mul_left_cancel₀ (by positivity : ((a : ℝ) + 1) ≠ 0)
    rw [beta_step, zero_pow (Nat.succ_ne_zero b), mul_zero, zero_add,
      Nat.succ_sub_one, ih, show a + b.succ = (a+1) + b by omega,
      Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    ring

/-- Fubini in the first coordinate, with the other coordinates outermost. -/
theorem integral_cons {f : (Fin (j + 1) → ℝ) → ℝ} (hf : Integrable f volume) :
    ∫ x, f x = ∫ y : Fin j → ℝ, ∫ u : ℝ, f (Fin.cons u y) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (j + 1) => ℝ) 0).symm
  rw [← h.integral_comp']
  have hi := (h.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hf
  refine (integral_prod_symm _ hi).trans ?_
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.zero_succAbove, cast_eq, Function.comp_apply]

theorem cons_mem_openChart (u : ℝ) (y : Fin j → ℝ) :
    Fin.cons u y ∈ openChart (j + 1) t ↔
      y ∈ openChart j t ∧ u ∈ Ioo 0 (t - ∑ i, y i) := by
  simp only [openChart, mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.sum_univ_succ, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨hu, hy⟩, hs⟩
    exact ⟨⟨hy, by linarith⟩, hu, by linarith⟩
  · rintro ⟨⟨hy, _⟩, hu, hs⟩
    exact ⟨⟨hu, hy⟩, by linarith⟩

/-- Slice a simplex in a single free coordinate. -/
theorem integral_openChart_cons {f : (Fin (j + 1) → ℝ) → ℝ}
    (hf : IntegrableOn f (openChart (j + 1) t) volume) :
    ∫ x in openChart (j + 1) t, f x =
      ∫ y in openChart j t, ∫ u in Ioo 0 (t - ∑ i, y i), f (Fin.cons u y) := by
  classical
  rw [← integral_indicator (openChart_measurable _ _),
    integral_cons ((integrable_indicator_iff (openChart_measurable _ _)).mpr hf),
    ← integral_indicator (openChart_measurable _ _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ openChart j t
  · rw [indicator_of_mem hy, ← integral_indicator measurableSet_Ioo]
    simp only [indicator, cons_mem_openChart, hy, true_and]
  · simp only [indicator, cons_mem_openChart, hy, false_and, ite_false, integral_zero]

/-- An ordered monomial, with a separate exponent for the omitted coordinate. -/
def monoChart (t : ℝ) (a : ℕ) (k : Fin j → ℕ) (y : Fin j → ℝ) : ℝ :=
  (t - ∑ i, y i) ^ a * ∏ i, y i ^ k i

theorem continuous_monoChart (t : ℝ) (a : ℕ) (k : Fin j → ℕ) :
    Continuous (monoChart t a k) := by
  unfold monoChart
  fun_prop

private theorem slice_mono (a : ℕ) (k : Fin (j + 1) → ℕ) {y : Fin j → ℝ}
    (hy : y ∈ openChart j t) :
    (∫ u in Ioo 0 (t - ∑ i, y i), monoChart t a k (Fin.cons u y)) =
      (((k 0)! : ℝ) * (a ! : ℝ) / ((k 0 + a + 1)! : ℝ)) *
        monoChart t (k 0 + a + 1) (fun i => k i.succ) y := by
  have h (u : ℝ) :
      monoChart t a k (Fin.cons u y) =
        (u ^ k 0 * ((t - ∑ i, y i) - u) ^ a) * ∏ i, y i ^ k i.succ := by
    simp only [monoChart, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [show t - (u + ∑ i, y i) = t - ∑ i, y i - u by ring]
    ring
  simp_rw [h]
  rw [integral_mul_const, beta_moment _ _ (sub_pos.mpr hy.2), monoChart]
  ring

/-- Multivariate beta integral in the precise off-face chart. -/
theorem integral_monoChart (t : ℝ) (ht : 0 < t) (a : ℕ) (k : Fin j → ℕ) :
    (∫ y in openChart j t, monoChart t a k y) =
      t ^ (a + (∑ i, k i) + j) *
        (((a ! : ℝ) * ∏ i, ((k i)! : ℝ)) / ((a + (∑ i, k i) + j)! : ℝ)) := by
  induction j generalizing a with
  | zero =>
    have he : openChart 0 t = Set.univ := by
      ext y
      simp [openChart, ht]
    rw [he, setIntegral_univ, Measure.volume_pi_eq_dirac (fun _ => 0), integral_dirac]
    simp [monoChart, div_self (by positivity : (a ! : ℝ) ≠ 0)]
  | succ j ih =>
    rw [integral_openChart_cons (integrableOn_openChart (continuous_monoChart t a k) t),
      setIntegral_congr_fun (openChart_measurable _ _)
        (g := fun y => (((k 0)! : ℝ) * (a ! : ℝ) / ((k 0 + a + 1)! : ℝ)) *
          monoChart t (k 0 + a + 1) (fun i => k i.succ) y)
        (fun _ hy => slice_mono a k hy),
      integral_const_mul, ih, Fin.sum_univ_succ, Fin.prod_univ_succ]
    rw [show a + (k 0 + ∑ i : Fin j, k i.succ) + j.succ =
      k 0 + a + 1 + (∑ i : Fin j, k i.succ) + j by omega]
    have h : (((k 0 + a + 1)! : ℝ)) ≠ 0 := by positivity
    field_simp
    <;> ring

end FixedLayers.Bernstein

end
end

section

/-!
# Dirichlet normalization in the first-coordinate chart

These identities use the genuine integral over the open simplex.  The grid
mass identity holds for every positive composition, also for one label.
-/

open Finset MeasureTheory
open scoped Nat
noncomputable section

namespace FixedLayers.Bernstein

variable {j n : ℕ} {k : Fin (j+1) → ℕ}

theorem continuous_fill (t : ℝ) : Continuous (fill (j := j) t) := by
  rw [continuous_pi_iff]
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [fill, Fin.cons_zero]
    fun_prop
  · simp only [fill, Fin.cons_succ]
    exact continuous_apply _

theorem continuous_dir (n : ℕ) (k : Fin (j+1) → ℕ) : Continuous (dir n k) := by
  unfold dir
  fun_prop

theorem integrableOn_dir (n : ℕ) (k : Fin (j+1) → ℕ) (t : ℝ) :
    IntegrableOn (fun y => dir n k (fill t y)) (openChart j t) volume :=
  integrableOn_openChart ((continuous_dir n k).comp (continuous_fill t)) t

private theorem pred_total (hk : ∀ i, 0 < k i) (hs : ∑ i, k i = n) :
    k 0 - 1 + (∑ i : Fin j, (k i.succ - 1)) + j = n - 1 := by
  have h : (∑ i : Fin j, (k i.succ - 1)) + j = ∑ i : Fin j, k i.succ := by
    calc
      _ = (∑ i : Fin j, (k i.succ - 1)) + ∑ _i : Fin j, 1 := by simp
      _ = _ := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hk _)
  rw [Fin.sum_univ_succ] at hs
  have := hk 0
  omega

theorem integral_dir_scaled (hk : ∀ i, 0 < k i) (hs : ∑ i, k i = n)
    {t : ℝ} (ht : 0 < t) :
    ∫ y in openChart j t, dir n k (fill t y) = t ^ (n - 1) := by
  have he (y : Fin j → ℝ) :
      dir n k (fill t y) =
        (((n - 1)! : ℝ) / ∏ i, ((k i - 1)! : ℝ)) *
          monoChart t (k 0 - 1) (fun i => k i.succ - 1) y := by
    simp only [dir, monoChart, fill, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp_rw [he]
  rw [integral_const_mul, integral_monoChart _ ht, pred_total hk hs, Fin.prod_univ_succ]
  have h : 0 < ∏ i : Fin j, ((k i.succ - 1)! : ℝ) := by positivity
  field_simp

theorem integral_dir (hk : ∀ i, 0 < k i) (hs : ∑ i, k i = n) :
    ∫ y in openChart j 1, dir n k (fill 1 y) = 1 := by
  rw [integral_dir_scaled hk hs zero_lt_one, one_pow]

theorem integrableOn_bern_density (hn : 0 < n) (hk : ∀ i, 0 < k i)
    (hs : ∑ i, k i = n) :
    IntegrableOn (fun y => bern k (fill 1 y) * density (fill 1 y))
      (openChart j 1) volume :=
  IntegrableOn.congr_fun ((integrableOn_dir n k 1).const_mul (gridMass n k))
    (fun _ hy => gridMass_mul_dir hn hk hs (fill_pos hy)) (openChart_measurable j 1)

theorem integral_bern_density (hn : 0 < n) (hk : ∀ i, 0 < k i)
    (hs : ∑ i, k i = n) :
    ∫ y in openChart j 1, bern k (fill 1 y) * density (fill 1 y) = gridMass n k := by
  rw [setIntegral_congr_fun (openChart_measurable j 1)
    (g := fun y => gridMass n k * dir n k (fill 1 y))
    (fun _ hy => (gridMass_mul_dir hn hk hs (fill_pos hy)).symm),
    integral_const_mul, integral_dir hk hs, mul_one]

end FixedLayers.Bernstein

end
end

section

/-!
# Uniform continuity and concentration of multinomial kernels

The overlap of the two count laws dominates the count weights at the
coordinatewise minimum. This gives a variation bound without derivatives.
The lower-tail estimate uses a single exponential tilt for a set of labels.
-/

open Finset
open scoped BigOperators
noncomputable section

namespace FixedLayers.Bernstein

variable {ι : Type*} [Fintype ι] {n : ℕ} {x y : ι → ℝ}

/-- A bound uniform over any selection of grid points. -/
theorem sum_abs_bern_sub_le (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hx1 : ∑ i, x i = 1) (hy1 : ∑ i, y i = 1)
    {s : Finset (ι → ℕ)} (hs : ∀ k ∈ s, ∑ i, k i = n) :
    ∑ k ∈ s, |bern k x - bern k y| ≤ 2 * n * ∑ i, |x i - y i| := by
  classical
  let m : ι → ℝ := fun i => min (x i) (y i)
  have hm : ∀ i, 0 ≤ m i := fun i => le_min (hx i) (hy i)
  have hm0 : 0 ≤ ∑ i, m i := sum_nonneg fun i _ => hm i
  have hdist : 1 - ∑ i, m i ≤ ∑ i, |x i - y i| := by
    rw [← hx1, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    dsimp [m]
    rcases le_total (x i) (y i) with h | h
    · rw [min_eq_left h, sub_self]
      exact abs_nonneg _
    · rw [min_eq_right h]
      exact le_abs_self _
  have hpow := one_add_mul_le_pow (a := (∑ i, m i) - 1) (by linarith) n
  rw [show 1 + ((∑ i, m i) - 1) = ∑ i, m i by ring] at hpow
  have hsub : s ⊆ piAntidiag univ n := fun k hk => mem_piAntidiag.mpr
    ⟨hs k hk, fun i _ => mem_univ i⟩
  calc
    _ ≤ ∑ k ∈ piAntidiag univ n, |bern k x - bern k y| :=
      sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => abs_nonneg _
    _ ≤ ∑ k ∈ piAntidiag univ n, (bern k x + bern k y - 2 * bern k m) := by
      refine sum_le_sum fun k _ => ?_
      have hx' := bern_mono (y := x) hm (fun i => min_le_left _ _) k
      have hy' := bern_mono (y := y) hm (fun i => min_le_right _ _) k
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    _ ≤ _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_bern, sum_bern,
        sum_bern, hx1, hy1, one_pow]
      linarith [mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg (α := ℝ) n)]

/-- Polynomial smoothing has an explicit l1 continuity bound. -/
theorem smooth_sub_le (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hx1 : ∑ i, x i = 1) (hy1 : ∑ i, y i = 1)
    {s : Finset (ι → ℕ)} (hs : ∀ k ∈ s, ∑ i, k i = n)
    {C : ℝ} (hC : 0 ≤ C) {z : (ι → ℕ) → ℝ}
    (hz : ∀ k ∈ s, |z k / gridMass n k| ≤ C) :
    |smooth n s z x - smooth n s z y| ≤ C * (2 * n * ∑ i, |x i - y i|) := by
  rw [smooth, smooth, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_abs_bern_sub_le hx hy hx1 hy1 hs) hC)
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (hz k hk) (abs_nonneg _)

section Tilt

variable [DecidableEq ι]

private theorem tilt_moment (s : Finset ι) (a : ℝ)
    (hx1 : ∑ i, x i = 1) (n : ℕ) :
    (∑ k ∈ piAntidiag univ n, bern k x * Real.exp (-(a * ∑ i ∈ s, (k i : ℝ)))) =
      (1 - (1 - Real.exp (-a)) * ∑ i ∈ s, x i) ^ n := by
  let w : ι → ℝ := fun i => if i ∈ s then Real.exp (-a) else 1
  have hw : ∑ i, (x i * w i) = 1 - (1 - Real.exp (-a)) * ∑ i ∈ s, x i := by
    have hi (i : ι) : x i * w i =
        x i - (1 - Real.exp (-a)) * (if i ∈ s then x i else 0) := by
      by_cases h : i ∈ s <;> simp [w, h] <;> ring
    simp_rw [hi]
    rw [sum_sub_distrib, ← mul_sum, sum_ite_mem_eq, hx1]
  rw [← hw, ← sum_bern]
  refine sum_congr rfl fun k _ => ?_
  have hp : (∏ i, (w i) ^ k i) = Real.exp (-(a * ∑ i ∈ s, (k i : ℝ))) := by
    have hi (i : ι) : (w i) ^ k i =
        if i ∈ s then Real.exp (-(a * (k i : ℝ))) else 1 := by
      by_cases h : i ∈ s
      · simp only [w, h, if_true, ← Real.exp_nat_mul]
        congr 1
        ring
      · simp [w, h]
    simp_rw [hi]
    rw [prod_ite_mem_eq, ← Real.exp_sum, sum_neg_distrib, ← mul_sum]
  simp only [bern, mul_pow, prod_mul_distrib, hp, mul_assoc]

private theorem tilt_base {a μ β : ℝ} (ha : 0 < a) (hμ : μ ≤ 1) (hβ : 0 ≤ β)
    (hgap : β + 2 * a ≤ μ) :
    0 ≤ 1 - (1 - Real.exp (-a)) * μ ∧
    1 - (1 - Real.exp (-a)) * μ ≤ Real.exp (-(a * (β + a))) := by
  have hμ0 : 0 ≤ μ := by linarith
  have h₁ : Real.exp (-a) ≤ 1 - a + a ^ 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    refine (div_le_iff₀ (Real.exp_pos _)).mpr ?_
    have h : 0 ≤ 1 - a + a ^ 2 := by nlinarith [sq_nonneg (a - 1/2)]
    have h' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp a) h
    nlinarith [show 0 ≤ a ^ 3 by positivity]
  constructor
  · nlinarith [mul_nonneg (Real.exp_pos (-a)).le hμ0]
  · refine le_trans ?_ (Real.add_one_le_exp _)
    have h₂ := mul_le_mul_of_nonneg_right h₁ hμ0
    have h₃ := mul_le_mul_of_nonneg_left hgap ha.le
    have h₄ := mul_le_mul_of_nonneg_left hμ (sq_nonneg a)
    nlinarith

/-- A lower tail uniform in the ambient dimension and the set of labels.
The sum may run over any subset of the indicated bad count vectors. -/
theorem bern_lower_tail (hx : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1)
    (s : Finset ι) {β a : ℝ} (hβ : 0 ≤ β) (ha : 0 < a)
    (hgap : β + 2 * a ≤ ∑ i ∈ s, x i)
    {b : Finset (ι → ℕ)} (hb : ∀ k ∈ b, ∑ i, k i = n)
    (hlow : ∀ k ∈ b, ∑ i ∈ s, (k i : ℝ) ≤ (n : ℝ) * β) :
    ∑ k ∈ b, bern k x ≤ Real.exp (-(a^2) * n) := by
  have hμ : ∑ i ∈ s, x i ≤ 1 := by
    rw [← hx1]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hx i
  obtain ⟨h₀, h₁⟩ := tilt_base ha hμ hβ hgap
  have hsub : b ⊆ piAntidiag univ n := fun k hk => mem_piAntidiag.mpr
    ⟨hb k hk, fun i _ => mem_univ i⟩
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-(a * ((n : ℝ) * β))))
  rw [sum_mul, ← Real.exp_add]
  calc
    _ ≤ ∑ k ∈ b, bern k x * Real.exp (-(a * ∑ i ∈ s, (k i : ℝ))) := by
      refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (bern_nonneg hx k)
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hlow k hk) ha.le))
    _ ≤ ∑ k ∈ piAntidiag univ n, bern k x * Real.exp (-(a * ∑ i ∈ s, (k i : ℝ))) :=
      sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
        mul_nonneg (bern_nonneg hx k) (Real.exp_pos _).le
    _ ≤ (Real.exp (-(a * (β + a)))) ^ n := by
      rw [tilt_moment s a hx1]
      exact pow_le_pow_left₀ h₀ h₁ n
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

end Tilt

end FixedLayers.Bernstein

end
end
