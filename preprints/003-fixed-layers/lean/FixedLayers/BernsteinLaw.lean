module

public import FixedLayers.Bernstein
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Aggregation of positive integer Dirichlet coordinates

Multiplication by a coordinate adds one to the corresponding parameter and
multiplies by its mean. Thus all polynomial tests on an ordered set of
coordinates depend only on the selected parameters and the total. Uniform
approximation on a cube identifies the marked measures.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Nat BigOperators ENNReal
noncomputable section

namespace FixedLayers.Bernstein

variable {j d r n : ℕ} {k : Fin (j+1) → ℕ} {l : Fin (d+1) → ℕ}

/-- Increment a single label. -/
def bump (k : Fin (j+1) → ℕ) (i v : Fin (j+1)) := k v + if v = i then 1 else 0

theorem bump_pos (hk : ∀ i, 0 < k i) (i : Fin (j+1)) : ∀ v, 0 < bump k i v :=
  fun v => (hk v).trans_le (Nat.le_add_right _ _)

theorem sum_bump (hs : ∑ i, k i = n) (i : Fin (j+1)) :
    ∑ v, bump k i v = n + 1 := by
  simp [bump, sum_add_distrib, hs]

private theorem bump_factorial (hk : ∀ i, 0 < k i) (i : Fin (j+1)) :
    (∏ v, ((bump k i v - 1)! : ℝ)) = (∏ v, ((k v - 1)! : ℝ)) * k i := by
  have hi (v : Fin (j+1)) :
      ((bump k i v - 1)! : ℝ) = ((k v - 1)! : ℝ) * (if v = i then (k i : ℝ) else 1) := by
    by_cases hv : v = i
    · subst v
      simp only [bump, ite_true, Nat.add_sub_cancel]
      have h : (k i)! = k i * (k i - 1)! := by
        have hp := hk i
        cases he : k i with
        | zero => omega
        | succ a => simp [Nat.factorial_succ]
      rw [h, Nat.cast_mul, mul_comm]
    · simp [bump, hv]
  simp_rw [hi]
  rw [prod_mul_distrib]
  simp

private theorem bump_power (hk : ∀ i, 0 < k i) (i : Fin (j+1)) (x : Fin (j+1) → ℝ) :
    (∏ v, x v ^ (bump k i v - 1)) = (∏ v, x v ^ (k v - 1)) * x i := by
  have hi (v : Fin (j+1)) :
      x v ^ (bump k i v - 1) = x v ^ (k v - 1) * (if v = i then x i else 1) := by
    by_cases hv : v = i
    · subst v
      simp only [bump, ite_true, Nat.add_sub_cancel, ← pow_succ, Nat.sub_add_cancel (hk i)]
    · simp [bump, hv]
  simp_rw [hi]
  rw [prod_mul_distrib]
  simp

theorem dir_mul_coordinate (hk : ∀ i, 0 < k i) (hs : ∑ i, k i = n)
    (i : Fin (j+1)) (x : Fin (j+1) → ℝ) :
    dir n k x * x i = ((k i : ℝ) / n) * dir (n+1) (bump k i) x := by
  have hn : 0 < n := by
    rw [← hs]
    exact (hk i).trans_le (single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ i))
  have hfac : (n ! : ℝ) = (n : ℝ) * ((n-1)! : ℝ) := by
    cases n with
    | zero => omega
    | succ a => simp [Nat.factorial_succ]
  have hp : 0 < ∏ v, ((k v - 1)! : ℝ) := by positivity
  have hi := hk i
  rw [dir, dir, Nat.add_sub_cancel, hfac, bump_factorial hk, bump_power hk]
  field_simp

/-- Marked parameter maps in the first-coordinate chart. -/
def mark (e : Fin r ↪ Fin (j+1)) (y : Fin j → ℝ) : Fin r → ℝ :=
  fill 1 y ∘ e

theorem continuous_mark (e : Fin r ↪ Fin (j+1)) : Continuous (mark e) :=
  continuous_pi fun i => (continuous_apply (e i)).comp (continuous_fill 1)

theorem mark_cube (e : Fin r ↪ Fin (j+1)) {y : Fin j → ℝ} (hy : y ∈ openChart j 1) :
    mark e y ∈ Set.Icc 0 (fun _ => 1) := by
  have hp := fill_pos hy
  refine ⟨fun i => (hp _).le, fun i => ?_⟩
  change fill 1 y (e i) ≤ 1
  exact (single_le_sum (f := fill 1 y) (fun v _ => (hp v).le) (mem_univ _)).trans
    (sum_fill 1 y).le

def markedIntegral (n : ℕ) (k : Fin (j+1) → ℕ) (e : Fin r ↪ Fin (j+1))
    (f : (Fin r → ℝ) → ℝ) : ℝ :=
  ∫ y in openChart j 1, dir n k (fill 1 y) * f (mark e y)

theorem marked_integrable (n : ℕ) (k : Fin (j+1) → ℕ) (e : Fin r ↪ Fin (j+1))
    {f : (Fin r → ℝ) → ℝ} (hf : Continuous f) :
    IntegrableOn (fun y => dir n k (fill 1 y) * f (mark e y)) (openChart j 1) volume :=
  integrableOn_openChart (((continuous_dir n k).comp (continuous_fill 1)).mul
    (hf.comp (continuous_mark e))) 1

theorem markedIntegral_const (hk : ∀ i, 0 < k i) (hs : ∑ i, k i = n)
    (e : Fin r ↪ Fin (j+1)) (c : ℝ) :
    markedIntegral n k e (fun _ => c) = c := by
  rw [markedIntegral, integral_mul_const, integral_dir hk hs, one_mul]

theorem markedIntegral_add (n : ℕ) (k : Fin (j+1) → ℕ) (e : Fin r ↪ Fin (j+1))
    (f g : C(Fin r → ℝ, ℝ)) :
    markedIntegral n k e (f + g : C(Fin r → ℝ, ℝ)) = markedIntegral n k e f + markedIntegral n k e g := by
  simp only [markedIntegral, ContinuousMap.add_apply, mul_add]
  exact integral_add (marked_integrable n k e f.continuous) (marked_integrable n k e g.continuous)

/-- The coordinate functions generate a point-separating algebra. -/
def coord (i : Fin r) : C(Fin r → ℝ, ℝ) := ⟨fun x => x i, continuous_apply i⟩

theorem markedIntegral_mul_coord (hk : ∀ i, 0 < k i) (hs : ∑ i, k i = n)
    (e : Fin r ↪ Fin (j+1)) (f : C(Fin r → ℝ, ℝ)) (i : Fin r) :
    markedIntegral n k e (f * coord i : C(Fin r → ℝ, ℝ)) =
      ((k (e i) : ℝ) / n) * markedIntegral (n+1) (bump k (e i)) e f := by
  rw [markedIntegral, markedIntegral, ← integral_const_mul]
  refine setIntegral_congr_fun (openChart_measurable j 1) fun y _ => ?_
  change dir n k (fill 1 y) * (f (mark e y) * fill 1 y (e i)) = _
  rw [mul_comm (f (mark e y)), ← mul_assoc, dir_mul_coordinate hk hs, mul_assoc]

def polyMap (r : ℕ) : MvPolynomial (Fin r) ℝ →ₐ[ℝ] C(Fin r → ℝ, ℝ) :=
  MvPolynomial.aeval coord

theorem marked_poly (p : MvPolynomial (Fin r) ℝ)
    (e : Fin r ↪ Fin (j+1)) (a : Fin r ↪ Fin (d+1))
    (hk : ∀ i, 0 < k i) (hl : ∀ i, 0 < l i)
    (hkn : ∑ i, k i = n) (hln : ∑ i, l i = n)
    (he : ∀ i, k (e i) = l (a i)) :
    markedIntegral n k e (polyMap r p) = markedIntegral n l a (polyMap r p) := by
  induction p using MvPolynomial.induction_on generalizing n k l with
  | C c =>
    rw [polyMap, MvPolynomial.aeval_C]
    exact
      (markedIntegral_const hk hkn e c).trans (markedIntegral_const hl hln a c).symm
  | add p q hp hq =>
    rw [map_add, markedIntegral_add, markedIntegral_add,
      hp hk hl hkn hln he, hq hk hl hkn hln he]
  | mul_X p i hp =>
    have hx : polyMap r (MvPolynomial.X i) = coord i := MvPolynomial.aeval_X _ _
    rw [map_mul, hx, markedIntegral_mul_coord hk hkn, markedIntegral_mul_coord hl hln, he i]
    have he' : ∀ u, bump k (e i) (e u) = bump l (a i) (a u) := by
      intro u
      simp [bump, he, e.injective.eq_iff, a.injective.eq_iff]
    rw [hp (bump_pos hk _) (bump_pos hl _) (sum_bump hkn _) (sum_bump hln _) he']

theorem polyMap_separates (r : ℕ) : (polyMap r).range.SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  have h : coord i ∈ (polyMap r).range :=
    ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ _⟩
  exact ⟨_, ⟨coord i, h, rfl⟩, hi⟩

theorem dir_nonneg {y : Fin j → ℝ} (hy : y ∈ openChart j 1) (n : ℕ)
    (k : Fin (j+1) → ℕ) : 0 ≤ dir n k (fill 1 y) := by
  have h : 0 ≤ ∏ i, (fill 1 y i) ^ (k i - 1) :=
    prod_nonneg fun i _ => pow_nonneg (fill_pos hy i).le _
  unfold dir
  exact mul_nonneg (by positivity) h

theorem marked_close (hk : ∀ i, 0 < k i) (hs : ∑ i, k i = n)
    (e : Fin r ↪ Fin (j+1)) (f g : C(Fin r → ℝ, ℝ)) {ε : ℝ}
    (h : ∀ x ∈ Set.Icc (0 : Fin r → ℝ) (fun _ => 1), ‖f x - g x‖ < ε) :
    |markedIntegral n k e f - markedIntegral n k e g| ≤ ε := by
  have hf := marked_integrable n k e f.continuous
  have hg := marked_integrable n k e g.continuous
  rw [markedIntegral, markedIntegral, ← integral_sub hf hg, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ y in openChart j 1, dir n k (fill 1 y) * ε := by
      refine setIntegral_mono_on (Integrable.norm (Integrable.sub hf hg))
        (Integrable.mul_const (integrableOn_dir n k 1) ε) (openChart_measurable j 1)
        fun y hy => ?_
      have hp := dir_nonneg hy n k
      rw [← mul_sub, norm_mul, Real.norm_eq_abs (dir _ _ _), abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (h _ (mark_cube e hy)).le hp
    _ = ε := markedIntegral_const hk hs e ε

theorem marked_continuous (e : Fin r ↪ Fin (j+1)) (a : Fin r ↪ Fin (d+1))
    (hk : ∀ i, 0 < k i) (hl : ∀ i, 0 < l i)
    (hkn : ∑ i, k i = n) (hln : ∑ i, l i = n)
    (he : ∀ i, k (e i) = l (a i)) (f : C(Fin r → ℝ, ℝ)) :
    markedIntegral n k e f = markedIntegral n l a f := by
  by_contra hne
  let D := |markedIntegral n k e f - markedIntegral n l a f|
  have hd : 0 < D := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      (polyMap_separates r) f (K := Set.Icc 0 (fun _ => 1)) isCompact_Icc
      (ε := D/3) (by linarith)
  have h₁ := marked_close hk hkn e (polyMap r p) f hp
  have h₂ := marked_close hl hln a (polyMap r p) f hp
  rw [marked_poly p e a hk hl hkn hln he] at h₁
  rw [abs_sub_comm] at h₁
  have h₃ : D ≤ D/3 + D/3 := (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  linarith

/-- Push the actual chart measure onto the requested ordered coordinates. -/
def markedMeasure (n : ℕ) (k : Fin (j+1) → ℕ) (e : Fin r ↪ Fin (j+1)) :
    Measure (Fin r → ℝ) :=
  ((volume.restrict (openChart j 1)).withDensity
    (fun y => ENNReal.ofReal (dir n k (fill 1 y)))).map (mark e)

instance markedMeasure_finite (n : ℕ) (k : Fin (j+1) → ℕ) (e : Fin r ↪ Fin (j+1)) :
    IsFiniteMeasure (markedMeasure n k e) := by
  haveI := isFiniteMeasure_withDensity_ofReal (integrableOn_dir n k 1).2
  exact Measure.isFiniteMeasure_map _ _

theorem integral_markedMeasure (n : ℕ) (k : Fin (j+1) → ℕ) (e : Fin r ↪ Fin (j+1))
    {f : (Fin r → ℝ) → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂markedMeasure n k e = markedIntegral n k e f := by
  have hm : Measurable (fun y : Fin j → ℝ => ENNReal.ofReal (dir n k (fill 1 y))) :=
    ((continuous_dir n k).comp (continuous_fill 1)).measurable.ennreal_ofReal
  rw [markedMeasure, integral_map_of_stronglyMeasurable
    (continuous_mark e).measurable hf.stronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), markedIntegral]
  refine setIntegral_congr_fun (openChart_measurable _ _) fun y hy => ?_
  rw [ENNReal.toReal_ofReal (dir_nonneg hy _ _), smul_eq_mul]

theorem markedMeasure_eq (e : Fin r ↪ Fin (j+1)) (a : Fin r ↪ Fin (d+1))
    (hk : ∀ i, 0 < k i) (hl : ∀ i, 0 < l i)
    (hkn : ∑ i, k i = n) (hln : ∑ i, l i = n)
    (he : ∀ i, k (e i) = l (a i)) :
    markedMeasure n k e = markedMeasure n l a := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_markedMeasure _ _ _ f.continuous.measurable,
    integral_markedMeasure _ _ _ f.continuous.measurable]
  exact marked_continuous e a hk hl hkn hln he ⟨f, f.continuous⟩

/-- Dirichlet aggregation for arbitrary ordered markings and measurable
tests. Positive parameters outside the marking enter only via their sum. -/
theorem dir_marked_law (e : Fin r ↪ Fin (j+1)) (a : Fin r ↪ Fin (d+1))
    (hk : ∀ i, 0 < k i) (hl : ∀ i, 0 < l i)
    (hkn : ∑ i, k i = n) (hln : ∑ i, l i = n)
    (he : ∀ i, k (e i) = l (a i))
    (f : (Fin r → ℝ) → ℝ) (hf : Measurable f) :
    (∫ y in openChart j 1, dir n k (fill 1 y) * f (fill 1 y ∘ e)) =
    (∫ y in openChart d 1, dir n l (fill 1 y) * f (fill 1 y ∘ a)) := by
  change markedIntegral n k e f = markedIntegral n l a f
  rw [← integral_markedMeasure _ _ _ hf, ← integral_markedMeasure _ _ _ hf,
    markedMeasure_eq e a hk hl hkn hln he]

/-! ## A dimension-independent tail estimate for a sum of coordinates -/

def massOn (s : Finset (Fin (j+1))) (y : Fin j → ℝ) : ℝ := ∑ i ∈ s, fill 1 y i

theorem continuous_massOn (s : Finset (Fin (j+1))) : Continuous (massOn s) :=
  continuous_finsetSum s fun i _ => (continuous_apply i).comp (continuous_fill 1)

theorem massOn_nonneg (s : Finset (Fin (j+1))) {y : Fin j → ℝ} (hy : y ∈ openChart j 1) :
    0 ≤ massOn s y := sum_nonneg fun i _ => (fill_pos hy i).le

def moment (n : ℕ) (k : Fin (j+1) → ℕ) (s : Finset (Fin (j+1))) (p : ℕ) : ℝ :=
  ∫ y in openChart j 1, dir n k (fill 1 y) * massOn s y ^ p

theorem moment_integrable (n : ℕ) (k : Fin (j+1) → ℕ) (s : Finset (Fin (j+1))) (p : ℕ) :
    IntegrableOn (fun y => dir n k (fill 1 y) * massOn s y ^ p) (openChart j 1) volume :=
  integrableOn_openChart (((continuous_dir n k).comp (continuous_fill 1)).mul
    ((continuous_massOn s).pow p)) 1

theorem moment_succ (hk : ∀ i, 0 < k i) (hs : ∑ i, k i = n)
    (s : Finset (Fin (j+1))) (p : ℕ) :
    moment n k s (p+1) =
      ∑ i ∈ s, ((k i : ℝ) / n) * moment (n+1) (bump k i) s p := by
  have he (y : Fin j → ℝ) : dir n k (fill 1 y) * massOn s y ^ (p+1) =
      ∑ i ∈ s, ((k i : ℝ) / n) * (dir (n+1) (bump k i) (fill 1 y) * massOn s y ^ p) := by
    rw [pow_succ', ← mul_assoc]
    conv_lhs => lhs; rhs; unfold massOn
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [dir_mul_coordinate hk hs, mul_assoc]
  unfold moment
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ =>
    Integrable.const_mul (moment_integrable (n+1) (bump k i) s p) ((k i : ℝ) / n))]
  simp only [integral_const_mul]

/-- A moment bound obtained by incrementing a marked parameter. -/
theorem moment_le (hk : ∀ i, 0 < k i) (hs : ∑ i, k i = n)
    (s : Finset (Fin (j+1))) (p : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hm : (∑ i ∈ s, (k i : ℝ)) + p ≤ (n : ℝ) * B) :
    moment n k s p ≤ B ^ p := by
  induction p generalizing n k with
  | zero => simp [moment, integral_dir hk hs]
  | succ p ih =>
    have hn : 0 < n := by
      rw [← hs]
      exact (hk 0).trans_le (single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ _))
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [moment_succ hk hs, pow_succ']
    calc
      _ ≤ ∑ i ∈ s, ((k i : ℝ) / n) * B ^ p := by
        refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine ih (bump_pos hk i) (sum_bump hs i) ?_
        have hsum : ∑ v ∈ s, (bump k i v : ℝ) = (∑ v ∈ s, (k v : ℝ)) + 1 := by
          simp [bump, Nat.cast_add, sum_add_distrib, hi]
        rw [hsum, Nat.cast_add, Nat.cast_one]
        rw [Nat.cast_succ] at hm
        linarith
      _ ≤ _ := by
        rw [← sum_mul, ← sum_div]
        refine mul_le_mul_of_nonneg_right ((div_le_iff₀ hn').mpr ?_) (pow_nonneg hB _)
        rw [Nat.cast_succ] at hm
        linarith [Nat.cast_nonneg (α := ℝ) p]

theorem low_measurable (s : Finset (Fin (j+1))) (β : ℝ) :
    MeasurableSet {y | massOn s y < β} :=
  measurableSet_lt (continuous_massOn s).measurable measurable_const

theorem low_indicator_integrable (n : ℕ) (k : Fin (j+1) → ℕ)
    (s : Finset (Fin (j+1))) (β : ℝ) :
    IntegrableOn (({y | massOn s y < β} : Set _).indicator (fun y => dir n k (fill 1 y)))
      (openChart j 1) volume := by
  exact Integrable.indicator (integrableOn_dir n k 1) (low_measurable s β)

/-- Exponential lower tail for any marked sum. The rate has no dimension
loss and the inequality is uniform in the positive composition of n. -/
theorem dir_lower_tail (hk : ∀ i, 0 < k i) (hs : ∑ i, k i = n)
    (s : Finset (Fin (j+1))) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ)
    (hsep : β + δ ≤ 1) (hn : 4 ≤ (n : ℝ) * δ)
    (hhigh : (n : ℝ) * (β + δ) ≤ ∑ i ∈ s, (k i : ℝ)) :
    (∫ y in openChart j 1, ({y : Fin j → ℝ | ∑ i ∈ s, fill 1 y i < β} : Set _).indicator
      (fun y => dir n k (fill 1 y)) y) ≤ Real.exp (-(δ^2/8) * n) := by
  let p := ⌊(n : ℝ) * δ / 2⌋₊
  have hp : (p : ℝ) ≤ (n : ℝ) * δ / 2 := Nat.floor_le (by linarith)
  have hp' : (n : ℝ) * δ / 4 ≤ p := by
    have h := Nat.lt_floor_add_one ((n : ℝ) * δ / 2)
    change _ < (p : ℝ) + 1 at h
    linarith
  have hb : 0 < 1 - β := by linarith
  let B := 1 - β - δ / 2
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hc : (∑ i ∈ sᶜ, (k i : ℝ)) + p ≤ (n : ℝ) * B := by
    have he : (∑ i ∈ s, (k i : ℝ)) + ∑ i ∈ sᶜ, (k i : ℝ) = (n : ℝ) := by
      rw [sum_add_sum_compl]
      exact_mod_cast hs
    dsimp [B]
    linarith
  let W := ({y | massOn s y < β} : Set _).indicator (fun y => dir n k (fill 1 y))
  have hmark : (∫ y in openChart j 1, W y) * (1-β)^p ≤ moment n k sᶜ p := by
    rw [← integral_mul_const]
    refine setIntegral_mono_on (Integrable.mul_const (low_indicator_integrable n k s β) _)
      (moment_integrable n k sᶜ p) (openChart_measurable _ _) fun y hy => ?_
    have hd := dir_nonneg hy n k
    unfold W
    by_cases hy' : massOn s y < β
    · rw [Set.indicator_of_mem (show y ∈ {y | massOn s y < β} from hy')]
      have he : massOn s y + massOn sᶜ y = 1 := by
        rw [massOn, massOn, sum_add_sum_compl, sum_fill]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le (by linarith) _) hd
    · rw [Set.indicator_of_notMem (show y ∉ {y | massOn s y < β} from hy'), zero_mul]
      exact mul_nonneg hd (pow_nonneg (massOn_nonneg _ hy) _)
  have hratio : B / (1-β) ≤ Real.exp (-(δ/2)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_le_iff₀ hb]
    dsimp [B]
    nlinarith
  change (∫ y in openChart j 1, W y) ≤ _
  calc
    _ ≤ B^p / (1-β)^p := (le_div_iff₀ (pow_pos hb _)).mpr
      (hmark.trans (moment_le hk hs sᶜ p hB hc))
    _ ≤ (Real.exp (-(δ/2))) ^ p := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (div_nonneg hB hb.le) hratio _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left hp' hδ.le]

end FixedLayers.Bernstein
