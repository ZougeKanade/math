module

public import FixedLayers.Bernstein
public import FixedLayers.Domains
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From bounded continuous-model densities to finite grid certificates

We integrate the multinomial probabilities against each signed density,
discarding counts below a common cutoff. The discarded contribution and
the probability of crossing the marking threshold are exponentially small.
Permutation averaging gives exact symmetry of the resulting atoms.
-/

@[expose] public section

open Finset MeasureTheory Filter
open scoped BigOperators Topology
noncomputable section

namespace FixedLayers.Sampling

variable {j m n K r : ℕ} {η h C α β a : ℝ} {x : Vec m} {k : Counts m}

/-- All count vectors, including those that lose a label. -/
def allCounts (m n : ℕ) : Finset (Counts m) := piAntidiag univ n

theorem mem_allCounts : k ∈ allCounts m n ↔ ∑ i, k i = n := by
  simp [allCounts, mem_piAntidiag]

theorem mem_gridPoints : k ∈ gridPoints m n ↔ (∑ i, k i = n) ∧ ∀ i, 0 < k i := by
  simp only [gridPoints, mem_filter, Fintype.mem_piFinset, mem_Icc]
  constructor
  · exact fun h => ⟨h.2, fun i => (h.1 i).1⟩
  · rintro ⟨hs, hk⟩
    refine ⟨fun i => ⟨hk i, ?_⟩, hs⟩
    rw [← hs]
    exact single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ i)

/-- The retained part of the full count space. -/
def kept (m n : ℕ) (h : ℝ) : Finset (Counts m) :=
  (allCounts m n).filter fun k => ∀ i, h ≤ point n k i

theorem kept_subset_grid (hh : 0 < h) : kept m n h ⊆ gridPoints m n := by
  intro k hk
  obtain ⟨hs, hp⟩ := mem_filter.mp hk
  refine mem_gridPoints.mpr ⟨mem_allCounts.mp hs, fun i => ?_⟩
  by_contra! he
  have := hp i
  simp [point, Nat.eq_zero_of_le_zero he] at this
  exact (not_le_of_gt hh) this

theorem chart_domain :
    chart ⁻¹' simplex (j+1) = Bernstein.openChart j 1 := by
  ext y
  change ((∀ i, 0 < Bernstein.fill 1 y i) ∧ ∑ i, Bernstein.fill 1 y i = 1) ↔ _
  constructor
  · intro hy
    refine ⟨fun i => ?_, ?_⟩
    · simpa [Bernstein.fill] using hy.1 i.succ
    · simpa [Bernstein.fill, sub_pos] using hy.1 0
  · exact fun hy => ⟨Bernstein.fill_pos hy, Bernstein.sum_fill 1 y⟩

theorem continuous_chart : Continuous (chart (j := j)) :=
  Bernstein.continuous_fill 1

theorem continuous_bern (k : Counts m) : Continuous (Bernstein.bern k) := by
  unfold Bernstein.bern
  fun_prop

/-- Expected test of a marked count tuple before truncating small counts. -/
def expected (n : ℕ) (e : Fin r ↪ Fin m) (f : Vec r → ℝ) (x : Vec m) : ℝ :=
  ∑ k ∈ allCounts m n, Bernstein.bern k x * f (point n k ∘ e)

theorem expected_le_one (hx : x ∈ simplex m) (e : Fin r ↪ Fin m)
    {f : Vec r → ℝ} (hf : TestAt β f) : |expected n e f x| ≤ 1 := by
  have hn (k : Counts m) := Bernstein.bern_nonneg (fun i => (hx.1 i).le) k
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ allCounts m n, Bernstein.bern k x := by
      refine sum_le_sum fun k _ => ?_
      rw [abs_mul, abs_of_nonneg (hn k)]
      exact mul_le_of_le_one_right (hn k) (hf.1 _)
    _ = 1 := by rw [allCounts, Bernstein.sum_bern, hx.2, one_pow]

theorem expected_marked (hx : x ∈ simplex m) (e : Fin r ↪ Fin m)
    (n : ℕ) (f : Vec r → ℝ) :
    expected n e f x = expected n (Fin.succEmb r) f (chart (x ∘ e)) := by
  exact Bernstein.marked_law e (Fin.succEmb r) n hx.2
    (Bernstein.sum_fill 1 (x ∘ e)) (fun i => by simp [Bernstein.fill, Fin.coe_succEmb])
    (fun u => f (point n u))

/-- A measurable test on marked parameters, capped outside the simplex
and zero on the forbidden side of the continuous threshold. -/
def lifted (n : ℕ) (α : ℝ) (f : Vec r → ℝ) (y : Vec r) : ℝ :=
  if (∑ i, y i) < α then
    max (-1) (min 1 (expected n (Fin.succEmb r) f (chart y)))
  else 0

theorem lifted_measurable (n : ℕ) (α : ℝ) (f : Vec r → ℝ) :
    Measurable (lifted n α f) := by
  have hm : MeasurableSet {y : Vec r | (∑ i, y i) < α} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hc : Continuous (expected n (Fin.succEmb r) f) := by
    unfold expected
    exact continuous_finsetSum _ fun k _ => (continuous_bern k).mul continuous_const
  exact Measurable.ite hm
    (continuous_const.max (continuous_const.min (hc.comp continuous_chart))).measurable
    measurable_const

theorem lifted_test (n : ℕ) (α : ℝ) (f : Vec r → ℝ) : TestAt α (lifted n α f) := by
  constructor
  · intro y
    unfold lifted
    split
    · exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    · simp
  · intro y hy
    simp [lifted, not_lt.mpr hy]

theorem marked_error (hn : 0 < n) (hx : x ∈ simplex m)
    (hβ : 0 ≤ β) (ha : 0 < a) (hgap : β + 2 * a ≤ α)
    (e : Fin r ↪ Fin m) {f : Vec r → ℝ} (hf : TestAt β f) :
    |expected n e f x - lifted n α f (x ∘ e)| ≤ Real.exp (-(a^2) * n) := by
  unfold lifted
  split
  · rw [← expected_marked hx e]
    obtain ⟨h₁, h₂⟩ := abs_le.mp (expected_le_one (n := n) hx e hf)
    rw [min_eq_right h₂, max_eq_right h₁, sub_self, abs_zero]
    exact (Real.exp_pos _).le
  next h =>
    rw [sub_zero]
    let b := (allCounts m n).filter fun k => (∑ i, point n k (e i)) < β
    have hb : ∀ k ∈ b, ∑ i, k i = n :=
      fun k hk => mem_allCounts.mp (mem_filter.mp hk).1
    have hl : ∀ k ∈ b, ∑ i ∈ univ.map e, (k i : ℝ) ≤ (n : ℝ) * β := by
      intro k hk
      have h' := (mem_filter.mp hk).2.le
      simp only [point, ← sum_div] at h'
      rw [sum_map, mul_comm]
      exact (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mp h'
    have he : β + 2 * a ≤ ∑ i ∈ univ.map e, x i := by
      rw [sum_map]
      exact hgap.trans (le_of_not_gt h)
    have hex : expected n e f x = ∑ k ∈ b, Bernstein.bern k x * f (point n k ∘ e) := by
      symm
      refine sum_subset (filter_subset _ _) fun k hk hnot => ?_
      have hnot' : β ≤ ∑ i, point n k (e i) :=
        le_of_not_gt fun hlt => hnot (mem_filter.mpr ⟨hk, hlt⟩)
      rw [hf.2 (point n k ∘ e) hnot', mul_zero]
    rw [hex]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (Bernstein.bern_lower_tail (fun i => (hx.1 i).le) hx.2
      (univ.map e) hβ ha he hb hl)
    refine sum_le_sum fun k _ => ?_
    have hn' := Bernstein.bern_nonneg (fun i => (hx.1 i).le) k
    rw [abs_mul, abs_of_nonneg hn']
    exact mul_le_of_le_one_right hn' (hf.1 _)

theorem discarded_le (hn : 0 < n) (hx : x ∈ simplex m)
    (hs : ∀ i, η ≤ x i) (hh : 0 ≤ h) (ha : 0 < a) (hgap : h + 2 * a ≤ η) :
    ∑ k ∈ allCounts m n \ kept m n h, Bernstein.bern k x ≤
      (m : ℝ) * Real.exp (-(a^2) * n) := by
  let bad := allCounts m n \ kept m n h
  have h₀ (k : Counts m) := Bernstein.bern_nonneg (fun i => (hx.1 i).le) k
  have h₁ (i : Fin m) :
      (∑ k ∈ bad, if point n k i < h then Bernstein.bern k x else 0) ≤
        Real.exp (-(a^2) * n) := by
    rw [← sum_filter]
    refine Bernstein.bern_lower_tail (fun i => (hx.1 i).le) hx.2 {i} hh ha ?_ ?_ ?_
    · simpa using hgap.trans (hs i)
    · exact fun k hk => mem_allCounts.mp (mem_sdiff.mp (mem_filter.mp hk).1).1
    · intro k hk
      rw [sum_singleton, mul_comm]
      exact (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mp (mem_filter.mp hk).2.le
  calc
    _ ≤ ∑ k ∈ bad, ∑ i, if point n k i < h then Bernstein.bern k x else 0 := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨hall, hno⟩ := mem_sdiff.mp hk
      have : ¬∀ i, h ≤ point n k i := fun hgood => hno (mem_filter.mpr ⟨hall, hgood⟩)
      push Not at this
      obtain ⟨i, hi⟩ := this
      refine le_trans (le_of_eq (ite_eq_left hi : (if point n k i < h then
        Bernstein.bern k x else 0) = _).symm) ?_
      exact single_le_sum (f := fun j => if point n k j < h then Bernstein.bern k x else 0)
        (fun _ _ => by split <;> simp [h₀]) (mem_univ i)
    _ ≤ ∑ _i : Fin m, Real.exp (-(a^2) * n) := by
      rw [sum_comm]
      exact sum_le_sum fun i _ => h₁ i
    _ = _ := by simp

theorem kept_error (hn : 0 < n) (hx : x ∈ simplex m)
    (hs : ∀ i, η ≤ x i) (hh : 0 ≤ h) (ha : 0 < a) (hgap : h + 2 * a ≤ η)
    (hβ : 0 ≤ β) (hsep : β + 2 * a ≤ α)
    (e : Fin r ↪ Fin m) {f : Vec r → ℝ} (hf : TestAt β f) :
    |(∑ k ∈ kept m n h, Bernstein.bern k x * f (point n k ∘ e)) -
        lifted n α f (x ∘ e)| ≤
      ((m : ℝ) + 1) * Real.exp (-(a^2) * n) := by
  rw [add_mul, one_mul]
  refine (abs_sub_le _ (expected n e f x) _).trans
    (add_le_add ?_ (marked_error hn hx hβ ha hsep e hf))
  have hsub : kept m n h ⊆ allCounts m n := filter_subset _ _
  rw [abs_sub_comm, expected, ← sum_sdiff_eq_sub hsub]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (discarded_le hn hx hs hh ha hgap))
  refine sum_le_sum fun k _ => ?_
  have h₀ := Bernstein.bern_nonneg (fun i => (hx.1 i).le) k
  rw [abs_mul, abs_of_nonneg h₀]
  exact mul_le_of_le_one_right h₀ (hf.1 _)

def rowFactor (m r : ℕ) : ℝ :=
  (Fintype.card (Fin r ↪ Fin m) : ℝ) * ((m : ℝ) + 1)

theorem projected_error (hn : 0 < n) (hx : x ∈ simplex m)
    (hs : ∀ i, η ≤ x i) (hh : 0 ≤ h) (ha : 0 < a) (hgap : h + 2 * a ≤ η)
    (hβ : 0 ≤ β) (hsep : β + 2 * a ≤ α)
    {f : Vec r → ℝ} (hf : TestAt β f) :
    |(∑ k ∈ kept m n h, Bernstein.bern k x * projects f (point n k)) -
        projects (lifted n α f) x| ≤
      rowFactor m r * Real.exp (-(a^2) * n) := by
  simp only [projects, mul_sum]
  rw [sum_comm, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (sum_le_sum (fun e _ =>
    kept_error hn hx hs hh ha hgap hβ hsep e hf)) ?_
  simp [rowFactor, mul_assoc]

/-! ## Integrability and bounds of the sampled atoms -/

abbrev region (j : ℕ) : Set (Vec j) := chart ⁻¹' simplex (j+1)

theorem region_measurable (j : ℕ) : MeasurableSet (region j) := by
  rw [region, chart_domain]
  exact Bernstein.openChart_measurable _ _

theorem density_nonneg (hx : x ∈ simplex m) : 0 ≤ density x := by
  have hp : 0 < ∏ i, x i := prod_pos fun i _ => hx.1 i
  unfold density
  positivity

theorem gridMass_pos (hn : 0 < n) (hk : k ∈ gridPoints m n) : 0 < gridMass n k := by
  simpa [Bernstein.gridMass, gridMass] using
    Bernstein.gridMass_pos hn (mem_gridPoints.mp hk).2

def base (g : Factors) (y : Vec j) : ℝ :=
  g (j+1) (chart y) * density (chart y)

def kernel (k : Counts (j+1)) (y : Vec j) : ℝ :=
  Bernstein.bern k (chart y) * density (chart y)

theorem kernel_integrable (hn : 0 < n) {k : Counts (j+1)} (hk : k ∈ gridPoints (j+1) n) :
    IntegrableOn (kernel k) (region j) volume := by
  obtain ⟨hs, hp⟩ := mem_gridPoints.mp hk
  rw [region, chart_domain]
  unfold kernel
  simpa [density, chart, Bernstein.fill, Bernstein.density] using
    Bernstein.integrableOn_bern_density hn hp hs

theorem kernel_integral (hn : 0 < n) {k : Counts (j+1)} (hk : k ∈ gridPoints (j+1) n) :
    ∫ y in region j, kernel k y = gridMass n k := by
  obtain ⟨hs, hp⟩ := mem_gridPoints.mp hk
  rw [region, chart_domain]
  simpa [kernel, density, chart, gridMass,
    Bernstein.fill, Bernstein.density, Bernstein.gridMass] using
    Bernstein.integral_bern_density hn hp hs

theorem kernel_nonneg {y : Vec j} (hy : y ∈ region j) (k : Counts (j+1)) :
    0 ≤ kernel k y :=
  mul_nonneg (Bernstein.bern_nonneg (fun i => (hy.1 i).le) _) (density_nonneg hy)

variable {g : Factors}

theorem base_integrable (hη : 0 < η) (hC : 0 < C) (hg : ContinuousData K η C α g)
    (hj : j < K) : IntegrableOn (base g) (region j) volume := by
  obtain ⟨hmeas, hb⟩ := hg.2.1 (j+1) (by omega) (by omega)
  have hd : Measurable (density (m := j+1)) := by
    unfold density
    fun_prop
  have hm : Measurable (base g (j := j)) :=
    (hmeas.comp continuous_chart.measurable).mul (hd.comp continuous_chart.measurable)
  let L := (1 + C) * (1 / (((j+1).factorial : ℝ) * η ^ (j+1)))
  have hi : IntegrableOn (fun _ => L) (region j) volume := by
    rw [region, chart_domain]
    exact Bernstein.integrableOn_openChart continuous_const _
  refine Integrable.mono' hi hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (region_measurable j)] with y hy
  change ‖base g y‖ ≤ L
  rw [Real.norm_eq_abs, base, abs_mul, abs_of_nonneg (density_nonneg hy)]
  by_cases hs : ∃ i, chart y i < η
  · rw [(hb _ hy).2.1 hs, abs_zero, zero_mul]
    dsimp [L]
    positivity
  push Not at hs
  have hp : η ^ (j+1) ≤ ∏ i, chart y i := by
    simpa using prod_le_prod₀ (s := univ) (fun _ _ => hη.le) (fun i _ => hs i)
  have hv := (hb _ hy).1
  have hab : |g (j+1) (chart y)| ≤ 1 + C := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
  refine mul_le_mul hab ?_ (density_nonneg hy) (by linarith)
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))

theorem bern_integrable (hη : 0 < η) (hC : 0 < C) (hg : ContinuousData K η C α g)
    (hj : j < K) (k : Counts (j+1)) :
    IntegrableOn (fun y => base g y * Bernstein.bern k (chart y)) (region j) volume := by
  refine Integrable.mul_bdd (c := 1) (base_integrable hη hC hg hj)
    ((continuous_bern k).comp continuous_chart).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (region_measurable j)] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (Bernstein.bern_nonneg (fun i => (hy.1 i).le) k)]
  simpa using Bernstein.sum_bern_le (n := ∑ i, k i) (fun i => (hy.1 i).le) hy.2
    (s := {k}) (by simp)

/-- Signed masses on the retained grid, prior to averaging over permutations. -/
def raw (g : Factors) (n : ℕ) (h : ℝ) : GridWeights
  | 0, _ => 0
  | j+1, k =>
    if k ∈ kept (j+1) n h then
      ∫ y in region j, base g y * Bernstein.bern k (chart y)
    else 0

theorem raw_bounds (hn : 0 < n) (hη : 0 < η) (hC : 0 < C)
    (hg : ContinuousData K η C α g) (hj : j < K)
    {k : Counts (j+1)} (hk : k ∈ gridPoints (j+1) n) :
    -gridMass n k ≤ raw g n h (j+1) k ∧ raw g n h (j+1) k ≤ C * gridMass n k := by
  rw [raw]
  split
  · have hi := bern_integrable hη hC hg hj k
    have hk' := kernel_integrable hn hk
    have hb := (hg.2.1 (j+1) (by omega) (by omega)).2
    rw [← kernel_integral hn hk, ← integral_neg, ← integral_const_mul]
    constructor
    · refine setIntegral_mono_on hk'.neg hi (region_measurable j) fun y hy => ?_
      have hle := mul_le_mul_of_nonneg_right (hb _ hy).1.1 (kernel_nonneg hy k)
      simp only [kernel, base] at *
      linarith
    · refine setIntegral_mono_on hi (hk'.const_mul C) (region_measurable j) fun y hy => ?_
      have hle := mul_le_mul_of_nonneg_right (hb _ hy).1.2 (kernel_nonneg hy k)
      simp only [kernel, base] at *
      linarith
  · exact ⟨neg_nonpos.mpr (gridMass_pos hn hk).le, mul_nonneg hC.le (gridMass_pos hn hk).le⟩

theorem raw_single (hn : 0 < n) (hh : h ≤ 1) (hg : ContinuousData K η C α g) :
    raw g n h 1 (fun _ => n) = -1 := by
  let k : Counts 1 := fun _ => n
  have hk : k ∈ gridPoints 1 n := mem_gridPoints.mpr ⟨by simp [k], fun _ => hn⟩
  have hmem : k ∈ kept 1 n h := by
    refine mem_filter.mpr ⟨mem_allCounts.mpr (mem_gridPoints.mp hk).1, fun i => ?_⟩
    simpa [point, k, hn.ne'] using hh
  change raw g n h 1 k = _
  rw [raw, ite_eq_left hmem]
  have he : ∀ y : Vec 0, chart y = fun _ => (1 : ℝ) := by
    intro y
    funext i
    exact Fin.cases (by simp [chart]) (fun i : Fin 0 => Fin.elim0 i) i
  rw [setIntegral_congr_fun (region_measurable 0) (g := fun y => -(kernel k y)) (by
    intro y _
    simp [base, kernel, he y, hg.1, mul_comm]), integral_neg, kernel_integral hn hk]
  simp [gridMass, k, hn.ne']

/-! ## Comparison of the continuous and discrete rows -/

def testIntegrand (g : Factors) (f : Vec r → ℝ) (y : Vec j) : ℝ :=
  base g y * projects f (chart y)

def sampledIntegrand (g : Factors) (n : ℕ) (h : ℝ) (f : Vec r → ℝ) (y : Vec j) : ℝ :=
  ∑ k ∈ kept (j+1) n h, (base g y * Bernstein.bern k (chart y)) * projects f (point n k)

theorem test_integrable (hη : 0 < η) (hC : 0 < C) (hg : ContinuousData K η C α g)
    (hj : j < K) {f : Vec r → ℝ} (hm : Measurable f) (hf : TestAt α f) :
    IntegrableOn (testIntegrand g f) (region j) volume := by
  have he (e : Fin r ↪ Fin (j+1)) : Continuous (fun y : Vec j => chart y ∘ e) :=
    continuous_pi fun i => (continuous_apply (e i)).comp continuous_chart
  have hi (e : Fin r ↪ Fin (j+1)) :
      Integrable (fun y : Vec j => base g y * f (chart y ∘ e)) (volume.restrict (region j)) :=
    Integrable.mul_bdd (c := 1) (base_integrable hη hC hg hj)
      (hm.comp (he e).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hf.1 (chart y ∘ e))
  unfold testIntegrand
  simp only [projects, mul_sum, IntegrableOn]
  exact integrable_finsetSum univ fun e _ => hi e

private theorem sampled_term_integrable (hη : 0 < η) (hC : 0 < C)
    (hg : ContinuousData K η C α g) (hj : j < K) (n : ℕ) (f : Vec r → ℝ)
    (k : Counts (j+1)) :
    Integrable (fun y : Vec j => (base g y * Bernstein.bern k (chart y)) *
      projects f (point n k)) (volume.restrict (region j)) :=
  Integrable.mul_const (bern_integrable hη hC hg hj k) _

theorem sampled_integral (hη : 0 < η) (hC : 0 < C) (hg : ContinuousData K η C α g)
    (hj : j < K) (hh : 0 < h) (n : ℕ) (f : Vec r → ℝ) :
    ∑ k ∈ gridPoints (j+1) n, raw g n h (j+1) k * projects f (point n k) =
      ∫ y in region j, sampledIntegrand g n h f y := by
  rw [← sum_subset (f := fun k => raw g n h (j+1) k * projects f (point n k))
    (kept_subset_grid hh) (fun k _ hk => by simp [raw, hk])]
  unfold sampledIntegrand
  rw [integral_finsetSum _ (fun k _ => sampled_term_integrable hη hC hg hj n f k)]
  refine sum_congr rfl fun k hk => ?_
  rw [raw, ite_eq_left hk, integral_mul_const]

theorem integrated_error (hn : 0 < n) (hη : 0 < η) (hC : 0 < C)
    (hg : ContinuousData K η C α g) (hj : j < K)
    (hh : 0 < h) (ha : 0 < a) (hgap : h + 2 * a ≤ η)
    (hβ : 0 ≤ β) (hsep : β + 2 * a ≤ α)
    {f : Vec r → ℝ} (hf : TestAt β f) :
    |(∫ y in region j, sampledIntegrand g n h f y) -
      (∫ y in region j, testIntegrand g (lifted n α f) y)| ≤
    (∫ y in region j, |base g y|) * (rowFactor (j+1) r * Real.exp (-(a^2) * n)) := by
  have hi : IntegrableOn (sampledIntegrand g n h f) (region j) volume :=
    integrable_finsetSum _ fun k _ => sampled_term_integrable hη hC hg hj n f k
  have ht := test_integrable hη hC hg hj (lifted_measurable n α f) (lifted_test n α f)
  rw [← integral_sub hi ht, ← integral_mul_const, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine setIntegral_mono_on (Integrable.norm (Integrable.sub hi ht))
    (Integrable.mul_const (Integrable.abs (base_integrable hη hC hg hj)) _)
    (region_measurable j) fun y hy => ?_
  simp only [Real.norm_eq_abs, sampledIntegrand, testIntegrand, mul_assoc, ← mul_sum,
    ← mul_sub, abs_mul]
  by_cases hs : ∃ i, chart y i < η
  · have hz := ((hg.2.1 (j+1) (by omega) (by omega)).2 _ hy).2.1 hs
    simp [base, hz]
  push Not at hs
  exact mul_le_mul_of_nonneg_left (projected_error hn hy hs hh.le ha hgap hβ hsep hf)
    (abs_nonneg _)

def cost (K : ℕ) (g : Factors) (r : ℕ) : ℝ :=
  ∑ j ∈ range K, (∫ y in region j, |base g y|) * rowFactor (j+1) r

theorem raw_row (hn : 0 < n) (hη : 0 < η) (hC : 0 < C)
    (hg : ContinuousData K η C α g) (hr : r < K)
    (hh : 0 < h) (ha : 0 < a) (hgap : h + 2 * a ≤ η)
    (hβ : 0 ≤ β) (hsep : β + 2 * a ≤ α)
    {f : Vec r → ℝ} (hf : TestAt β f) :
    |gridRow K n (raw g n h) f| ≤ cost K g r * Real.exp (-(a^2) * n) := by
  have hc : ∑ j ∈ range K, (∫ y in region j, testIntegrand g (lifted n α f) y) = 0 :=
    hg.2.2 r hr _ (lifted_measurable n α f) (lifted_test n α f)
  rw [← sub_zero (gridRow _ _ _ _), ← hc, gridRow, ← sum_sub_distrib, cost, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [sampled_integral hη hC hg (mem_range.mp hj) hh, mul_assoc]
  exact integrated_error hn hη hC hg (mem_range.mp hj) hh ha hgap hβ hsep hf

/-! ## Exact symmetry by finite averaging -/

theorem perm_mem_grid (σ : Equiv.Perm (Fin m)) (hk : k ∈ gridPoints m n) :
    k ∘ σ ∈ gridPoints m n := by
  obtain ⟨hs, hp⟩ := mem_gridPoints.mp hk
  exact mem_gridPoints.mpr ⟨(Equiv.sum_comp σ k).trans hs, fun i => hp _⟩

theorem perm_mass (σ : Equiv.Perm (Fin m)) (n : ℕ) (k : Counts m) :
    gridMass n (k ∘ σ) = gridMass n k := by
  unfold gridMass
  simp only [Function.comp_apply, Equiv.prod_comp σ (fun i => (k i : ℝ))]

theorem perm_projects (σ : Equiv.Perm (Fin m)) (f : Vec r → ℝ) (x : Vec m) :
    projects f (x ∘ σ) = projects f x :=
  (Equiv.embeddingCongr (Equiv.refl (Fin r)) σ).sum_comp
    (fun e : Fin r ↪ Fin m => f (x ∘ e))

def symmWeights (z : GridWeights) : GridWeights :=
  fun m k => (∑ σ : Equiv.Perm (Fin m), z m (k ∘ σ)) / Fintype.card (Equiv.Perm (Fin m))

private theorem perm_card_pos (m : ℕ) :
    (0 : ℝ) < Fintype.card (Equiv.Perm (Fin m)) :=
  Nat.cast_pos.mpr Fintype.card_pos

theorem symmWeights_perm (z : GridWeights) (k : Counts m) (σ : Equiv.Perm (Fin m)) :
    symmWeights z m (k ∘ σ) = symmWeights z m k := by
  unfold symmWeights
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => z m (k ∘ τ))

theorem symmWeights_single (z : GridWeights) (n : ℕ) :
    symmWeights z 1 (fun _ => n) = z 1 (fun _ => n) := by

  simp [symmWeights, Function.comp_def]

theorem symmWeights_bounds {z : GridWeights} {k : Counts m} {L U : ℝ}
    (hz : ∀ σ : Equiv.Perm (Fin m), L ≤ z m (k ∘ σ) ∧ z m (k ∘ σ) ≤ U) :
    L ≤ symmWeights z m k ∧ symmWeights z m k ≤ U := by
  constructor
  · refine (le_div_iff₀ (perm_card_pos m)).mpr ?_
    simpa [mul_comm] using
      (sum_le_sum (s := univ) (fun σ _ => (hz σ).1))
  · refine (div_le_iff₀ (perm_card_pos m)).mpr ?_
    simpa [mul_comm] using
      (sum_le_sum (s := univ) (fun σ _ => (hz σ).2))

private theorem perm_row (σ : Equiv.Perm (Fin m)) (z : GridWeights)
    (f : Vec r → ℝ) (n : ℕ) :
    ∑ k ∈ gridPoints m n, z m (k ∘ σ) * projects f (point n k) =
      ∑ k ∈ gridPoints m n, z m k * projects f (point n k) := by
  refine sum_bij' (fun k _ => k ∘ σ) (fun k _ => k ∘ σ.symm)
    (fun _ hk => perm_mem_grid σ hk) (fun _ hk => perm_mem_grid σ.symm hk) ?_ ?_ ?_
  · intro k _
    funext i
    simp
  · intro k _
    funext i
    simp
  · intro k _
    change _ = z m (k ∘ σ) * projects f (point n k ∘ σ)
    rw [perm_projects]

theorem symmWeights_row (K n : ℕ) (z : GridWeights) (f : Vec r → ℝ) :
    gridRow K n (symmWeights z) f = gridRow K n z f := by
  refine sum_congr rfl fun j _ => ?_
  simp only [symmWeights, div_mul_eq_mul_div, sum_mul, ← sum_div]
  rw [sum_comm]
  simp_rw [perm_row]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ (perm_card_pos _).ne']

theorem symm_raw_data (hn : 0 < n) (hη : 0 < η) (hC : 0 < C)
    (hg : ContinuousData K η C α g) (hh : 0 < h) (hh1 : h ≤ 1)
    (ha : 0 < a) (hgap : h + 2 * a ≤ η) (hβ : 0 ≤ β) (hsep : β + 2 * a ≤ α)
    {B δ : ℝ} (hB : C ≤ B)
    (hδ : ∀ r < K, cost K g r * Real.exp (-(a^2) * n) ≤ δ) :
    GridData K n h B β δ (symmWeights (raw g n h)) := by
  refine ⟨(symmWeights_single _ _).trans (raw_single hn hh1 hg), ?_, ?_⟩
  · intro m hm hmK k hk
    cases m with
    | zero => omega
    | succ j =>
      refine ⟨symmWeights_bounds ?_, ?_, symmWeights_perm _ _⟩
      · intro σ
        have h' := raw_bounds (h := h) hn hη hC hg (show j < K by omega)
          (perm_mem_grid σ hk)
        rw [perm_mass] at h'
        exact ⟨h'.1, h'.2.trans (mul_le_mul_of_nonneg_right hB (gridMass_pos hn hk).le)⟩
      · rintro ⟨i, hi⟩
        have hz (σ : Equiv.Perm (Fin (j+1))) : raw g n h (j+1) (k ∘ σ) = 0 := by
          rw [raw, if_neg]
          intro hmem
          have ht := (mem_filter.mp hmem).2 (σ.symm i)
          exact hi.not_ge (by simpa [point] using ht)
        simp [symmWeights, hz]
  · intro r hr f hf
    rw [symmWeights_row]
    exact (raw_row hn hη hC hg hr hh ha hgap hβ hsep hf).trans (hδ r hr)

/-! ## Uniform estimates and quantifiers -/

theorem eventually_absorb (D : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, D * Real.exp (-(a^2) * n) ≤ Real.exp (-(a^2/2) * n) := by
  have ht : Tendsto (fun n : ℕ => Real.exp ((a^2/2) * n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  filter_upwards [ht.eventually (eventually_ge_atTop D)] with n hn
  refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

theorem eventually_inverse {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-c * n) ≤ 1 / (n : ℝ) := by
  have ht : Tendsto (fun n : ℕ => c * n * Real.exp (-(c * n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  filter_upwards [ht.eventually (gt_mem_nhds hc), eventually_gt_atTop (0 : ℕ)] with n hn hn'
  rw [le_div_iff₀ (by exact_mod_cast hn' : (0 : ℝ) < n), neg_mul]
  change c * (n : ℝ) * Real.exp (-(c * n)) < c at hn
  apply le_of_mul_le_mul_left _ hc
  linarith

end FixedLayers.Sampling

namespace FixedLayers

open Sampling

/-- For every strictly smaller threshold all sufficiently large grids have
certificates with exponentially small total variation, with one common bound
and one common cutoff. -/
theorem continuum_grid_exp {K : ℕ} {α β : ℝ}
    (hc : Continuum K α) (hβ : 0 < β) (hlt : β < α) :
    ∃ η C : ℚ, 0 < η ∧ 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∃ z : GridWeights, GridData K n η C β (Real.exp (-c * n)) z := by
  obtain ⟨_, η, C, hη, hC, g, hg⟩ := hc
  obtain ⟨h, hh, hu⟩ := exists_rat_btwn (lt_min hη zero_lt_one)
  obtain ⟨B, hB⟩ := exists_rat_gt C
  have hhη := (lt_min_iff.mp hu).1
  have hh1 := (lt_min_iff.mp hu).2
  let a := min ((η - h) / 2) ((α - β) / 2)
  have ha : 0 < a := lt_min (by linarith) (by linarith)
  have hgap : (h : ℝ) + 2 * a ≤ η := by
    have := min_le_left ((η - h) / 2) ((α - β) / 2)
    dsimp [a]
    linarith
  have hsep : β + 2 * a ≤ α := by
    have := min_le_right ((η - h) / 2) ((α - β) / 2)
    dsimp [a]
    linarith
  refine ⟨h, B, by exact_mod_cast hh, by exact_mod_cast hC.trans hB, a^2/2, by positivity, ?_⟩
  have hu' : ∀ᶠ n : ℕ in atTop, ∀ r ∈ range K,
      cost K g r * Real.exp (-(a^2) * n) ≤ Real.exp (-(a^2/2) * n) :=
    (eventually_all_finset _).mpr fun r _ => eventually_absorb _ ha
  filter_upwards [hu', eventually_gt_atTop (0 : ℕ)] with n hδ hn
  exact ⟨_, symm_raw_data hn hη hC hg hh hh1.le ha hgap hβ.le hsep hB.le
    (fun r hr => hδ r (mem_range.mpr hr))⟩

/-- The continuum-to-grid implication with the tolerance in the problem. -/
theorem continuum_grid {K : ℕ} {α β : ℝ}
    (hc : Continuum K α) (hβ : 0 < β) (hlt : β < α) :
    Grid K β := by
  obtain ⟨η, C, hη, hC, c, hc', h⟩ := continuum_grid_exp hc hβ hlt
  refine ⟨⟨hβ, hlt.trans hc.1.2⟩, η, C, hη, hC, Filter.Eventually.frequently ?_⟩
  filter_upwards [h, eventually_inverse hc', eventually_gt_atTop (0 : ℕ)] with n hz he hn
  obtain ⟨z, h₁, h₂, h₃⟩ := hz
  exact ⟨hn, z, h₁, h₂, fun r hr f hf => (h₃ r hr f hf).trans he⟩

end FixedLayers
