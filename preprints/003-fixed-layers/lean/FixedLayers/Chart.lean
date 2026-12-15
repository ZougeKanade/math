module

public import FixedLayers.Domains
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases

/-! # Integrability of all rows, including the point layer -/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter
open scoped ENNReal
namespace FixedLayers

def patchSet (j : ℕ) : Set (Vec j) := chart ⁻¹' simplex (j+1)
def patchVol (j : ℕ) : Measure (Vec j) := volume.restrict (patchSet j)

theorem chart_continuous (j : ℕ) : Continuous (@chart j) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [chart, Fin.cons_zero]
    exact continuous_const.sub (continuous_finsetSum _ fun k _ => continuous_apply k)
  · simp only [chart, Fin.cons_succ]
    exact continuous_apply k

theorem measurable_simplex (m : ℕ) : MeasurableSet (simplex m) := by
  have h : {x : Vec m | ∀ i, 0 < x i} = ⋂ i, {x : Vec m | 0 < x i} := by
    ext x
    simp
  change MeasurableSet ({x : Vec m | ∀ i, 0 < x i} ∩ {x | ∑ i, x i = 1})
  refine MeasurableSet.inter ?_ ?_
  · rw [h]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  · exact (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
      continuous_const).measurableSet

theorem measurable_patch (j : ℕ) : MeasurableSet (patchSet j) :=
  (measurable_simplex _).preimage (chart_continuous j).measurable

theorem patch_subset_cube (j : ℕ) : patchSet j ⊆ Set.Icc (fun _ => 0) (fun _ => 1) := by
  intro u hu
  change chart u ∈ simplex (j+1) at hu
  constructor
  · intro i
    simpa [chart] using (hu.1 i.succ).le
  · intro i
    have h := single_le_sum (f := chart u) (s := univ)
      (fun k _ => (hu.1 k).le) (mem_univ i.succ)
    rw [hu.2] at h
    simpa [chart] using h

theorem patch_finite (j : ℕ) : volume (patchSet j) < ∞ :=
  lt_of_le_of_lt (measure_mono (patch_subset_cube j)) isCompact_Icc.measure_lt_top

instance patchVol_finite (j : ℕ) : IsFiniteMeasure (patchVol j) :=
  ⟨by simpa [patchVol] using patch_finite j⟩

theorem ae_patch (j : ℕ) : ∀ᵐ u ∂patchVol j, chart u ∈ simplex (j+1) :=
  ae_restrict_mem (measurable_patch j)

theorem chart_zero : chart (fun _ : Fin 0 => (0 : ℝ)) = (fun _ => 1) := by
  funext i
  fin_cases i
  simp [chart]

theorem patchVol_zero : patchVol 0 = Measure.dirac (fun _ => 0) := by
  classical
  have h : (fun _ : Fin 0 => (0 : ℝ)) ∈ patchSet 0 := by
    change chart _ ∈ simplex 1
    rw [chart_zero]
    simp [simplex]
  unfold patchVol
  rw [Measure.volume_pi_eq_dirac (fun _ => 0)]
  rw [MeasureTheory.restrict_dirac, if_pos h]

theorem point_layer_integral (g : Vec 1 → ℝ) :
    (∫ u, g (chart u) * density (chart u) ∂patchVol 0) = g (fun _ => 1) := by
  rw [patchVol_zero, integral_dirac, chart_zero]
  simp [density]

theorem measurable_density (m : ℕ) : Measurable (@density m) := by
  exact measurable_const.div (measurable_const.mul
    (Finset.measurable_fun_prod _ fun i _ => measurable_pi_apply i))

theorem measurable_projects {r : ℕ} {f : Vec r → ℝ} (hf : Measurable f) (m : ℕ) :
    Measurable (fun x : Vec m => projects f x) := by
  apply Finset.measurable_fun_sum
  intro e _
  exact hf.comp (f := fun x : Vec m => x ∘ e)
    (Measurable.of_eval fun i => measurable_pi_apply (e i))

theorem projects_bound {r m : ℕ} {θ : ℝ} {f : Vec r → ℝ} (hf : TestAt θ f)
    (x : Vec m) : |projects f x| ≤ (Fintype.card (Fin r ↪ Fin m) : ℝ) := by
  unfold projects
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using (sum_le_sum (s := (univ : Finset (Fin r ↪ Fin m)))
    (f := fun e : Fin r ↪ Fin m => |f (x ∘ e)|) (g := fun _ => (1 : ℝ)) (fun e _ => hf.1 _))

/-- All pointwise constraints, separated from cancellation. -/
def Shape (K : ℕ) (η C : ℝ) (g : Factors) : Prop :=
  g 1 (fun _ => 1) = -1 ∧
  ∀ m, 1 ≤ m → m ≤ K → Measurable (g m) ∧
    ∀ x ∈ simplex m, (-1 ≤ g m x ∧ g m x ≤ C) ∧
      ((∃ i, x i < η) → g m x = 0) ∧
      (∀ σ : Equiv.Perm (Fin m), g m (x ∘ σ) = g m x)

theorem ContinuousData.shape {K η C θ g} (h : ContinuousData K η C θ g) :
    Shape K η C g := ⟨h.1, h.2.1⟩

theorem Shape.abs_le {K η C g} (h : Shape K η C g) {m : ℕ}
    (hm : 1 ≤ m) (hK : m ≤ K) {x : Vec m} (hx : x ∈ simplex m) :
    |g m x| ≤ 1 + |C| := by
  obtain ⟨hl, hu⟩ := ((h.2 m hm hK).2 x hx).1
  rw [_root_.abs_le]
  constructor <;> linarith [abs_nonneg C, le_abs_self C]

theorem Shape.density_bound {K η C g} (h : Shape K η C g) (hη : 0 < η)
    {m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K) {x : Vec m} (hx : x ∈ simplex m) :
    |g m x * density x| ≤ (1 + |C|) * (1 / ((m.factorial : ℝ) * η^m)) := by
  by_cases hz : ∃ i, x i < η
  · rw [((h.2 m hm hK).2 x hx).2.1 hz, zero_mul, abs_zero]
    positivity
  have hlo : η^m ≤ ∏ i, x i := by
    simpa using (prod_le_prod₀ (s := (univ : Finset (Fin m))) (f := fun _ => η)
      (g := x) (fun _ _ => hη.le) (fun i _ => le_of_not_gt (fun a => hz ⟨i,a⟩)))
  have hp : 0 < ∏ i, x i := (pow_pos hη m).trans_le hlo
  have hfac : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rw [abs_mul, density, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((m.factorial : ℝ) * ∏ i, x i))]
  exact mul_le_mul (h.abs_le hm hK hx)
    (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hlo hfac.le))
    (by positivity) (by positivity)

theorem Shape.row_integrable {K η C g} (h : Shape K η C g) (hη : 0 < η)
    {j : ℕ} (hj : j < K) {r : ℕ} {θ : ℝ} {f : Vec r → ℝ}
    (hf : Measurable f) (ht : TestAt θ f) :
    Integrable (fun u : Vec j => g (j+1) (chart u) * density (chart u) *
      projects f (chart u)) (patchVol j) := by
  have hm : 1 ≤ j+1 := Nat.succ_pos _
  have hc := (chart_continuous j).measurable
  apply Integrable.of_bound
    (((((h.2 _ hm hj).1.comp hc).mul ((measurable_density _).comp hc)).mul
      ((measurable_projects hf _).comp hc)).aestronglyMeasurable)
    ((1 + |C|) * (1 / (((j+1).factorial : ℝ) * η^(j+1))) *
      (Fintype.card (Fin r ↪ Fin (j+1)) : ℝ))
  filter_upwards [ae_patch j] with u hu
  simp only [Pi.mul_apply, Function.comp_apply, Real.norm_eq_abs]
  rw [abs_mul]
  exact mul_le_mul (h.density_bound hη hm hj hu) (projects_bound ht _) (abs_nonneg _)
    (by positivity)

end FixedLayers
