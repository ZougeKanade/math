module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval discrepancy for complex amplitudes on one interval

The control g in this file is a monotone function with increments dominating
the oscillation of f. Only the interval where f can be nonzero is tested.
Both endpoint conventions and all jumps at the endpoints are allowed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace FixedLayers.Major

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {B E : ℝ} {I : Set ℝ}

/-- Uniform discrepancy on arbitrary bounded or unbounded intervals,
including singletons. -/
def Close (μ ν : Measure ℝ) (E : ℝ) : Prop :=
  ∀ s : Set ℝ, s.OrdConnected → |μ.real s - ν.real s| ≤ E

theorem bounded_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    [BorelSpace V] [SecondCountableTopology V] {f : X → V} (hf : Measurable f)
    (h : ∀ x, ‖f x‖ ≤ B) : Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable (Eventually.of_forall h)

theorem tail_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (f : ℝ → ℝ) (B : ℝ) :
    IntegrableOn (fun t => μ.real {x | t < f x}) (Ioc 0 B) := by
  have hm : Antitone (fun t => μ.real {x | t < f x}) := by
    intro a b hab
    exact measureReal_mono (fun _ hx => hab.trans_lt hx)
  exact (integrableOn_const (by simp : volume (Ioc (0 : ℝ) B) ≠ ∞)
    (C := μ.real univ)).mono' hm.measurable.aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
        exact measureReal_mono (subset_univ _))

theorem bounded_cake {f : ℝ → ℝ} (hf : Measurable f) (h : ∀ x, f x ∈ Icc 0 B) :
    (∫ x, f x ∂μ) = ∫ t in Ioc 0 B, μ.real {x | t < f x} := by
  have hi : Integrable f μ := bounded_integrable hf (B := B) (fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h x).1]
    exact (h x).2)
  rw [hi.integral_eq_integral_meas_lt (Eventually.of_forall fun x => (h x).1)]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  by_cases ht : 0 < t
  swap
  · simp [ht]
  by_cases hn : t ∈ Ioc (0 : ℝ) B
  · rw [indicator_of_mem (mem_Ioi.mpr ht),indicator_of_mem hn]
  rw [indicator_of_mem (mem_Ioi.mpr ht),indicator_of_notMem hn]
  have he : B < t := lt_of_not_ge (fun hle => hn ⟨ht,hle⟩)
  have hx : {x | t < f x} = ∅ := eq_empty_iff_forall_notMem.mpr
    (fun x hx => ((h x).2.trans_lt he).not_gt hx)
  simp [hx]

theorem monotone_error (hc : Close μ ν E) (hI : I.OrdConnected) {f : ℝ → ℝ}
    (hf : Measurable f) (hb : 0 ≤ B) (h : ∀ x ∈ I, f x ∈ Icc 0 B)
    (hmono : MonotoneOn f I) :
    |(∫ x, I.indicator f x ∂μ) - ∫ x, I.indicator f x ∂ν| ≤ E * B := by
  have hu : ∀ x, I.indicator f x ∈ Icc 0 B := by
    intro x
    by_cases hx : x ∈ I
    · simpa [hx] using h x hx
    · simp [hx,hb]
  have hm := hf.indicator hI.measurableSet
  rw [bounded_cake hm hu, bounded_cake hm hu,
    ← integral_sub (tail_integrable _ _ _) (tail_integrable _ _ _), ← Real.norm_eq_abs]
  have hh : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) B),
      ‖μ.real {x | t < I.indicator f x} - ν.real {x | t < I.indicator f x}‖ ≤ E := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    apply hc
    have he : {x | t < I.indicator f x} = {x | x ∈ I ∧ t < f x} := by
      ext x
      by_cases hx : x ∈ I <;> simp [hx,not_lt.mpr ht.1.le]
    rw [he]
    refine ⟨fun x hx y hy z hz => ?_⟩
    have hz' := hI.out hx.1 hy.1 hz
    exact ⟨hz', hx.2.trans_le (hmono hx.1 hz' hz.1)⟩
  simpa [Real.volume_real_Ioc_of_le hb] using norm_integral_le_of_norm_le_const hh

private theorem component_error (hc : Close μ ν E) (hI : I.OrdConnected) (hB : 0 ≤ B)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ x ∈ I, |f x| ≤ B) (hg' : ∀ x ∈ I, g x ∈ Icc 0 B)
    (hincr : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → |f y - f x| ≤ g y - g x) :
    |(∫ x, I.indicator f x ∂μ) - ∫ x, I.indicator f x ∂ν| ≤ 5*E*B := by
  let u := fun x => f x + g x + B
  let v := fun x => g x + B
  have hu : Measurable u := (hf.add hg).add measurable_const
  have hv : Measurable v := hg.add measurable_const
  have ub : ∀ x ∈ I, u x ∈ Icc 0 (3*B) := by
    intro x hx
    dsimp [u]
    constructor <;> linarith [(abs_le.mp (hf' x hx)).1,(abs_le.mp (hf' x hx)).2,
      (hg' x hx).1,(hg' x hx).2]
  have vb : ∀ x ∈ I, v x ∈ Icc 0 (2*B) := by
    intro x hx
    dsimp [v]
    constructor <;> linarith [(hg' x hx).1,(hg' x hx).2]
  have eu := monotone_error hc hI hu (by linarith : 0 ≤ 3*B) ub (by
    intro x hx y hy hxy
    unfold u
    linarith [(abs_le.mp (hincr x hx y hy hxy)).1])
  have ev := monotone_error hc hI hv (by linarith : 0 ≤ 2*B) vb (by
    intro x hx y hy hxy
    unfold v
    linarith [abs_nonneg (f y - f x),hincr x hx y hy hxy])
  have he : I.indicator f = I.indicator u - I.indicator v := by
    funext x
    by_cases hx : x ∈ I <;> simp [hx,u,v] <;> ring
  have hi (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      (∫ x, I.indicator f x ∂ρ) = (∫ x, I.indicator u x ∂ρ) - ∫ x, I.indicator v x ∂ρ := by
    rw [he]
    apply integral_sub
    · apply bounded_integrable (hu.indicator hI.measurableSet) (B := 3*B)
      intro x
      by_cases hx : x ∈ I
      · rw [indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg (ub x hx).1]
        exact (ub x hx).2
      · rw [indicator_of_notMem hx,norm_zero]
        linarith
    · apply bounded_integrable (hv.indicator hI.measurableSet) (B := 2*B)
      intro x
      by_cases hx : x ∈ I
      · rw [indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg (vb x hx).1]
        exact (vb x hx).2
      · rw [indicator_of_notMem hx,norm_zero]
        linarith
  rw [hi μ,hi ν]
  rcases abs_le.mp eu with ⟨u₁,u₂⟩
  rcases abs_le.mp ev with ⟨v₁,v₂⟩
  rw [abs_le]
  constructor <;> linarith

theorem controlled_error (hc : Close μ ν E) (hI : I.OrdConnected) (hB : 0 ≤ B)
    {f : ℝ → ℂ} {g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ x ∈ I, ‖f x‖ ≤ B) (hg' : ∀ x ∈ I, g x ∈ Icc 0 B)
    (hincr : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → ‖f y - f x‖ ≤ g y - g x) :
    ‖(∫ x, I.indicator f x ∂μ) - ∫ x, I.indicator f x ∂ν‖ ≤ 10*E*B := by
  have hi (ρ : Measure ℝ) [IsFiniteMeasure ρ] : Integrable (I.indicator f) ρ := by
    apply bounded_integrable (hf.indicator hI.measurableSet) (B := B)
    intro x
    by_cases hx : x ∈ I
    · rw [indicator_of_mem hx]
      exact hf' x hx
    · rwa [indicator_of_notMem hx,norm_zero]
  have er := component_error hc hI hB hf.re hg
    (fun x hx => (Complex.abs_re_le_norm _).trans (hf' x hx)) hg'
    (fun x hx y hy h => (Complex.abs_re_le_norm _).trans (hincr x hx y hy h))
  have ei := component_error hc hI hB hf.im hg
    (fun x hx => (Complex.abs_im_le_norm _).trans (hf' x hx)) hg'
    (fun x hx y hy h => (Complex.abs_im_le_norm _).trans (hincr x hx y hy h))
  have hr : (fun x => (I.indicator f x).re) = I.indicator (fun x => (f x).re) := by
    funext x
    by_cases hx : x ∈ I <;> simp [hx]
  have him : (fun x => (I.indicator f x).im) = I.indicator (fun x => (f x).im) := by
    funext x
    by_cases hx : x ∈ I <;> simp [hx]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  have r (ρ : Measure ℝ) [IsFiniteMeasure ρ] : (∫ x, I.indicator f x ∂ρ).re =
      ∫ x, I.indicator (fun y => (f y).re) x ∂ρ := by
    rw [← hr]
    exact (integral_re (hi ρ)).symm
  have m (ρ : Measure ℝ) [IsFiniteMeasure ρ] : (∫ x, I.indicator f x ∂ρ).im =
      ∫ x, I.indicator (fun y => (f y).im) x ∂ρ := by
    rw [← him]
    exact (integral_im (hi ρ)).symm
  rw [Complex.sub_re,Complex.sub_im,r μ,r ν,m μ,m ν]
  change |(∫ x, I.indicator (fun y => (f y).re) x ∂μ) - ∫ x, I.indicator (fun y => (f y).re) x ∂ν| ≤ _ at er
  change |(∫ x, I.indicator (fun y => (f y).im) x ∂μ) - ∫ x, I.indicator (fun y => (f y).im) x ∂ν| ≤ _ at ei
  linarith

private theorem lower_error (he : 0 ≤ E) (h : ∀ t : ℝ, |μ.real (Iic t) - ν.real (Iic t)| ≤ E)
    {s : Set ℝ} (hs : IsLowerSet s) : |μ.real s - ν.real s| ≤ E := by
  rcases s.eq_empty_or_nonempty with rfl|hne
  · simpa using he
  haveI : Nonempty s := hne.to_subtype
  haveI : s.OrdConnected := hs.ordConnected
  have hh (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      Tendsto (fun x : s => ρ.real (Iic (x : ℝ))) atTop (nhds (ρ.real s)) := by
    have hu : (⋃ x : s, Iic (x : ℝ)) = s := by
      ext t
      rw [mem_iUnion]
      exact ⟨fun ⟨x,hx⟩ => hs hx x.property,fun ht => ⟨⟨t,ht⟩,le_rfl⟩⟩
    have hm : Monotone (fun x : s => Iic (x : ℝ)) := fun _ _ h => Iic_subset_Iic.mpr h
    have ht := tendsto_measure_iUnion_atTop (μ := ρ) hm
    rw [hu] at ht
    exact (ENNReal.tendsto_toReal (measure_ne_top ρ s)).comp ht
  exact le_of_tendsto ((hh μ).sub (hh ν)).abs (Eventually.of_forall fun x => h x)

/-- Closed prefix control implies arbitrary interval control with factor two. -/
theorem close_of_prefix (he : 0 ≤ E)
    (h : ∀ t : ℝ, |μ.real (Iic t) - ν.real (Iic t)| ≤ E) : Close μ ν (2*E) := by
  intro s hs
  let u : Set ℝ := lowerClosure s
  let v : Set ℝ := u ∩ (upperClosure s : Set ℝ)ᶜ
  have hu : IsLowerSet u := (lowerClosure s).lower
  have hv : IsLowerSet v := hu.inter (upperClosure s).upper.compl
  have heq : s = u \ v := by
    rw [← hs.upperClosure_inter_lowerClosure]
    dsimp only [u,v]
    ext x
    simp only [Set.mem_inter_iff,Set.mem_sdiff,Set.mem_compl_iff]
    tauto
  rw [heq,measureReal_sdiff inter_subset_left hv.ordConnected.measurableSet,
    measureReal_sdiff inter_subset_left hv.ordConnected.measurableSet]
  rcases abs_le.mp (lower_error he h hu) with ⟨hu₁,hu₂⟩
  rcases abs_le.mp (lower_error he h hv) with ⟨hv₁,hv₂⟩
  rw [abs_le]
  constructor <;> linarith

end FixedLayers.Major
