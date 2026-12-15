module

public import FixedLayers.Calibration
public import FixedLayers.TransferChange

/-! # Calibrating an unchanged positive test against the prime layer -/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical
namespace FixedLayers.Calibration
open Reconstruction Sampling Exclusion

variable {K j n : ℕ} {η b : ℝ} {k : Counts (j+1)}

/-- Only the prime and the probed layer are changed. -/
def probe (k : Counts (j+1)) (b : ℝ) : Factors := fun m x =>
  if m = 1 then -1 else if m = j+1 then
    (keep m b).indicator (fun x => (projects (Bernstein.bern k) x /
      ((j+1).factorial : ℝ)) / trimmedMass k b) x else 0

theorem probe_at (hj : 0 < j) (x : Vec (j+1)) :
    probe k b (j+1) x = (keep _ b).indicator (fun y => massMean k y / trimmedMass k b) x := by
  simp [probe, hj.ne', massMean]

theorem probe_shape (hj : 0 < j) (hb : b ≤ 1) (ht : 0 < trimmedMass k b) :
    Shape K b (1/trimmedMass k b) (probe k b) := by
  have hp := one_div_pos.mpr ht
  refine ⟨by simp [probe],?_⟩
  intro m hm hmK
  by_cases he : m = 1
  · subst m
    refine ⟨measurable_const,?_⟩
    intro x hx
    have hx' (i : Fin 1) : x i = 1 := by
      rw [Subsingleton.elim i (0 : Fin 1)]
      simpa using hx.2
    have hpos : 0 < (trimmedMass k b)⁻¹ := by simpa [one_div] using hp
    refine ⟨by simp [probe]; linarith,?_,fun _ => by simp [probe]⟩
    rintro ⟨i,hi⟩
    exact False.elim (hi.not_ge (by rw [hx']; exact hb))
  by_cases hl : m = j+1
  · subst m
    have heq : probe k b (j+1) = (keep _ b).indicator
        (fun y => massMean k y / trimmedMass k b) := funext (probe_at hj)
    rw [heq]
    refine ⟨((massMean_meas k).div_const _).indicator (keep_meas _ _),?_⟩
    intro x hx
    refine ⟨?_,?_,?_⟩
    · by_cases hx' : x ∈ keep _ b
      · rw [Set.indicator_of_mem hx']
        obtain ⟨hl,hu⟩ := massMean_unit k hx
        exact ⟨(by linarith : (-1:ℝ) ≤ 0).trans (div_nonneg hl ht.le),
          div_le_div_of_nonneg_right hu ht.le⟩
      · rw [Set.indicator_of_notMem hx']
        exact ⟨by norm_num,hp.le⟩
    · rintro ⟨i,hi⟩
      exact Set.indicator_of_notMem (fun h : x ∈ keep _ b => hi.not_ge (h i)) _
    · intro σ
      have h : x ∘ σ ∈ keep _ b ↔ x ∈ keep _ b :=
        ⟨fun h i => by simpa using h (σ.symm i),fun h i => h (σ i)⟩
      simp only [Set.indicator,h,massMean_perm]
  · have h : probe k b m = fun _ => 0 := funext fun _ => by simp [probe,he,hl]
    rw [h]
    exact ⟨measurable_const,fun _ _ => ⟨⟨by norm_num,hp.le⟩,fun _ => rfl,fun _ => rfl⟩⟩

theorem probe_balanced (hj : 0 < j) (hjK : j < K) (ht : 0 < trimmedMass k b) :
    (∑ l ∈ range K, ∫ u, probe k b _ (chart u) * density (chart u) ∂patchVol l) = 0 := by
  rw [← add_sum_erase _ _ (mem_range.mpr (by omega : 0 < K)),
    sum_eq_single_of_mem j (mem_erase.mpr ⟨hj.ne',mem_range.mpr hjK⟩)]
  · rw [point_layer_integral]
    have he : (∫ u, probe k b _ (chart u) * density (chart u) ∂patchVol j) =
        trimmedMass k b / trimmedMass k b := by
      rw [trimmedMass,← integral_div]
      apply integral_congr_ae
      refine Eventually.of_forall fun u => ?_
      simp only [probe_at hj]
      by_cases h : chart u ∈ keep _ b
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_preimage.mpr h)]
        exact div_mul_eq_mul_div _ _ _
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem
          (show u ∉ chart ⁻¹' keep _ b from h), zero_mul, zero_div]
    rw [he,div_self ht.ne']
    simp [probe]
  · intro l hl hlj
    have h₀ := (mem_erase.mp hl).1
    simp [probe,show l+1 ≠ 1 by omega,show l+1 ≠ j+1 by omega,hlj,h₀]

theorem probe_analytic (hj : 0 < j) (hjK : j < K) (hk : k ∈ gridPoints _ n)
    (hn : 0 < n) (hb : 0 < b) (hb1 : b ≤ 1) (ht : 0 < trimmedMass k b) :
    AnalyticProfile K b (1/trimmedMass k b) (b/2) (fun _ => probe k b) := by
  have hf : Shape K b (1/trimmedMass k b) (probe k b) := probe_shape hj hb1 ht
  refine ⟨hb,by positivity,Eventually.of_forall fun _ => hf,?_,?_⟩
  · intro T _
    refine ⟨1,one_pos,?_⟩
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with Y hY
    intro r _ y hy hs
    rw [empty_criterion hb hf (probe_balanced hj hjK ht) y hy hs,abs_zero]
    exact div_nonneg zero_le_one (Real.rpow_nonneg (zero_le_one.trans hY) _)
  · let c := 2*n / trimmedMass k b
    have hc : 0 < c := by unfold c; positivity
    refine ⟨c,1,hc,one_pos,?_⟩
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with Y hY
    intro m _ _ x hx z hz hxb hzb
    rw [Real.rpow_one]
    have h : c ≤ c * Real.log Y := le_mul_of_one_le_right hc.le hY
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => abs_nonneg _))
    by_cases he : m = j+1
    · subst m
      rw [probe_at hj,probe_at hj,Set.indicator_of_mem (show x ∈ keep _ b from hxb),
        Set.indicator_of_mem (show z ∈ keep _ b from hzb),← sub_div,abs_div,abs_of_pos ht]
      exact (div_le_div_of_nonneg_right (mean_regular hk hx hz) ht.le).trans_eq
        (div_mul_eq_mul_div _ _ _).symm
    · have hu : probe k b m x = probe k b m z := by simp [probe,he]
      rw [hu,sub_self,abs_zero]
      exact mul_nonneg hc.le (sum_nonneg fun _ _ => abs_nonneg _)

end FixedLayers.Calibration
