module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! Finite ball packing with arbitrary radii and labelled centres.
Compare Mathlib's Besicovitch.card_le_of_separated for the ratio 2.
We work directly in the span, including the case of dimension zero. -/

public section
namespace P312
open MeasureTheory Metric Module

theorem label_packing {α V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (S : Finset α) (w : α → V) {H s : ℝ}
    (hH : 0 ≤ H) (hs : 0 < s) (hw : ∀ a ∈ S, ‖w a‖ ≤ H)
    (hp : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → s ≤ ‖w a - w b‖) :
    (S.card : ℝ) ≤ (1 + 2 * H / s)^finrank ℝ V := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let μ : Measure V := Measure.addHaar
  let r := s / 2
  have hr : 0 < r := half_pos hs
  have big : 0 < r + H := by linarith
  let B := fun i => ball (w i) r
  have dis : Set.PairwiseDisjoint (S : Set α) B := by
    intro a ha b hb hab
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    exact le_trans (by unfold r; linarith : r + r ≤ s) (hp a ha b hb hab)
  have sub : (⋃ i ∈ S, B i) ⊆ ball (0 : V) (r + H) := by
    refine Set.iUnion₂_subset fun i hi => ball_subset_ball' ?_
    simpa using add_le_add le_rfl (hw i hi) (a := r)
  have vol (y : V) (t : ℝ) (ht : 0 < t) :
      μ.real (ball y t) = t ^ finrank ℝ V * μ.real (ball 0 1) := by
    rw [measureReal_def,μ.addHaar_ball_of_pos y ht,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ht.le _)]
    rfl
  have vpos : 0 < μ.real (ball (0:V) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_lt_top.ne
  have h := measureReal_mono (μ := μ) sub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset dis (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne),vol _ _ big] at h
  simp only [B,vol _ _ hr,Finset.sum_const,nsmul_eq_mul,← mul_assoc] at h
  have t := le_of_mul_le_mul_right h vpos
  rw [show 1 + 2 * H / s = (r + H) / r by unfold r; field_simp, div_pow]
  exact (le_div_iff₀ (pow_pos hr _)).mpr t

theorem sampled_packing {α : Type} {k d : ℕ} (S : Finset α) (v : α → Fin k → ℝ)
    {H s : ℝ} (hH : 0 ≤ H) (hs : 0 < s) (hv : ∀ a ∈ S, ∀ j, |v a j| ≤ H)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ j, s < |v a j - v b j|)
    (hd : Module.finrank ℝ (Submodule.span ℝ (v '' (S : Set α))) ≤ d) :
    (S.card : ℝ) ≤ (1 + 2 * H / s)^d := by
  classical
  let V := Submodule.span ℝ (v '' (S : Set α))
  have mem (a) (ha : a ∈ S) : v a ∈ V := Submodule.subset_span ⟨a,ha,rfl⟩
  let w : α → V := fun a => if ha : a ∈ S then ⟨v a,mem a ha⟩ else 0
  have coe (a) (ha : a ∈ S) : (w a : Fin k → ℝ) = v a := by simp [w,ha]
  have base : 1 ≤ 1 + 2 * H / s := le_add_of_nonneg_right (by positivity)
  refine (label_packing S w hH hs ?_ ?_).trans (pow_le_pow_right₀ base hd)
  · intro a ha
    change ‖(w a : Fin k → ℝ)‖ ≤ H
    rw [coe a ha,pi_norm_le_iff_of_nonneg hH]
    simpa [Real.norm_eq_abs] using hv a ha
  · intro a ha b hb hab
    obtain ⟨j,hj⟩ := hsep a ha b hb hab
    change s ≤ ‖(w a : Fin k → ℝ) - (w b : Fin k → ℝ)‖
    rw [coe a ha,coe b hb]
    exact hj.le.trans (norm_le_pi_norm (v a - v b) j)

end P312
