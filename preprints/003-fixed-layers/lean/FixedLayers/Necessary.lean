module

public import FixedLayers.Empirical
public import FixedLayers.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From arbitrary prime assignments to finite LPs

The reference estimates concern the unchanged product window only.
All signed moment information comes from the actual interval rows.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Topology Classical
namespace FixedLayers.Empirical
open Exclusion Sampling

variable {K j n : ℕ} {θ η Y α β C c b h δ : ℝ}
variable {E : ℝ → Finset ℕ} {w : ℝ → ℕ → ℕ → ℝ}

/-- Three independent facts about the unchanged source. The upper bound is
only required one fixed count vector at a time. -/
structure ProductWindow (K : ℕ) (η : ℝ) : Prop where
  total : ∃ M : ℝ, 0 < M ∧ ∀ᶠ Y : ℝ in atTop, (Real.log Y ^ 2 / Y^2) *
    ((sources Y).card : ℝ) * ((complements K Y η).card : ℝ) ≤ M
  one : ∀ (n : ℕ) (o : Exclusion.Ordering), Tendsto (fun Y : ℝ =>
    (Real.log Y ^ 2 / Y^2) * ((sources Y).card : ℝ) *
    (∑ m ∈ complements K Y η, symmetricTest o (fun _ : Fin 1 => n) m)) atTop (𝓝 (1/100))
  upper : ∀ j, 1 ≤ j → j ≤ K → ∀ n, ∀ k ∈ gridPoints j n, ∀ o : Exclusion.Ordering,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℝ in atTop, (Real.log Y ^ 2 / Y^2) *
      ((sources Y).card : ℝ) * (∑ m ∈ complements K Y η, symmetricTest o k m) ≤
      gridMass n k / 100 + ε

theorem pair_retained {N p : ℕ} (hp : p ∈ atTarget K Y η N) :
    retained K (N-p) (doubleWindow Y N) η := (mem_filter.mp hp).2.2

theorem positive_bound (o : Exclusion.Ordering) {k : Counts j} {S : Finset ℕ}
    (hY : 4 ≤ Y) (hs : ∀ m, inWindow Y m → 2 < (m : ℝ)^η) :
    0 ≤ referenceMass K Y η S (symmetricTest o k) ∧
      referenceMass K Y η S (symmetricTest o k) ≤
        ((sources Y).card : ℝ) * ∑ m ∈ complements K Y η, symmetricTest o k m := by
  have hp (N : ℕ) : 0 ≤ ∑ p ∈ atTarget K Y η N, symmetricTest o k (N-p) :=
    sum_nonneg fun _ h => (symmetricTest_unit o k (pair_retained h)).1
  rw [← full_reference hY hs]
  exact ⟨sum_nonneg (fun _ _ => hp _), sum_le_sum_of_subset_of_nonneg sdiff_subset
    (fun _ _ _ => hp _)⟩

theorem signed_local_bounds (o : Exclusion.Ordering) (k : Counts j) (_hC : 0 < C)
    {S : Finset ℕ} {v : ℕ → ℕ → ℝ}
    (hw : ∀ N ∈ targets Y \ S, Admissible K N C (v N)) :
    -referenceMass K Y η S (symmetricTest o k) ≤
      signedMass K Y η S v (symmetricTest o k) ∧
    signedMass K Y η S v (symmetricTest o k) ≤
      C * referenceMass K Y η S (symmetricTest o k) := by
  unfold referenceMass signedMass
  constructor
  · simp only [← sum_neg_distrib]
    refine sum_le_sum fun N hN => sum_le_sum fun p hp => ?_
    obtain ⟨hp',hpr,_⟩ := mem_filter.mp hp
    have hl := (hw N hN p (mem_range.mp hp') hpr).1
    simpa using mul_le_mul_of_nonneg_right (show -1 ≤ v N p - 1 by linarith)
      (symmetricTest_unit o k (pair_retained hp)).1
  · simp only [mul_sum]
    refine sum_le_sum fun N hN => sum_le_sum fun p hp => ?_
    obtain ⟨hp',hpr,_⟩ := mem_filter.mp hp
    have hu := (hw N hN p (mem_range.mp hp') hpr).2.1
    exact mul_le_mul_of_nonneg_right (by linarith) (symmetricTest_unit o k (pair_retained hp)).1

theorem first_limit (o : Exclusion.Ordering) (n : ℕ) (hη : 0 < η) (ref : ProductWindow K η)
    (hw : ∀ᶠ Y in atTop, FamilyAt K θ C c b Y (E Y) (w Y)) :
    Tendsto (fun Y => scale Y * signedMass K Y η (E Y) (w Y)
      (symmetricTest o (fun _ : Fin 1 => n))) atTop (𝓝 (-1)) := by
  let F (m : ℕ) : ℝ := if m.Prime then 1 else 0
  let k : Counts 1 := fun _ => n
  have hF : ∀ Y : ℝ, ∀ m, |F m| ≤ 1 := fun _ m => by dsimp [F]; split <;> norm_num
  have hl := tendsto_reference_loss (K := K) hη zero_le_one
    (hw.mono (fun _ h => h.1)) (fun _ => F) hF
  have ho : Tendsto (fun Y => (Real.log Y ^ 2 / Y^2) * ((sources Y).card : ℝ) *
      (∑ m ∈ complements K Y η, F m)) atTop (𝓝 (1/100)) := by
    apply (ref.one n o).congr'
    filter_upwards with Y
    congr 1
    exact sum_congr rfl fun m hm => symmetricTest_one o n (mem_filter.mp hm).2
  have ht := (hl.sub ho).const_mul (100 : ℝ)
  rw [show (100 : ℝ) * (0 - 1/100) = -1 by norm_num] at ht
  apply ht.congr'
  filter_upwards [hw] with Y hy
  have he : signedMass K Y η (E Y) (w Y) (symmetricTest o k) =
      -referenceMass K Y η (E Y) F := by
    rw [← signed_prime (w := w Y) (C := C)
      (fun N hN => (hy.2 N (mem_sdiff.mp hN).1 (mem_sdiff.mp hN).2).1)
      (F := F) (fun m hm => by simp [F,hm])]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ hp =>
      congrArg (fun t => _ * t) (symmetricTest_one o n (pair_retained hp))
  rw [show (fun _ : Fin 1 => n) = k from rfl, he]
  unfold scale
  ring

theorem raw_bounds_eventually (o : Exclusion.Ordering) (hn : 0 < n) (hη : 0 < η)
    (hC : 0 < C) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (ref : ProductWindow K η) (hw : ∀ᶠ Y in atTop, FamilyAt K θ C c b Y (E Y) (w Y))
    (hj : 1 ≤ j) (hjK : j ≤ K) {k : Counts j} (hk : k ∈ gridPoints j n) :
    ∀ᶠ Y in atTop, -(1+δ) * gridMass n k ≤ rawGrid o K n Y η h (E Y) (w Y) j k ∧
      rawGrid o K n Y η h (E Y) (w Y) j k ≤ (2*C) * gridMass n k := by
  have hp := Sampling.gridMass_pos hn hk
  filter_upwards [hw, eventually_ge_atTop (4 : ℝ), eventually_pair_size hη,
    ref.upper j hj hjK n k hk o (δ*gridMass n k/100) (by positivity)] with Y hy hY hs hu
  have hsc : 0 ≤ scale Y := by unfold scale; positivity
  have hm := (positive_bound (K := K) (S := E Y) (k := k) o hY hs).2
  have he : scale Y * referenceMass K Y η (E Y) (symmetricTest o k) ≤
      (1+δ) * gridMass n k := by
    have h₁ := mul_le_mul_of_nonneg_left hm hsc
    unfold scale at h₁ ⊢
    linarith
  unfold rawGrid
  split
  · obtain ⟨hl,hv⟩ := signed_local_bounds (η := η) o k hC (S := E Y) (v := w Y)
      (fun N hN => (hy.2 N (mem_sdiff.mp hN).1 (mem_sdiff.mp hN).2).1)
    have ht := mul_le_mul_of_nonneg_left he hC.le
    have hh := mul_le_mul_of_nonneg_right hδ' (mul_nonneg hC.le hp.le)
    constructor <;> linarith [mul_le_mul_of_nonneg_left hl hsc, mul_le_mul_of_nonneg_left hv hsc]
  · exact ⟨mul_nonpos_of_nonpos_of_nonneg (by linarith) hp.le, by positivity⟩

end FixedLayers.Empirical
namespace FixedLayers.Empirical
open Exclusion Sampling
variable {K n : ℕ} {θ η α β a C c b h δ : ℝ}
variable {E : ℝ → Finset ℕ} {w : ℝ → ℕ → ℕ → ℝ}

theorem symm_raw_zero (o : Exclusion.Ordering) {m : ℕ} (Y : ℝ) (k : Counts m)
    (hs : ∃ i, point n k i < h) :
    symmWeights (rawGrid o K n Y η h (E Y) (w Y)) m k = 0 := by
  obtain ⟨i, hi⟩ := hs
  have he (σ : Equiv.Perm (Fin m)) : k ∘ σ ∉ kept m n h := by
    intro hk
    have ht := (mem_filter.mp hk).2 (σ.symm i)
    exact hi.not_ge (by simpa [point] using ht)
  simp [symmWeights,rawGrid,he]

theorem almost_eventually (o : Exclusion.Ordering) (hη : 0 < η) (hC : 0 < C)
    (hh : 0 < h) (hh' : h ≤ 1) (ha : 0 < a) (hgap : h+2*a ≤ η)
    (hβ : 0 ≤ β) (hsep : β+2*a ≤ α)
    (ref : ProductWindow K η)
    (hw : ∀ᶠ Y in atTop, FamilyAt K θ C c b Y (E Y) (w Y))
    (hm : MomentLimits o K η α E w) :
    ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ z, AlmostGrid K n h (2*C) β δ z := by
  obtain ⟨M,_,hM⟩ := ref.total
  filter_upwards [eventually_rows o hη hC.le hh ha hgap hβ hsep hw hm hM,
    eventually_gt_atTop (0 : ℕ)] with n hr hn
  intro δ hd hd'
  have ht : ∀ᶠ Y in atTop, ∀ j ∈ Icc 1 K, ∀ k ∈ gridPoints j n,
      -(1+δ)*gridMass n k ≤ rawGrid o K n Y η h (E Y) (w Y) j k ∧
      rawGrid o K n Y η h (E Y) (w Y) j k ≤ (2*C)*gridMass n k := by
    apply (eventually_all_finset _).mpr
    intro j hj
    exact (eventually_all_finset _).mpr fun k hk => raw_bounds_eventually o hn hη hC hd hd'
      ref hw (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hk
  have hl := ((first_limit o n hη ref hw).add_const 1).abs
  rw [neg_add_cancel, abs_zero] at hl
  obtain ⟨Y,hy,hy',hy''⟩ := (hr.and (ht.and (hl.eventually_le_const hd))).exists
  refine ⟨symmWeights (rawGrid o K n Y η h (E Y) (w Y)), ?_, ?_, ?_⟩
  · have hk : (fun _ : Fin 1 => n) ∈ kept 1 n h := by
      refine mem_filter.mpr ⟨mem_allCounts.mpr (by simp), fun i => ?_⟩
      simpa [point, hn.ne'] using hh'
    rw [symmWeights_single, rawGrid, ite_eq_left hk]
    exact hy''
  · intro m hm₁ hmK k hk
    refine ⟨symmWeights_bounds (fun σ => ?_), symm_raw_zero o Y k, symmWeights_perm _ _⟩
    rw [← perm_mass σ n k]
    exact hy' m (mem_Icc.mpr ⟨hm₁,hmK⟩) _ (perm_mem_grid σ hk)
  · intro r hr f hf
    rw [symmWeights_row]
    exact hy r hr f hf

/-- Necessity, with the unchanged-source estimates displayed as a separate input. -/
theorem arithmetic_to_grid_of_window (hK : 1 ≤ K)
    (reference : ∀ η : ℝ, 0 < η → η ≤ 1 → ProductWindow K η)
    (ht : Arithmetic K θ) (hb : 0 < β) (hlt : β < θ) : Grid K β := by
  let α := (β+θ)/2
  have hα : β < α := by unfold α; linarith
  have hθ : α < θ := by unfold α; linarith
  let η := (θ-α)/(K+1)
  have hη : 0 < η := div_pos (sub_pos.mpr hθ) (by positivity)
  have he : (K+1 : ℝ)*η = θ-α := mul_div_cancel₀ _ (by positivity)
  have hk : 0 ≤ (K : ℝ)*η := mul_nonneg (by positivity) hη.le
  have he' : η ≤ 1 := by linarith [ht.1.2]
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hη
  let a := min ((η-q)/2) ((α-β)/2)
  have ha : 0 < a := lt_min (by linarith) (by linarith)
  obtain ⟨C,c,b,hC,_,_,E,w,hw,hm⟩ :=
    moment_limits ht hη (show α+K*η ≤ θ by linarith) defaultOrdering
  have heq := almost_eventually defaultOrdering hη hC hq (hq'.le.trans he') ha
    (by linarith [show a ≤ (η-q)/2 from min_le_left _ _]) hb.le
    (by linarith [show a ≤ (α-β)/2 from min_le_right _ _])
    (reference η hη he') hw hm
  obtain ⟨R,hR⟩ := exists_rat_gt (2*C)
  have hr : 0 < (R : ℝ) := lt_trans (by linarith) hR
  refine ⟨⟨hb, hlt.trans ht.1.2⟩, q, R, by exact_mod_cast hq, by exact_mod_cast hr,
    Filter.Eventually.frequently ?_⟩
  filter_upwards [heq, eventually_gt_atTop (0 : ℕ)] with n hn hp
  let δ := 1/(4*(n : ℝ))
  have hp' : 1 ≤ (n : ℝ) := by exact_mod_cast hp
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨z,hz⟩ := hn δ hd (by unfold δ; rw [div_le_iff₀ (by positivity)]; linarith)
  have hs : 2*δ ≤ 1/(2*(n : ℝ)) := by
    unfold δ
    apply le_of_eq
    field_simp
    ring
  obtain ⟨h₁,h₂,h₃⟩ := repair_grid hK hp (hq'.le.trans he') (by positivity) hd.le hs hz
  refine ⟨hp, repair δ z, h₁, ?_, h₃⟩
  intro m hm hK k hk
  obtain ⟨⟨hl,hu⟩,hh⟩ := h₂ m hm hK k hk
  exact ⟨⟨hl, hu.trans (mul_le_mul_of_nonneg_right hR.le (mass_nonneg n k))⟩,hh⟩

end FixedLayers.Empirical
