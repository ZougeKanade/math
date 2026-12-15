module

public import KTwoEndpoint
public import FixedLayers.Necessity
public import FixedLayers.Compactness
public import FixedLayers.Empirical
public import FixedLayers.ExclusionBridge
public import FixedLayers.ExclusionTests

@[expose] public section
noncomputable section
open Finset MeasureTheory Set Filter
open scoped Topology
namespace FixedLayers

theorem volume_middle (β : ℝ) (_hβ0 : 0 < β) (_hβ : β < 1/2) :
    volume {u : Vec 1 | β ≤ u 0 ∧ u 0 ≤ 1 - β} = ENNReal.ofReal (1 - 2*β) := by
  let e : Vec 1 ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hpre : e ⁻¹' Set.Icc β (1 - β) = {u : Vec 1 | β ≤ u 0 ∧ u 0 ≤ 1 - β} := by
    ext u
    simp [e, MeasurableEquiv.funUnique]
  rw [← hpre, he.measure_preimage_equiv]
  rw [Real.volume_Icc]
  congr 1
  ring

theorem continuum_of_approx_data {K : ℕ} {η C θ : ℝ}
    (hη : 0 < η) (_hC : 0 < C)
    (h : ∀ δ : ℝ, 0 < δ → ∃ g, Approx K η C θ δ g) :
    ∃ g, ContinuousData K η C θ g := by
  obtain ⟨g, hg, hc⟩ := select_limits hη (fun n => h _ (halfPow_pos n))
  have a n := (hg n).1
  have b := shape_upperLimit a
  refine ⟨upperLimit g, b.1, b.2, ?_⟩
  intro r hr f hf htest
  have hlim := (row_limit hη a hc hf htest).abs
  have hle := le_of_tendsto_of_tendsto hlim halfPow_lim (Eventually.of_forall
    fun n => (hg n).2 r hr _ (clip_meas hf n) (clip_test htest n))
  exact abs_nonpos_iff.mp hle

theorem grid_data_continuum {K : ℕ} {η C θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η) (hC : 0 < C)
    (h : ∃ᶠ n : ℕ in atTop, 0 < n ∧ ∃ z, GridData K n η C θ (1 / (n : ℝ)) z) :
    ∃ b, 0 < b ∧ ∃ g, ContinuousData K b C θ g := by
  obtain ⟨b, hb, ha⟩ := grid_approx hθ hη hC h
  exact ⟨b, hb, continuum_of_approx_data hb hC ha⟩

namespace Empirical
open Exclusion

theorem arithmetic_visibleBern_data {K : ℕ} {θ : ℝ} (ha : Arithmetic K θ)
    {C c b : ℝ} (hC : 0 < C) (hc : 0 < c) (hb : 0 < b)
    {E : ℝ → Finset ℕ} {w : ℝ → ℕ → ℕ → ℝ}
    (hw : ∀ᶠ Y in atTop, FamilyAt K θ C c b Y (E Y) (w Y))
    {η β : ℝ} (hη : 0 < η) (hgap : β + K*η ≤ θ) :
    ∀ (order : Exclusion.Ordering) (r : ℕ) (k : Counts (r+1)),
      Tendsto (fun Y => (Real.log Y ^ 2 / Y^2) *
        signedMass K Y η (E Y) (w Y) (fun m =>
          projects (visibleBern β k) (orderedCoord m (order m)))) atTop (𝓝 0) := by
  intro order r k
  have h := (tendsto_signed_visibleMono hη ha.1.1.le hgap hC.le hc.le hw order
    (fun i => k i.succ) (k 0)).const_mul (Nat.multinomial univ k : ℝ)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun Y => ?_)
  dsimp only
  rw [signed_bern_eq]
  exact mul_left_comm _ _ _

theorem moment_limits_fixed {K : ℕ} {θ η α : ℝ}
    {C c b : ℝ} {E : ℝ → Finset ℕ} {w : ℝ → ℕ → ℕ → ℝ}
    (hC : 0 < C) (hc : 0 < c) (hb : 0 < b)
    (hw : ∀ᶠ Y in atTop, FamilyAt K θ C c b Y (E Y) (w Y))
    (hvis : ∀ (order : Exclusion.Ordering) (r : ℕ) (k : Counts (r+1)),
      Tendsto (fun Y => (Real.log Y ^ 2 / Y^2) *
        signedMass K Y η (E Y) (w Y) (fun m =>
          projects (visibleBern α k) (orderedCoord m (order m)))) atTop (𝓝 0))
    (o : Exclusion.Ordering) : MomentLimits o K η α E w := by
  intro r k
  simpa only [moment, scale, mul_assoc, mul_zero] using (hvis o r k).const_mul (100 : ℝ)

theorem arithmetic_grid_data_fixed {K : ℕ} {θ : ℝ} (hK : 1 ≤ K) (ha : Arithmetic K θ) :
    ∃ R : ℚ, 0 < R ∧ ∀ β : ℝ, 0 < β → β < θ →
      ∃ η : ℚ, 0 < η ∧
        ∃ᶠ n : ℕ in atTop, 0 < n ∧ ∃ z, GridData K n η R β (1 / (n : ℝ)) z := by
  have hKpos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one hK
  obtain ⟨C, c, b, hC, hc, hb, E, w, hw⟩ := arithmetic_family ha
  obtain ⟨R, hR⟩ := exists_rat_gt (2*C)
  have hRpos_real : 0 < (R : ℝ) := lt_trans (by positivity) hR
  have hRpos : 0 < R := by exact_mod_cast hRpos_real
  refine ⟨R, hRpos, ?_⟩
  intro β hbβ hlt
  let α := (β+θ)/2
  have hα : β < α := by unfold α; linarith
  have hθ : α < θ := by unfold α; linarith
  let η := (θ-α)/(K+1)
  have hη : 0 < η := div_pos (sub_pos.mpr hθ) (by positivity)
  have he : (K+1 : ℝ)*η = θ-α := mul_div_cancel₀ _ (by positivity)
  have hk : 0 ≤ (K : ℝ)*η := mul_nonneg (by positivity) hη.le
  have he' : η ≤ 1 := by linarith [ha.1.2]
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hη
  let a := min ((η-q)/2) ((α-β)/2)
  have ha_pos : 0 < a := lt_min (by linarith) (by linarith)
  have hgap : α + K*η ≤ θ := by nlinarith [he]
  have hvis := arithmetic_visibleBern_data ha hC hc hb hw hη hgap
  have hm : MomentLimits defaultOrdering K η α E w :=
    moment_limits_fixed hC hc hb hw hvis defaultOrdering
  have heq := almost_eventually defaultOrdering hη hC hq (hq'.le.trans he') ha_pos
    (by linarith [show a ≤ (η-q)/2 from min_le_left _ _]) hbβ.le
    (by linarith [show a ≤ (α-β)/2 from min_le_right _ _])
    (product_window hKpos η hη he') hw hm
  refine ⟨q, by exact_mod_cast hq, ?_⟩
  refine Filter.Eventually.frequently ?_
  filter_upwards [heq, eventually_gt_atTop (0 : ℕ)] with n hn hp
  let δ := 1/(4*(n : ℝ))
  have hp' : 1 ≤ (n : ℝ) := by exact_mod_cast hp
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨z, hz⟩ := hn δ hd (by unfold δ; rw [div_le_iff₀ (by positivity)]; linarith)
  have hs : 2*δ ≤ 1/(2*(n : ℝ)) := by
    unfold δ
    apply le_of_eq
    field_simp
    ring
  obtain ⟨h₁, h₂, h₃⟩ := repair_grid hKpos hp (hq'.le.trans he') (by positivity) hd.le hs hz
  refine ⟨hp, repair δ z, h₁, ?_, h₃⟩
  intro m hm' hK' k hk'
  obtain ⟨⟨hl, hu⟩, hh⟩ := h₂ m hm' hK' k hk'
  exact ⟨⟨hl, hu.trans (mul_le_mul_of_nonneg_right hR.le (mass_nonneg n k))⟩, hh⟩


set_option maxHeartbeats 400000 in
theorem not_arithmetic_two_half : ¬ Arithmetic 2 (1/2) := by
  intro hA
  obtain ⟨R, hRpos, hgrid⟩ := arithmetic_grid_data_fixed (K := 2) (by norm_num) hA
  have hRpos_real : 0 < (R : ℝ) := by exact_mod_cast hRpos
  let ε : ℝ := min (1/4) (1/(64*(R:ℝ)))
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε4 : ε ≤ 1/4 := min_le_left _ _
  have hεR : ε ≤ 1/(64*(R:ℝ)) := min_le_right _ _
  let β : ℝ := 1/2 - ε
  have hβ0 : 0 < β := by dsimp [β]; linarith
  have hβhalf : β < 1/2 := by dsimp [β]; linarith
  have hβθ : β < 1/2 := hβhalf
  obtain ⟨ηq, hηq, hfreq⟩ := hgrid β hβ0 hβθ
  have hηqR : 0 < (ηq : ℝ) := by exact_mod_cast hηq
  obtain ⟨b, hb, g, hdata⟩ := grid_data_continuum (K := 2) (η := (ηq:ℝ)) (C := (R:ℝ)) (θ := β)
    ⟨hβ0, by linarith⟩ hηqR hRpos_real hfreq
  let F : Vec 1 → ℝ := fun u => g 2 (chart u) * density (chart u)
  let f0 : Vec 0 → ℝ := fun _ => 1
  have hf0 : Measurable f0 := measurable_const
  have ht0 : TestAt β f0 := by
    refine ⟨fun _ => by norm_num, ?_⟩
    intro x hx
    have h0 : β ≤ 0 := by simpa using hx
    linarith
  have hshape : Shape 2 b (R:ℝ) g := hdata.shape
  have hFint : Integrable F (patchVol 1) := by
    have h := Shape.row_integrable hshape hb (j := 1) (by norm_num) (r := 0) (θ := β)
      (f := f0) measurable_const ht0
    simpa [F, projects_zero, f0] using h
  have hrow0 := hdata.2.2 0 (by norm_num) f0 hf0 ht0
  have hdec0 := continuousRow_two_eq g f0
  have hlayer0 : (∫ u : Vec 0, g 1 (chart u) * density (chart u) * projects f0 (chart u) ∂patchVol 0) = -1 := by
    rw [point_layer_integral_mul (g := g 1) (f := f0)]
    rw [hdata.1]
    simp [f0]
  have hlayer1 : (∫ u : Vec 1, g 2 (chart u) * density (chart u) * projects f0 (chart u) ∂patchVol 1)
      = ∫ u in patchSet 1, F u := by
    have hEq : (fun u : Vec 1 => g 2 (chart u) * density (chart u) * projects f0 (chart u))
        =ᵐ[patchVol 1] F := by
      filter_upwards with u
      rw [projects_zero]
      simp [F, f0]
    rw [integral_congr_ae hEq]
    simp [patchVol, F]
  have hmass : (∫ u in patchSet 1, F u) = 1 := by
    have h := hrow0
    rw [hdec0, hlayer0, hlayer1] at h
    linarith
  let f1 : Vec 1 → ℝ := fun x => if x 0 < β then 1 else 0
  have hf1 : Measurable f1 := by
    apply Measurable.ite
    · exact measurableSet_lt (measurable_pi_apply 0) measurable_const
    · exact measurable_const
    · exact measurable_const
  have ht1 : TestAt β f1 := by
    refine ⟨?_, ?_⟩
    · intro x; dsimp [f1]; split_ifs <;> norm_num
    · intro x hx
      have hx0 : β ≤ x 0 := by simpa using hx
      dsimp [f1]
      rw [if_neg (by linarith)]
  let S : Set (Vec 1) := {u | β ≤ u 0 ∧ u 0 ≤ 1 - β}
  have hSmeas : MeasurableSet S := by
    dsimp [S]
    exact (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
      (measurableSet_le (measurable_pi_apply 0) measurable_const)
  have hS_sub : S ⊆ patchSet 1 := by
    intro u hu
    have h1 : 0 < u 0 := by linarith [hu.1, hβ0]
    have h2 : u 0 < 1 := by linarith [hu.2, hβhalf]
    change chart u ∈ simplex 2
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> simp [chart] <;> linarith
    · simp [chart, Fin.sum_univ_one]
  have hproj : ∀ u : Vec 1, projects f1 (chart u) = if u ∈ S then 0 else 1 := by
    intro u
    rw [projects_one_two]
    have hc0 : (chart u) 0 = 1 - u 0 := by simp [chart]
    have hc1 : (chart u) 1 = u 0 := by simp [chart]
    have e0 : (fun _ : Fin 1 => (chart u) 0) = (fun _ : Fin 1 => 1 - u 0) := by
      funext i; fin_cases i; exact hc0
    have e1 : (fun _ : Fin 1 => (chart u) 1) = (fun _ : Fin 1 => u 0) := by
      funext i; fin_cases i; exact hc1
    rw [e0, e1]
    by_cases hu : u ∈ S
    · have h1 : ¬ u 0 < β := by linarith [hu.1]
      have h2 : ¬ 1 - u 0 < β := by linarith [hu.2]
      simp [f1, h1, h2, hu]
    · have hcase : u 0 < β ∨ 1 - β < u 0 := by
        by_cases h : u 0 < β
        · exact Or.inl h
        · right
          have hge : β ≤ u 0 := le_of_not_gt h
          by_contra hle
          exact hu ⟨hge, le_of_not_gt hle⟩
      rcases hcase with h | h
      · have h2 : ¬ 1 - u 0 < β := by linarith
        simp [f1, h, h2, hu]
      · have h1 : ¬ u 0 < β := by linarith
        have h2 : 1 - u 0 < β := by linarith
        simp [f1, h1, h2, hu]
  have hrow1 := hdata.2.2 1 (by norm_num) f1 hf1 ht1
  have hdec1 := continuousRow_two_eq g f1
  have hlayer0' : (∫ u : Vec 0, g 1 (chart u) * density (chart u) * projects f1 (chart u) ∂patchVol 0) = 0 := by
    rw [point_layer_integral_mul_one (g := g 1) (f := f1)]
    rw [hdata.1]
    have hf1_one : f1 (fun _ => 1) = 0 := by
      dsimp [f1]
      have h : ¬ (1:ℝ) < β := by linarith
      simp [h]
    rw [hf1_one]
    ring
  have hIntS : Integrable (S.indicator F) (patchVol 1) := hFint.indicator hSmeas
  have hlayer1' : (∫ u : Vec 1, g 2 (chart u) * density (chart u) * projects f1 (chart u) ∂patchVol 1)
      = (∫ u in patchSet 1, F u) - ∫ u in S, F u := by
    have hEq : (fun u : Vec 1 => g 2 (chart u) * density (chart u) * projects f1 (chart u))
        =ᵐ[patchVol 1] (fun u : Vec 1 => F u * (1 - S.indicator (fun _ => (1:ℝ)) u)) := by
      filter_upwards with u
      rw [hproj]
      by_cases hu : u ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hu, F]
    rw [integral_congr_ae hEq]
    have hsub : (fun u : Vec 1 => F u * (1 - S.indicator (fun _ => (1:ℝ)) u))
        = (fun u : Vec 1 => F u - S.indicator F u) := by
      funext u
      by_cases hu : u ∈ S
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
        simp
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]
        simpa [F]
    rw [hsub, integral_sub hFint hIntS]
    rw [show (∫ u : Vec 1, F u ∂patchVol 1) = ∫ u in patchSet 1, F u by simp [patchVol]]
    rw [show (∫ a : Vec 1, S.indicator F a ∂patchVol 1) = ∫ a in patchSet 1, S.indicator F a by simp [patchVol]]
    rw [setIntegral_indicator (s := patchSet 1) (t := S) hSmeas]
    rw [show patchSet 1 ∩ S = S from Set.inter_eq_right.mpr hS_sub]
  have hmid : (∫ u in S, F u) = 1 := by
    have h := hrow1
    rw [hdec1, hlayer0', hlayer1', hmass] at h
    linarith
  have hle_const : ∀ u ∈ S, F u ≤ (R:ℝ) * (1/(2*β^2)) := by
    intro u hu
    have hu' : u ∈ patchSet 1 := hS_sub hu
    have hx : chart u ∈ simplex 2 := by simpa [patchSet] using hu'
    have hle : g 2 (chart u) ≤ (R:ℝ) :=
      (((hdata.2.1 2 (by norm_num) (by norm_num)).2 (chart u) hx).1).2
    have hdens_nonneg : 0 ≤ density (chart u) := Sampling.density_nonneg hx
    have hc0 : (chart u) 0 = 1 - u 0 := by simp [chart]
    have hc1 : (chart u) 1 = u 0 := by simp [chart]
    have hprod : β^2 ≤ (chart u) 0 * (chart u) 1 := by
      rw [hc0, hc1]
      have hx : (0:ℝ) ≤ (1 - u 0) - β := by linarith [hu.2]
      have hy : (0:ℝ) ≤ u 0 - β := by linarith [hu.1]
      nlinarith [mul_nonneg hx hy, mul_nonneg hβ0.le hx, mul_nonneg hβ0.le hy]
    have hdens_eq : density (chart u) = 1/(2*((chart u) 0 * (chart u) 1)) := by
      simp [density, Fin.prod_univ_two, Nat.factorial]
    have hdens_le : density (chart u) ≤ 1/(2*β^2) := by
      rw [hdens_eq]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    calc
      F u = g 2 (chart u) * density (chart u) := rfl
      _ ≤ (R:ℝ) * density (chart u) := mul_le_mul_of_nonneg_right hle hdens_nonneg
      _ ≤ (R:ℝ) * (1/(2*β^2)) := mul_le_mul_of_nonneg_left hdens_le (by positivity)
  have hFintOn : IntegrableOn F S volume := by
    show Integrable F (volume.restrict S)
    exact hFint.mono_measure (Measure.restrict_mono hS_sub le_rfl)
  have hvol_ne_top : volume S ≠ ⊤ := by
    rw [volume_middle β hβ0 hβhalf]
    exact ENNReal.ofReal_ne_top
  have hInt_const : IntegrableOn (fun _ : Vec 1 => (R:ℝ) * (1/(2*β^2))) S volume :=
    integrableOn_const hvol_ne_top
  have hbound1 : (∫ u in S, F u) ≤ ∫ u in S, (R:ℝ) * (1/(2*β^2)) :=
    setIntegral_mono_on hFintOn hInt_const hSmeas hle_const
  have hInt_const_eq : (∫ u in S, (R:ℝ) * (1/(2*β^2))) = ((R:ℝ) * (1/(2*β^2))) * (1 - 2*β) := by
    rw [setIntegral_const, smul_eq_mul]
    have hvol : volume.real S = 1 - 2*β := by
      change (volume S).toReal = 1 - 2*β
      rw [volume_middle β hβ0 hβhalf]
      exact ENNReal.toReal_ofReal (by linarith)
    rw [hvol]
    ring
  have hsmall : ((R:ℝ) * (1/(2*β^2))) * (1 - 2*β) ≤ 1/4 := by
    have hβge : (1/4:ℝ) ≤ β := by dsimp [β]; linarith
    have hβsq : (1/16:ℝ) ≤ β^2 := by nlinarith
    have hcoef : 1/(2*β^2) ≤ 8 := by
      have hden : (1/8:ℝ) ≤ 2*β^2 := by nlinarith
      have := one_div_le_one_div_of_le (show (0:ℝ) < 1/8 by norm_num) hden
      simpa using this
    have hlen : 1 - 2*β = 2*ε := by dsimp [β]; ring
    have hRε : (R:ℝ) * ε ≤ 1/64 := by
      have h64 : (0:ℝ) < 64 * (R:ℝ) := by positivity
      have h := hεR
      rw [le_div_iff₀ h64] at h
      nlinarith
    calc
      ((R:ℝ) * (1/(2*β^2))) * (1 - 2*β) ≤ ((R:ℝ) * 8) * (1 - 2*β) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ = ((R:ℝ) * 8) * (2*ε) := by rw [hlen]
      _ = 16 * ((R:ℝ) * ε) := by ring
      _ ≤ 16 * (1/64) := by nlinarith [hRε]
      _ = 1/4 := by norm_num
  have hbound : (∫ u in S, F u) ≤ 1/4 := by
    calc
      (∫ u in S, F u) ≤ ∫ u in S, (R:ℝ) * (1/(2*β^2)) := hbound1
      _ = ((R:ℝ) * (1/(2*β^2))) * (1 - 2*β) := hInt_const_eq
      _ ≤ 1/4 := hsmall
  linarith [hmid, hbound]

end Empirical

theorem main_two_endpoint_full :
    cutoff (Continuum 2) = 1/2 ∧ cutoff (Grid 2) = 1/2 ∧
    cutoff (Arithmetic 2) = 1/2 ∧ ¬ Continuum 2 (1/2) ∧
    ¬ Grid 2 (1/2) ∧ ¬ Arithmetic 2 (1/2) :=
  ⟨cutoff_two_continuum, cutoff_two_grid, cutoff_two_arithmetic,
    not_continuum_two_half, not_grid_two_half, Empirical.not_arithmetic_two_half⟩

end FixedLayers