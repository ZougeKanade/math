module
public import FixedLayers.Chart
public import FixedLayers.Bernstein
public import FixedLayers.CommonCutoff
public import FixedLayers.Necessity
public import FixedLayers.Main

@[expose] public section
noncomputable section
open Finset MeasureTheory Set
namespace FixedLayers

def endpointG (a : ℝ) : Factors
| 1, _ => -1
| 2, x => if ∀ i, a ≤ x i then 2 * x 0 * x 1 / (1 - 2*a) else 0
| _, _ => 0

theorem endpointG_one (a : ℝ) : endpointG a 1 (fun _ => 1) = -1 := rfl


theorem projects_zero {m : ℕ} (f : Vec 0 → ℝ) (x : Vec m) :
    projects f x = f (fun _ => 0) := by
  unfold projects
  have h : ∀ e : Fin 0 ↪ Fin m, x ∘ e = (fun _ => 0) := fun e => Subsingleton.elim _ _
  simp [h]

theorem point_layer_integral_mul (g : Vec 1 → ℝ) (f : Vec 0 → ℝ) :
    (∫ u : Vec 0, g (chart u) * density (chart u) * projects f (chart u) ∂patchVol 0)
      = g (fun _ => 1) * f (fun _ => 0) := by
  rw [patchVol_zero, integral_dirac, chart_zero]
  rw [projects_zero]
  simp [density]

theorem endpointG_shape {a C : ℝ} (ha0 : 0 < a) (ha : a < 1/2) (hC : C = 2/(1-2*a)) :
    Shape 2 a C (endpointG a) := by
  have hden : 0 < 1 - 2*a := by linarith
  have hCpos : 0 < C := by rw [hC]; positivity
  refine ⟨endpointG_one a, ?_⟩
  intro m hm hmK
  interval_cases m
  · -- m = 1
    refine ⟨measurable_const, ?_⟩
    intro x hx
    have hx0 : x 0 = 1 := by simpa using hx.2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp [endpointG]
    · simp [endpointG]; linarith
    · rintro ⟨i,hi⟩
      fin_cases i
      simp at hi
      linarith
    · intro σ
      rfl
  · -- m = 2
    have hset : MeasurableSet {x : Vec 2 | ∀ i, a ≤ x i} := by
      rw [show {x : Vec 2 | ∀ i, a ≤ x i} = ⋂ i, {x | a ≤ x i} by ext x; simp]
      exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
    refine ⟨?_, ?_⟩
    · change Measurable (fun x : Vec 2 => if ∀ i, a ≤ x i then 2*x 0*x 1/(1-2*a) else 0)
      exact Measurable.ite hset (by fun_prop) measurable_const
    · intro x hx
      have hx0 : 0 < x 0 := hx.1 0
      have hx1 : 0 < x 1 := hx.1 1
      have hx0le : x 0 ≤ 1 := by
        have := single_le_sum (f := x) (fun i _ => (hx.1 i).le) (mem_univ 0)
        linarith [hx.2]
      have hx1le : x 1 ≤ 1 := by
        have := single_le_sum (f := x) (fun i _ => (hx.1 i).le) (mem_univ 1)
        linarith [hx.2]
      have hiff : ∀ σ : Equiv.Perm (Fin 2), ((∀ i, a ≤ (x ∘ σ) i) ↔ ∀ i, a ≤ x i) := by
        intro σ
        constructor
        · intro hs i
          have := hs (σ.symm i)
          simpa using this
        · intro hs i
          exact hs (σ i)
      have hprod : ∀ σ : Equiv.Perm (Fin 2), (x ∘ σ) 0 * (x ∘ σ) 1 = x 0 * x 1 := by
        intro σ
        have hp : (∏ i : Fin 2, x (σ i)) = ∏ i : Fin 2, x i :=
          Equiv.prod_comp σ (fun i => x i)
        simpa [Fin.prod_univ_two] using hp
      by_cases h : ∀ i, a ≤ x i
      · have hg : endpointG a 2 x = 2*x 0*x 1/(1-2*a) := by simp [endpointG, h]
        rw [hg]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · have hnonneg : 0 ≤ 2*x 0*x 1/(1-2*a) := div_nonneg (by positivity) hden.le
          linarith
        · rw [hC]
          have hmul : 2*x 0*x 1 ≤ 2 := by
            have hx : x 0 * x 1 ≤ x 0 := by
              simpa using mul_le_mul_of_nonneg_left hx1le hx0.le
            nlinarith
          exact div_le_div_of_nonneg_right hmul hden.le
        · rintro ⟨i,hi⟩
          exact False.elim (hi.not_ge (h i))
        · intro σ
          have hcond : ∀ i, a ≤ (x ∘ σ) i := fun i => h (σ i)
          have hcond' : a ≤ x (σ 0) ∧ a ≤ x (σ 1) := ⟨hcond 0, hcond 1⟩
          have hp' : x (σ 0) * x (σ 1) = x 0 * x 1 := by
            simpa [Function.comp] using hprod σ
          simp [endpointG, hcond']
          rw [show (2:ℝ) * x (σ 0) * x (σ 1) = 2 * (x (σ 0) * x (σ 1)) by ring]
          rw [hp']
          ring
      · have hg : endpointG a 2 x = 0 := by simp [endpointG, h]
        rw [hg]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · norm_num
        · exact hCpos.le
        · rintro _; rfl
        · intro σ
          have hcond : ¬ ∀ i, a ≤ (x ∘ σ) i := fun hs => h ((hiff σ).mp hs)
          have hcond' : ¬ (a ≤ x (σ 0) ∧ a ≤ x (σ 1)) := by
            intro hc
            exact hcond (fun i => by
              fin_cases i
              · exact hc.1
              · exact hc.2)
          simp [endpointG, hcond']


theorem patchSet_one_eq : patchSet 1 = Bernstein.openChart 1 1 := by
  ext u
  simp [patchSet, simplex, chart, Bernstein.openChart, Fin.sum_univ_one, Fin.forall_fin_two]
  tauto

theorem endpointG_mass {a : ℝ} (ha0 : 0 < a) (ha : a < 1/2) :
    (∫ u in patchSet 1, endpointG a 2 (chart u) * density (chart u)) = 1 := by
  rw [patchSet_one_eq]
  have hshape : Shape 2 a (2/(1-2*a)) (endpointG a) :=
    endpointG_shape ha0 ha rfl
  have htest : TestAt (1/2 : ℝ) (fun _ : Vec 0 => (1:ℝ)) := by
    refine ⟨fun _ => by norm_num, ?_⟩
    intro x hx
    norm_num at hx
  have hint : Integrable (fun u : Vec 1 => endpointG a 2 (chart u) * density (chart u)) (patchVol 1) := by
    have h := Shape.row_integrable hshape ha0 (j := 1) (by norm_num) (r := 0) (θ := (1/2 : ℝ))
      (f := fun _ : Vec 0 => (1:ℝ)) measurable_const htest
    simpa [projects_zero] using h
  have hf : IntegrableOn (fun u : Vec 1 => endpointG a 2 (chart u) * density (chart u)) (Bernstein.openChart 1 1) volume := by
    show Integrable (fun u : Vec 1 => endpointG a 2 (chart u) * density (chart u)) (volume.restrict (Bernstein.openChart 1 1))
    simpa [patchVol, patchSet_one_eq] using hint
  rw [Bernstein.integral_openChart_cons (j := 0) (t := 1) hf]
  rw [show Bernstein.openChart 0 1 = Set.univ by ext y; simp [Bernstein.openChart]]
  rw [setIntegral_univ]
  rw [Measure.volume_pi_eq_dirac (fun _ => (0:ℝ)), integral_dirac]
  have hchart : ∀ u : ℝ, chart (Fin.cons u (fun _ : Fin 0 => (0:ℝ))) = (fun i : Fin 2 => if i = 0 then 1-u else u) := by
    intro u
    funext i
    fin_cases i <;> simp [chart, Fin.sum_univ_one]
  simp only [hchart]
  -- now one-dimensional integral
  have hden : 0 < 1 - 2*a := by linarith
  have hset : MeasurableSet (Set.Icc a (1-a)) := measurableSet_Icc
  have hfun : (fun u : ℝ => endpointG a 2 (fun i : Fin 2 => if i = 0 then 1-u else u) *
      density (fun i : Fin 2 => if i = 0 then 1-u else u))
      = (Set.Icc a (1-a)).indicator (fun _ : ℝ => 1/(1-2*a)) := by
    funext u
    by_cases hu : u ∈ Set.Icc a (1-a)
    · rw [Set.indicator_of_mem hu]
      have h1 : a ≤ 1 - u := by
        have := hu.2
        linarith
      have h2 : a ≤ u := hu.1
      have h3 : 1 - 2*a ≠ 0 := by positivity
      have hu0 : u ≠ 0 := by linarith [ha0, hu.1]
      have hu1 : 1 - u ≠ 0 := by linarith [hu.2, ha]
      simp [endpointG, h1, h2, density, Fin.prod_univ_two]
      field_simp [h3, hu0, hu1]
    · rw [Set.indicator_of_notMem hu]
      have hnot : ¬ (a ≤ 1 - u ∧ a ≤ u) := by
        intro h
        apply hu
        constructor
        · exact h.2
        · linarith [h.1]
      simp [endpointG, hnot]
  rw [hfun, integral_indicator hset, integral_const]
  have hsub : Set.Icc a (1-a) ⊆ Set.Ioo (0:ℝ) 1 := by
    intro x hx
    constructor <;> linarith [hx.1, hx.2, ha0, ha]
  have hInter : Set.Icc a (1-a) ∩ Set.Ioo (0:ℝ) 1 = Set.Icc a (1-a) :=
    Set.inter_eq_left.mpr hsub
  simp only [Fin.sum_univ_zero, sub_zero]
  rw [MeasureTheory.Measure.real_def]
  rw [MeasureTheory.Measure.restrict_restrict_of_subset hsub]
  rw [MeasureTheory.Measure.restrict_apply MeasurableSet.univ]
  simp only [Set.univ_inter]
  rw [Real.volume_Icc]
  simp
  have harg : (0:ℝ) ≤ 1 - a - a := by linarith
  rw [ENNReal.toReal_ofReal harg]
  field_simp [show (1 - a * 2) ≠ 0 by nlinarith]
  ring

theorem projects_one_one (f : Vec 1 → ℝ) (x : Vec 1) : projects f x = f x := by
  rw [projects]
  rw [Finset.sum_eq_single (Function.Embedding.refl (Fin 1))]
  · rfl
  · intro b _ hb
    have h : b = Function.Embedding.refl (Fin 1) := by
      ext j
      fin_cases j
      exact congrArg Fin.val (Subsingleton.elim _ _)
    exact absurd h hb
  · intro h
    simp at h

def embOneTwoEquiv : (Fin 1 ↪ Fin 2) ≃ Fin 2 where
  toFun e := e 0
  invFun i := ⟨fun _ => i, by intro a b _; exact Subsingleton.elim a b⟩
  left_inv e := by
    ext j
    fin_cases j
    rfl
  right_inv i := rfl

theorem projects_one_two (f : Vec 1 → ℝ) (x : Vec 2) :
    projects f x = f (fun _ => x 0) + f (fun _ => x 1) := by
  rw [projects]
  rw [Fintype.sum_equiv embOneTwoEquiv (fun e => f (x ∘ e)) (fun i => f (fun _ => x i))]
  · simp [Fin.sum_univ_two]
  · intro e
    change f (x ∘ e) = f (fun _ => x (e 0))
    congr 1
    funext j
    fin_cases j
    rfl

theorem point_layer_integral_mul_one (g : Vec 1 → ℝ) (f : Vec 1 → ℝ) :
    (∫ u : Vec 0, g (chart u) * density (chart u) * projects f (chart u) ∂patchVol 0)
      = g (fun _ => 1) * f (fun _ => 1) := by
  rw [patchVol_zero, integral_dirac, chart_zero]
  rw [projects_one_one]
  simp [density]

theorem endpointG_row_zero {a : ℝ} (ha0 : 0 < a) (ha : a < 1/2) (f : Vec 0 → ℝ) :
    continuousRow 2 (endpointG a) f = 0 := by
  have hshape : Shape 2 a (2/(1-2*a)) (endpointG a) :=
    endpointG_shape ha0 ha rfl
  have hmass := endpointG_mass ha0 ha
  have hrow : continuousRow 2 (endpointG a) f =
      (∫ u : Vec 0, endpointG a 1 (chart u) * density (chart u) * projects f (chart u) ∂patchVol 0)
      + (∫ u : Vec 1, endpointG a 2 (chart u) * density (chart u) * projects f (chart u) ∂patchVol 1) := by
    simp only [continuousRow]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [patchVol, patchSet] <;> norm_num
  rw [hrow]
  have h0 : (∫ u : Vec 0, endpointG a 1 (chart u) * density (chart u) * projects f (chart u) ∂patchVol 0)
      = - f (fun _ => 0) := by
    have := point_layer_integral_mul (g := fun _ : Vec 1 => (-1:ℝ)) (f := f)
    simpa [endpointG] using this
  have h1 : (∫ u : Vec 1, endpointG a 2 (chart u) * density (chart u) * projects f (chart u) ∂patchVol 1)
      = (∫ u in patchSet 1, endpointG a 2 (chart u) * density (chart u)) * f (fun _ => 0) := by
    calc
      (∫ u : Vec 1, endpointG a 2 (chart u) * density (chart u) * projects f (chart u) ∂patchVol 1)
          = ∫ u : Vec 1, (endpointG a 2 (chart u) * density (chart u)) * f (fun _ => 0) ∂patchVol 1 := by
              apply integral_congr_ae
              filter_upwards with u
              rw [projects_zero]
      _ = (∫ u : Vec 1, endpointG a 2 (chart u) * density (chart u) ∂patchVol 1) * f (fun _ => 0) := by
              rw [integral_mul_const]
  rw [h0, h1, hmass]
  ring

theorem endpointG_row_one {a θ : ℝ} (ha0 : 0 < a) (ha : a < 1/2) (hθ : θ < a)
    (f : Vec 1 → ℝ) (htest : TestAt θ f) :
    continuousRow 2 (endpointG a) f = 0 := by
  have hrow : continuousRow 2 (endpointG a) f =
      (∫ u : Vec 0, endpointG a 1 (chart u) * density (chart u) * projects f (chart u) ∂patchVol 0)
      + (∫ u : Vec 1, endpointG a 2 (chart u) * density (chart u) * projects f (chart u) ∂patchVol 1) := by
    simp only [continuousRow]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [patchVol, patchSet] <;> norm_num
  rw [hrow]
  have h0 : (∫ u : Vec 0, endpointG a 1 (chart u) * density (chart u) * projects f (chart u) ∂patchVol 0)
      = - f (fun _ => 1) := by
    have := point_layer_integral_mul_one (g := fun _ : Vec 1 => (-1:ℝ)) (f := f)
    simpa [endpointG] using this
  have h1 : (∫ u : Vec 1, endpointG a 2 (chart u) * density (chart u) * projects f (chart u) ∂patchVol 1) = 0 := by
    have hzero : ∀ u : Vec 1, endpointG a 2 (chart u) * density (chart u) * projects f (chart u) = 0 := by
      intro u
      by_cases hc : a ≤ 1 - u 0 ∧ a ≤ u 0
      · have hproj : projects f (chart u) = f (fun _ => 1 - u 0) + f (fun _ => u 0) := by
          rw [projects_one_two]
          congr 2 <;> funext i <;> fin_cases i <;> simp [chart, Fin.sum_univ_one]
        have hz1 : f (fun _ => 1 - u 0) = 0 := by
          apply htest.2
          have : θ ≤ 1 - u 0 := by linarith
          simpa using this
        have hz2 : f (fun _ => u 0) = 0 := by
          apply htest.2
          have : θ ≤ u 0 := by linarith
          simpa using this
        rw [hproj, hz1, hz2, add_zero, mul_zero]
      · have hnot : ¬ (∀ i, a ≤ chart u i) := by
          intro hall
          apply hc
          constructor
          · have := hall 0
            simpa [chart, Fin.sum_univ_one] using this
          · have := hall 1
            simpa [chart] using this
        simp [endpointG, hnot]
    simp [hzero]
  have hf1 : f (fun _ => 1) = 0 := by
    apply htest.2
    have : θ ≤ (1:ℝ) := by linarith
    simpa using this
  rw [h0, h1, hf1]
  ring

theorem endpointG_continuousData {a θ : ℝ} (ha0 : 0 < a) (ha : a < 1/2) (hθ : θ < a) :
    ContinuousData 2 a (2/(1-2*a)) θ (endpointG a) := by
  refine ⟨endpointG_one a, (endpointG_shape ha0 ha rfl).2, ?_⟩
  intro r hr f hf htest
  have hrle : r ≤ 1 := Nat.lt_succ_iff.mp hr
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · subst h0
    exact endpointG_row_zero ha0 ha f
  · have hr1 : r = 1 := le_antisymm hrle hpos
    subst hr1
    exact endpointG_row_one ha0 ha hθ f htest

theorem continuum_two_lower {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1/2) :
    Continuum 2 θ := by
  obtain ⟨a, hθa, ha⟩ := exists_between hθ
  have ha0 : 0 < a := lt_trans hθ0 hθa
  refine ⟨⟨hθ0, lt_trans hθ (by norm_num)⟩, a, 2/(1-2*a), ha0, ?_, endpointG a, endpointG_continuousData ha0 ha hθa⟩
  exact div_pos (by norm_num) (by linarith)


theorem continuousRow_two_eq (g : Factors) {r : ℕ} (f : Vec r → ℝ) :
    continuousRow 2 g f =
      (∫ u : Vec 0, g 1 (chart u) * density (chart u) * projects f (chart u) ∂patchVol 0)
      + (∫ u : Vec 1, g 2 (chart u) * density (chart u) * projects f (chart u) ∂patchVol 1) := by
  simp only [continuousRow]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp [patchVol, patchSet] <;> norm_num

theorem not_continuum_two_upper {θ : ℝ} (hθ0 : 0 < θ) (hθ : 1/2 ≤ θ) :
    ¬ Continuum 2 θ := by
  rintro ⟨hI, η, C, hη, hC, g, hdata⟩
  have hθ1 : θ < 1 := hI.2
  let f0 : Vec 0 → ℝ := fun _ => 1
  have hf0 : Measurable f0 := measurable_const
  have ht0 : TestAt θ f0 := by
    constructor
    · intro x; simp [f0]
    · intro x hx
      have h0 : θ ≤ 0 := by simpa using hx
      linarith
  have hrow0 := hdata.2.2 0 (by norm_num) f0 hf0 ht0
  have hdec0 := continuousRow_two_eq g f0
  have hlayer0 : (∫ u : Vec 0, g 1 (chart u) * density (chart u) * projects f0 (chart u) ∂patchVol 0) = -1 := by
    rw [point_layer_integral_mul (g := g 1) (f := f0)]
    rw [hdata.1]
    simp [f0]
  have hlayer1 : (∫ u : Vec 1, g 2 (chart u) * density (chart u) * projects f0 (chart u) ∂patchVol 1)
      = ∫ u in patchSet 1, g 2 (chart u) * density (chart u) := by
    have hEq : (fun u : Vec 1 => g 2 (chart u) * density (chart u) * projects f0 (chart u))
        =ᵐ[patchVol 1] (fun u : Vec 1 => g 2 (chart u) * density (chart u)) := by
      filter_upwards with u
      rw [projects_zero]
      simp [f0]
    rw [integral_congr_ae hEq]
    simp [patchVol]
  have hmass : (∫ u in patchSet 1, g 2 (chart u) * density (chart u)) = 1 := by
    have h := hrow0
    rw [hdec0, hlayer0, hlayer1] at h
    linarith
  let f1 : Vec 1 → ℝ := fun x => if x 0 < 1 - θ then 1 else if x 0 < θ then 1/2 else 0
  have hf1 : Measurable f1 := by
    apply Measurable.ite
    · exact measurableSet_lt (measurable_pi_apply 0) measurable_const
    · exact measurable_const
    · apply Measurable.ite
      · exact measurableSet_lt (measurable_pi_apply 0) measurable_const
      · exact measurable_const
      · exact measurable_const
  have ht1 : TestAt θ f1 := by
    constructor
    · intro x
      dsimp [f1]
      split_ifs <;> norm_num
    · intro x hx
      have hx0 : θ ≤ x 0 := by simpa using hx
      dsimp [f1]
      rw [if_neg (by linarith), if_neg (by linarith)]
  have hpt : ∀ u : Vec 1, u ≠ (fun _ : Fin 1 => 1 - θ) → u ≠ (fun _ : Fin 1 => θ) →
      projects f1 (chart u) = 1 := by
    intro u h1 h2
    have hu1 : u 0 ≠ 1 - θ := by
      intro h
      exact h1 (funext fun i => by fin_cases i; simpa using h)
    have hu2 : u 0 ≠ θ := by
      intro h
      exact h2 (funext fun i => by fin_cases i; simpa using h)
    rw [projects_one_two]
    have hc0 : (chart u) 0 = 1 - u 0 := by simp [chart]
    have hc1 : (chart u) 1 = u 0 := by simp [chart]
    have e0 : (fun _ : Fin 1 => (chart u) 0) = (fun _ : Fin 1 => 1 - u 0) := by
      funext i; fin_cases i; exact hc0
    have e1 : (fun _ : Fin 1 => (chart u) 1) = (fun _ : Fin 1 => u 0) := by
      funext i; fin_cases i; exact hc1
    have hval : f1 (fun _ : Fin 1 => 1 - u 0) + f1 (fun _ : Fin 1 => u 0) = 1 := by
      dsimp [f1]
      rcases lt_or_gt_of_ne hu1 with hlt | hgt
      · have hA : ¬ (1 - u 0) < 1 - θ := by linarith
        have hB : ¬ (1 - u 0) < θ := by linarith
        simp [hlt, hA, hB]
      · by_cases hcase : u 0 < θ
        · have hA : ¬ u 0 < 1 - θ := by linarith
          have hB : ¬ (1 - u 0) < 1 - θ := by linarith
          have hC : (1 - u 0) < θ := by linarith
          simp [hA, hcase, hB, hC]
          norm_num
        · have hge : θ < u 0 := lt_of_le_of_ne (le_of_not_gt hcase) (Ne.symm hu2)
          have hA : ¬ u 0 < 1 - θ := by linarith
          have hB : (1 - u 0) < 1 - θ := by linarith
          simp [hA, hcase, hB]
    rw [e0, e1]
    exact hval
  have hproj_ae : ∀ᵐ u ∂(patchVol 1), projects f1 (chart u) = 1 := by
    rw [MeasureTheory.ae_iff]
    have hExcept : {u : Vec 1 | projects f1 (chart u) ≠ 1} ⊆
        ({u : Vec 1 | u = (fun _ : Fin 1 => 1 - θ)} ∪ {u : Vec 1 | u = (fun _ : Fin 1 => θ)}) := by
      intro u hu
      simp only [Set.mem_setOf_eq] at hu ⊢
      by_contra h
      apply hu
      apply hpt u
      · intro h1; exact h (Or.inl h1)
      · intro h2; exact h (Or.inr h2)
    have hnull : patchVol 1
        ({u : Vec 1 | u = (fun _ : Fin 1 => 1 - θ)} ∪ {u : Vec 1 | u = (fun _ : Fin 1 => θ)}) = 0 := by
      haveI : NullSingletonClass (patchVol 1) := by
        unfold patchVol
        infer_instance
      apply measure_union_null
      · simpa using (MeasureTheory.measure_singleton (μ := patchVol 1) (x := (fun _ : Fin 1 => 1 - θ)))
      · simpa using (MeasureTheory.measure_singleton (μ := patchVol 1) (x := (fun _ : Fin 1 => θ)))
    exact measure_mono_null hExcept hnull
  have hrow1 := hdata.2.2 1 (by norm_num) f1 hf1 ht1
  have hdec1 := continuousRow_two_eq g f1
  have hlayer0' : (∫ u : Vec 0, g 1 (chart u) * density (chart u) * projects f1 (chart u) ∂patchVol 0) = 0 := by
    rw [point_layer_integral_mul_one (g := g 1) (f := f1)]
    rw [hdata.1]
    have hf1_one : f1 (fun _ => 1) = 0 := by
      have h1 : ¬ (1 : ℝ) < 1 - θ := by linarith
      have h2 : ¬ (1 : ℝ) < θ := by linarith [hθ1]
      simp [f1, h1, h2]
    rw [hf1_one]
    ring
  have hlayer1' : (∫ u : Vec 1, g 2 (chart u) * density (chart u) * projects f1 (chart u) ∂patchVol 1)
      = ∫ u in patchSet 1, g 2 (chart u) * density (chart u) := by
    have hEq : (fun u : Vec 1 => g 2 (chart u) * density (chart u) * projects f1 (chart u))
        =ᵐ[patchVol 1] (fun u : Vec 1 => g 2 (chart u) * density (chart u)) := by
      filter_upwards [hproj_ae] with u hu
      rw [hu]
      ring
    rw [integral_congr_ae hEq]
    simp [patchVol]
  have hcontra : (1 : ℝ) = 0 := by
    have h := hrow1
    rw [hdec1, hlayer0', hlayer1'] at h
    rw [hmass] at h
    linarith
  exact one_ne_zero hcontra

theorem cutoff_two_continuum : cutoff (Continuum 2) = 1/2 := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨0, mem_insert 0 _⟩
    · intro x hx
      rcases hx with rfl | hx
      · norm_num
      · by_contra hlt
        push_neg at hlt
        exact not_continuum_two_upper hx.1.1 hlt.le hx
  · by_contra h
    push_neg at h
    obtain ⟨c, hc1, hc2⟩ := exists_between h
    have hc0 : 0 < c := lt_of_le_of_lt (cutoff_nonneg (fun _ hx => hx.1)) hc1
    exact not_lt_of_ge (le_cutoff (fun _ hx => hx.1) (continuum_two_lower hc0 hc2)) hc1

theorem cutoff_two_grid : cutoff (Grid 2) = 1/2 := by
  rw [continuum_grid_cutoff (K := 2) (by norm_num), cutoff_two_continuum]

theorem cutoff_two_arithmetic : cutoff (Arithmetic 2) = 1/2 := by
  obtain ⟨_, _, _, _, harith, _, _, _⟩ := fixed_layers 2 (by norm_num)
  rw [harith, cutoff_two_continuum]

theorem not_continuum_two_half : ¬ Continuum 2 (1/2) :=
  not_continuum_two_upper (by norm_num) le_rfl

theorem not_grid_two_half : ¬ Grid 2 (1/2) :=
  fun hg => not_continuum_two_half (grid_continuum (K := 2) (by norm_num) hg)

theorem main_two_endpoint :
    cutoff (Continuum 2) = 1/2 ∧ cutoff (Grid 2) = 1/2 ∧
    cutoff (Arithmetic 2) = 1/2 ∧ ¬ Continuum 2 (1/2) ∧
    ¬ Grid 2 (1/2) :=
  ⟨cutoff_two_continuum, cutoff_two_grid, cutoff_two_arithmetic,
    not_continuum_two_half, not_grid_two_half⟩

end FixedLayers
