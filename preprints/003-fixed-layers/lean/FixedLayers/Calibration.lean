module

public import FixedLayers.BernsteinEstimate
public import FixedLayers.TransferProfile
public import FixedLayers.ExclusionReference

/-! # Positive polynomial probes with known total mass

Averaging over orders is necessary because an arithmetic weight has no
preferred ordering of the prime factors. We transport counts, keeping the
omitted chart coordinate fixed throughout the integration argument.
-/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace FixedLayers.Calibration
open Reconstruction Sampling

variable {m j n : ℕ}

def perm (e : Fin m ↪ Fin m) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective,rfl⟩)

def massMean (k : Counts m) (x : Vec m) : ℝ :=
  projects (Bernstein.bern k) x / (m.factorial : ℝ)

theorem count (m : ℕ) : Fintype.card (Fin m ↪ Fin m) = m.factorial := by
  simp [Fintype.card_embedding_eq, Nat.descFactorial_self]

theorem bern_perm (k : Counts m) (x : Vec m) (e : Fin m ↪ Fin m) :
    Bernstein.bern k (x ∘ e) = Bernstein.bern (k ∘ (perm e).symm) x := by
  let σ := perm e
  have hc : Nat.multinomial univ k = Nat.multinomial univ (k ∘ σ.symm) := by
    have h := Nat.multinomial_spec univ (k ∘ σ.symm)
    have hp := σ.symm.prod_comp (fun i => (k i).factorial)
    simp only [Function.comp_apply] at h
    rw [hp, σ.symm.sum_comp k] at h
    exact Nat.eq_of_mul_eq_mul_left (prod_pos fun _ _ => Nat.factorial_pos _)
      ((Nat.multinomial_spec univ k).trans h.symm)
  unfold Bernstein.bern
  rw [hc]
  congr 1
  have h := Equiv.prod_comp σ (fun i => x i ^ k (σ.symm i))
  simpa [σ, perm, Function.comp_apply, Equiv.symm_apply_apply] using h

theorem massMean_meas (k : Counts m) : Measurable (massMean k) := by
  refine (measurable_projects ?_ m).div_const _
  unfold Bernstein.bern
  fun_prop

theorem massMean_perm (k : Counts m) (x : Vec m) (σ : Equiv.Perm (Fin m)) :
    massMean k (x ∘ σ) = massMean k x := by
  rw [massMean, massMean, perm_projects]

theorem massMean_unit (k : Counts m) {x : Vec m} (hx : x ∈ simplex m) :
    massMean k x ∈ Set.Icc (0 : ℝ) 1 := by
  have hp : 0 < (m.factorial : ℝ) := by positivity
  refine ⟨div_nonneg (sum_nonneg fun e _ =>
    Bernstein.bern_nonneg (fun i => (hx.1 (e i)).le) k) hp.le, (div_le_iff₀ hp).mpr ?_⟩
  calc
    _ ≤ ∑ _e : Fin m ↪ Fin m, (1 : ℝ) := by
      refine sum_le_sum fun e _ => ?_
      rw [bern_perm]
      let l := k ∘ (perm e).symm
      simpa only [sum_singleton] using Bernstein.sum_bern_le (n := ∑ i, l i) (s := {l})
        (fun i => (hx.1 i).le) hx.2 (by simp)
    _ = _ := by rw [sum_const, card_univ, count, nsmul_eq_mul, mul_one, one_mul]

def weighted (k : Counts (j+1)) (u : Vec j) : ℝ :=
  massMean k (chart u) * density (chart u)

theorem weighted_eq (k : Counts (j+1)) :
    weighted k = fun u =>
      (∑ e : Fin (j+1) ↪ Fin (j+1), kernel (k ∘ (perm e).symm) u) /
        ((j+1).factorial : ℝ) := by
  funext u
  simp only [weighted, massMean, projects, bern_perm, div_mul_eq_mul_div, sum_mul, kernel]

theorem weighted_int (hn : 0 < n) {k : Counts (j+1)} (hk : k ∈ gridPoints _ n) :
    Integrable (weighted k) (patchVol j) := by
  rw [weighted_eq]
  exact (integrable_finsetSum _ (fun e _ =>
    (kernel_integrable hn (perm_mem_grid (perm e).symm hk)).integrable)).div_const _

theorem weighted_mass (hn : 0 < n) {k : Counts (j+1)} (hk : k ∈ gridPoints _ n) :
    ∫ u, weighted k u ∂patchVol j = gridMass n k := by
  rw [weighted_eq, integral_div]
  have hsum :
      (∫ u, ∑ e, kernel (k ∘ (perm e).symm) u ∂patchVol j) =
        ∑ e, ∫ u, kernel (k ∘ (perm e).symm) u ∂patchVol j :=
    integral_finsetSum Finset.univ (fun e _ =>
      (kernel_integrable hn (perm_mem_grid (perm e).symm hk)).integrable)
  rw [hsum]
  have he (e : Fin (j+1) ↪ Fin (j+1)) :
      ∫ u, kernel (k ∘ (perm e).symm) u ∂patchVol j = gridMass n k :=
    (kernel_integral hn (perm_mem_grid (perm e).symm hk)).trans (perm_mass _ _ _)
  simp only [he, sum_const, card_univ, count, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

def trimmedMass (k : Counts (j+1)) (b : ℝ) : ℝ :=
  ∫ u, (chart ⁻¹' keep (j+1) b).indicator (weighted k) u ∂patchVol j

theorem choose_cut (hn : 0 < n) {k : Counts (j+1)} (hk : k ∈ gridPoints _ n)
    {η : ℝ} (hη : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ b ≤ η ∧ 0 < trimmedMass k b ∧ trimmedMass k b ≤ gridMass n k := by
  let b (i : ℕ) := 1 / ((i:ℝ)+1)
  have hb : Tendsto b atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun i : ℕ =>
      le_add_of_nonneg_right (zero_le_one : (0:ℝ) ≤ 1)) tendsto_natCast_atTop_atTop)
  let S (i : ℕ) := chart ⁻¹' keep (j+1) (b i)
  have hm (i : ℕ) : MeasurableSet (S i) :=
    (keep_meas _ _).preimage (chart_continuous j).measurable
  have hi := weighted_int hn hk
  have ht : Tendsto (fun i => trimmedMass k (b i)) atTop (𝓝 (gridMass n k)) := by
    rw [← weighted_mass hn hk]
    apply tendsto_integral_of_dominated_convergence (fun u => ‖weighted k u‖)
      (fun i => (hi.indicator (hm i)).aestronglyMeasurable) hi.norm
    · intro i
      refine Eventually.of_forall fun u => ?_
      by_cases h : u ∈ S i
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h,norm_zero]; exact norm_nonneg _
    · filter_upwards [ae_patch j] with u hu
      have ha : ∀ᶠ i in atTop, u ∈ S i :=
        eventually_all.mpr fun l => hb.eventually_le_const (hu.1 l)
      apply tendsto_const_nhds.congr'
      filter_upwards [ha] with i h
      exact (Set.indicator_of_mem h (weighted k)).symm
  obtain ⟨i,hl,hu⟩ := ((ht.eventually (lt_mem_nhds (Sampling.gridMass_pos hn hk))).and
    (hb.eventually_le_const hη)).exists
  refine ⟨b i,by unfold b; positivity,hu,hl,?_⟩
  rw [← weighted_mass hn hk]
  apply integral_mono_ae (hi.indicator (hm i)) hi
  filter_upwards [ae_patch j] with u hu
  by_cases h : u ∈ S i
  · exact le_of_eq (Set.indicator_of_mem h _)
  rw [Set.indicator_of_notMem h]
  exact mul_nonneg (massMean_unit k hu).1 (Sampling.density_nonneg hu)


theorem mean_regular {k : Counts m} (hk : k ∈ gridPoints m n)
    {x y : Vec m} (hx : x ∈ simplex m) (hy : y ∈ simplex m) :
    |massMean k x - massMean k y| ≤ 2*n * ∑ i, |x i - y i| := by
  have hp : 0 < (m.factorial : ℝ) := by positivity
  rw [massMean,massMean,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,projects,
    projects,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _e : Fin m ↪ Fin m, (2*n * ∑ i, |x i - y i|) := by
      apply sum_le_sum
      intro e _
      rw [bern_perm,bern_perm]
      have hs := (mem_gridPoints.mp (perm_mem_grid (perm e).symm hk)).1
      simpa only [sum_singleton] using Bernstein.sum_abs_bern_sub_le
        (fun i => (hx.1 i).le) (fun i => (hy.1 i).le) hx.2 hy.2
        (s := {k ∘ (perm e).symm}) (by simpa using hs)
    _ = _ := by rw [sum_const, card_univ, count, nsmul_eq_mul, mul_comm]

theorem cast_factor (F : Factors) {m l : ℕ} (h : m = l) (x : Vec l) :
    F m (x ∘ Fin.cast h) = F l x := by
  subst m
  rfl

theorem empty_term (F : Factors) (y : Vec 0) (j : ℕ) :
    fiberTerm F y j = ∫ u, F _ (chart u) * density (chart u) ∂patchVol j := by
  have he (u : Vec j) : freePoint y u = chart u := by simp [freePoint,chart]
  have hs : fiberSet (j := j) y = patchSet j := by
    ext u
    have hu : ∑ i, chart u i = 1 := by simp [chart,Fin.sum_univ_succ]
    simp only [fiberSet,patchSet,Set.mem_setOf_eq,he,Set.mem_preimage,simplex,hu,and_true]
  unfold fiberTerm
  rw [hs]
  simp only [Fin.append_left_nil y _ rfl,cast_factor,he,patchVol]

theorem empty_criterion {K : ℕ} {b C : ℝ} {F : Factors} (hb : 0 < b)
    (hf : Shape K b C F)
    (he : (∑ j ∈ range K, ∫ u, F _ (chart u) * density (chart u) ∂patchVol j) = 0)
    {r : ℕ} (y : Vec r) (hy : ∀ i, 0 < y i) (hs : ∑ i, y i ≤ b/2) :
    marginal K F y = 0 := by
  cases r with
  | zero => simpa only [marginal,Nat.sub_zero,empty_term] using he
  | succ r =>
    have hl : y 0 < b := by
      have := single_le_sum (f := y) (fun i _ => (hy i).le) (mem_univ 0)
      linarith
    apply sum_eq_zero
    intro j hj
    have hK : r+1+(j+1) ≤ K := by have := mem_range.mp hj; omega
    unfold fiberTerm
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro u hu
    have hp : Fin.append y (freePoint y u) ∈ simplex (r+1+(j+1)) := by
      constructor
      · intro i
        refine Fin.addCases (fun l => ?_) (fun l => ?_) i
        · simpa using hy l
        · simpa using (show 0 < freePoint y u l from hu l)
      · simp [Fin.sum_univ_add,freePoint,Fin.sum_univ_succ]
        <;> ring
    rw [((hf.2 _ (by omega) hK).2 _ hp).2.1
      ⟨Fin.castAdd (j+1) 0,by simpa using hl⟩,zero_mul]

end FixedLayers.Calibration

