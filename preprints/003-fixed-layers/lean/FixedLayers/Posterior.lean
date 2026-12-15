module

public import FixedLayers.Chart
public import FixedLayers.BernsteinGrid
public import FixedLayers.BernsteinLaw

/-! # Reconstructing a symmetric density on the actual simplex chart -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter
open scoped Topology
namespace FixedLayers.Reconstruction

variable {j m n K r : ℕ} {b η C θ δ : ℝ} {x : Vec m} {k : Counts m} {z : GridWeights}

def keep (m : ℕ) (b : ℝ) : Set (Vec m) := {x | ∀ i, b ≤ x i}

theorem keep_meas (m : ℕ) (b : ℝ) : MeasurableSet (keep m b) := by
  have h : keep m b = ⋂ i, {x | b ≤ x i} := by ext; simp [keep]
  rw [h]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)

def full (n : ℕ) (z : GridWeights) : Factors :=
  fun m => Bernstein.smooth n (gridPoints m n) (z m)

def post (n : ℕ) (z : GridWeights) (b : ℝ) : Factors :=
  fun m => (keep m b).indicator (full n z m)

theorem full_meas (n : ℕ) (z : GridWeights) (m : ℕ) : Measurable (full n z m) := by
  unfold full Bernstein.smooth
  exact Finset.measurable_fun_sum _ fun k _ =>
    measurable_const.mul (Sampling.continuous_bern k).measurable

theorem full_eq (hn : 0 < n) (hx : x ∈ simplex m) :
    full n z m x * density x =
      ∑ k ∈ gridPoints m n, z m k * Bernstein.dir n k x := by
  simpa only [full, Bernstein.density, Fintype.card_fin, density] using
    Bernstein.smooth_mul_density (s := gridPoints m n) hn hx.1
      (fun _ hk => (Sampling.mem_gridPoints.mp hk).1)
      (fun _ hk => (Sampling.mem_gridPoints.mp hk).2) (z m)

theorem full_perm (hn : 0 < n) (hx : x ∈ simplex m)
    (hz : ∀ k ∈ gridPoints m n, ∀ σ : Equiv.Perm (Fin m), z m (k ∘ σ) = z m k)
    (σ : Equiv.Perm (Fin m)) : full n z m (x ∘ σ) = full n z m x := by
  have hx' : x ∘ σ ∈ simplex m := ⟨fun i => hx.1 _, (Equiv.sum_comp σ x).trans hx.2⟩
  have hpos : 0 < ∏ i, x i := prod_pos fun i _ => hx.1 _
  have hfac : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hd : 0 < density x := by unfold density; positivity
  apply mul_right_cancel₀ hd.ne'
  conv_lhs =>
    rhs
    rw [show density x = density (x ∘ σ) by simp [density, Equiv.prod_comp σ x]]
  rw [full_eq hn hx', full_eq hn hx]
  refine sum_bij' (fun k _ => k ∘ σ.symm) (fun k _ => k ∘ σ)
    (fun _ hk => Sampling.perm_mem_grid σ.symm hk) (fun _ hk => Sampling.perm_mem_grid σ hk)
    ?_ ?_ ?_
  · intro k _; funext i; simp
  · intro k _; funext i; simp
  · intro k hk
    rw [hz k hk σ.symm]
    congr 1
    unfold Bernstein.dir
    have he := Equiv.prod_comp σ (fun i => x i ^ ((k ∘ σ.symm) i - 1))
    have hp := Equiv.prod_comp σ.symm (fun i => (((k i - 1).factorial : ℕ) : ℝ))
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at he hp ⊢
    rw [he, hp]

theorem grid_one (hn : 0 < n) : gridPoints 1 n = {fun _ => n} := by
  ext k
  rw [Sampling.mem_gridPoints, mem_singleton]
  constructor
  · rintro ⟨h,_⟩
    funext i
    fin_cases i
    simpa using h
  · rintro rfl
    exact ⟨by simp, fun _ => hn⟩

theorem post_shape (hn : 0 < n) (hb : b ≤ 1) (hC : 0 < C)
    (hz : GridData K n η C θ δ z) : Shape K b C (post n z b) := by
  classical
  constructor
  · have hx : (fun _ => 1) ∈ simplex 1 := by simp [simplex]
    have he := full_eq (z := z) hn hx
    have hp : (fun _ => (1 : ℝ)) ∈ keep 1 b := fun _ => hb
    rw [post, Set.indicator_of_mem hp]
    rw [grid_one hn, sum_singleton, hz.1] at he
    simpa [density, Bernstein.dir, div_self (by positivity : ((n-1).factorial : ℝ) ≠ 0)] using he
  intro m hm hK
  have ha := hz.2.1 m hm hK
  refine ⟨(full_meas _ _ _).indicator (keep_meas _ _), ?_⟩
  intro x hx
  have hf : -1 ≤ full n z m x ∧ full n z m x ≤ C := by
    apply Bernstein.smooth_bounds (s := gridPoints m n) (z := z m) hn (fun i => (hx.1 i).le) hx.2
      (fun _ hk => (Sampling.mem_gridPoints.mp hk).1)
      (fun _ hk => (Sampling.mem_gridPoints.mp hk).2) hC.le
    intro k hk
    simpa [Bernstein.gridMass, gridMass] using (ha k hk).1
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : x ∈ keep m b
    · simpa only [post, Set.indicator_of_mem h] using hf
    · simp [post, Set.indicator_of_notMem h, hC.le]
  · rintro ⟨i,hi⟩
    exact Set.indicator_of_notMem (fun h : x ∈ keep m b => hi.not_ge (h i)) _
  · intro σ
    have he : x ∘ σ ∈ keep m b ↔ x ∈ keep m b := by
      exact ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩
    simp only [post, Set.indicator, he, full_perm hn hx (fun k hk => (ha k hk).2.2) σ]

def pdf (n : ℕ) (k : Counts (j+1)) (u : Vec j) := Bernstein.dir n k (chart u)

theorem pdf_integrable (n : ℕ) (k : Counts (j+1)) : Integrable (pdf n k) (patchVol j) := by
  unfold patchVol patchSet
  rw [Sampling.chart_domain]
  exact Bernstein.integrableOn_dir n k 1

theorem pdf_nonneg (n : ℕ) (k : Counts (j+1)) : 0 ≤ᵐ[patchVol j] pdf n k := by
  filter_upwards [ae_patch j] with u hu
  have h : u ∈ Bernstein.openChart j 1 := by rw [← Sampling.chart_domain]; exact hu
  exact Bernstein.dir_nonneg h n k

theorem pdf_one {k : Counts (j+1)} (hk : k ∈ gridPoints (j+1) n) :
    ∫ u, pdf n k u ∂patchVol j = 1 := by
  unfold patchVol patchSet
  rw [Sampling.chart_domain]
  obtain ⟨hs,hp⟩ := Sampling.mem_gridPoints.mp hk
  exact Bernstein.integral_dir hp hs

def marked (e : Fin r ↪ Fin (j+1)) (f : Vec r → ℝ) (u : Vec j) := f (chart u ∘ e)

theorem marked_meas (e : Fin r ↪ Fin (j+1)) {f : Vec r → ℝ} (hf : Measurable f) :
    Measurable (marked e f) :=
  hf.comp (Measurable.of_eval (f := fun u => chart u ∘ e) fun i =>
    (measurable_pi_apply (e i)).comp (chart_continuous j).measurable)

theorem term_integrable (n : ℕ) (k : Counts (j+1)) (e : Fin r ↪ Fin (j+1))
    {f : Vec r → ℝ} (hf : Measurable f) (ht : TestAt θ f) :
    Integrable (fun u => pdf n k u * marked e f u) (patchVol j) := by
  refine (pdf_integrable n k).mono' (((pdf_integrable n k).1).mul
    (marked_meas e hf).aestronglyMeasurable) ?_
  filter_upwards [pdf_nonneg n k] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu]
  exact mul_le_of_le_one_right hu (ht.1 _)

def cost (n : ℕ) (k : Counts (j+1)) (e : Fin r ↪ Fin (j+1)) (f : Vec r → ℝ) : ℝ :=
  ∫ u, pdf n k u * marked e f u ∂patchVol j

def trimmed (b : ℝ) (j : ℕ) := chart ⁻¹' keep (j+1) b

theorem trimmed_meas (b : ℝ) (j : ℕ) : MeasurableSet (trimmed b j) :=
  (keep_meas _ _).preimage (chart_continuous j).measurable

def retained (b : ℝ) (n : ℕ) (k : Counts (j+1)) (e : Fin r ↪ Fin (j+1)) (f : Vec r → ℝ) : ℝ :=
  ∫ u, (trimmed b j).indicator (fun v => pdf n k v * marked e f v) u ∂patchVol j

end FixedLayers.Reconstruction
