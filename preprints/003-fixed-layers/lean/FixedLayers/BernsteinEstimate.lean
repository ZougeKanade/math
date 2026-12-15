module

public import FixedLayers.Posterior

/-! # Controlling the discarded part of a Dirichlet reconstruction -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter
open scoped Topology
namespace FixedLayers.Reconstruction

variable {j d n K r : ℕ} {b η C θ δ : ℝ} {k : Counts (j+1)} {l : Counts (d+1)}
  {f : Vec r → ℝ} {z : GridWeights}

theorem cost_abs (hk : k ∈ gridPoints (j+1) n) (e : Fin r ↪ Fin (j+1))
    (ht : TestAt θ f) : |cost n k e f| ≤ 1 := by
  rw [cost, ← Real.norm_eq_abs, ← pdf_one hk]
  refine norm_integral_le_of_norm_le (pdf_integrable n k) ?_
  filter_upwards [pdf_nonneg n k] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu]
  exact mul_le_of_le_one_right hu (ht.1 _)

theorem cost_eq (hn : 0 < n) (hk : k ∈ gridPoints (j+1) n) (hl : l ∈ gridPoints (d+1) n)
    (e : Fin r ↪ Fin (j+1)) (a : Fin r ↪ Fin (d+1))
    (he : point n k ∘ e = point n l ∘ a) (hf : Measurable f) :
    cost n k e f = cost n l a f := by
  obtain ⟨hs,hp⟩ := Sampling.mem_gridPoints.mp hk
  obtain ⟨hs',hp'⟩ := Sampling.mem_gridPoints.mp hl
  unfold cost patchVol patchSet
  rw [Sampling.chart_domain, Sampling.chart_domain]
  refine Bernstein.dir_marked_law e a hp hp' hs hs' ?_ f hf
  intro i
  have h : (k (e i) : ℝ) / n = (l (a i) : ℝ) / n := congrFun he i
  exact_mod_cast (div_left_inj₀ (by positivity : (n : ℝ) ≠ 0)).mp h

/-- The grid tests need no measurability. A realized tuple carries its unique
posterior cost; use zero elsewhere and at the excluded boundary. -/
def realized (n : ℕ) (θ : ℝ) (f : Vec r → ℝ) (x : Vec r) (v : ℝ) : Prop :=
  (∑ i, x i) < θ ∧ ∃ (d : ℕ) (l : Counts (d+1)) (a : Fin r ↪ Fin (d+1)),
    l ∈ gridPoints (d+1) n ∧ point n l ∘ a = x ∧ cost n l a f = v

open Classical in
def pull (n : ℕ) (θ : ℝ) (f : Vec r → ℝ) (x : Vec r) : ℝ :=
  if h : ∃ v, realized n θ f x v then h.choose else 0

theorem pull_test (n : ℕ) (θ : ℝ) (ht : TestAt δ f) :
    TestAt θ (pull n θ f) := by
  constructor
  · intro x
    unfold pull
    split
    · rename_i h
      obtain ⟨_,d,l,a,hl,_,he⟩ := h.choose_spec
      rw [← he]
      exact cost_abs hl a ht
    · simp
  · intro x hx
    unfold pull
    exact dite_eq_right fun ⟨_,h,_⟩ => hx.not_gt h

theorem pull_eq (hn : 0 < n) (hk : k ∈ gridPoints (j+1) n)
    (e : Fin r ↪ Fin (j+1)) (hf : Measurable f) (h : ∑ i, point n k (e i) < θ) :
    pull n θ f (point n k ∘ e) = cost n k e f := by
  have hex : ∃ v, realized n θ f (point n k ∘ e) v :=
    ⟨_, h, j, k, e, hk, rfl, rfl⟩
  unfold pull
  rw [dite_eq_left hex]
  obtain ⟨_,d,l,a,hl,he,hv⟩ := hex.choose_spec
  exact hv.symm.trans (cost_eq hn hl hk a e he hf)

def low (s : Finset (Fin (j+1))) (b : ℝ) : Set (Vec j) :=
  {u | ∑ i ∈ s, chart u i < b}

theorem low_meas (s : Finset (Fin (j+1))) (b : ℝ) : MeasurableSet (low s b) := by
  apply measurableSet_lt _ measurable_const
  exact Finset.measurable_fun_sum _ fun i _ =>
    (measurable_pi_apply i).comp (chart_continuous j).measurable

theorem low_tail (hk : k ∈ gridPoints (j+1) n) (s : Finset (Fin (j+1)))
    (hb : 0 ≤ b) (hδ : 0 < δ) (hsep : b + δ ≤ 1) (hn : 4 ≤ (n : ℝ) * δ)
    (hhigh : b + δ ≤ ∑ i ∈ s, point n k i) :
    (∫ u, (low s b).indicator (pdf n k) u ∂patchVol j) ≤ Real.exp (-(δ^2/8) * n) := by
  obtain ⟨hs,hp⟩ := Sampling.mem_gridPoints.mp hk
  unfold patchVol patchSet
  rw [Sampling.chart_domain]
  refine Bernstein.dir_lower_tail hp hs s hb hδ hsep hn ?_
  have hn' : 0 < (n : ℝ) := pos_of_mul_pos_left (by linarith : 0 < (n : ℝ) * δ) hδ.le
  unfold point at hhigh
  rw [← sum_div, le_div_iff₀ hn'] at hhigh
  rwa [mul_comm]

theorem cost_pull_le (hn : 0 < n) (hk : k ∈ gridPoints (j+1) n)
    (e : Fin r ↪ Fin (j+1)) (hf : Measurable f) (ht : TestAt (θ-δ) f)
    (hθ : θ ≤ 1) (hδ : 0 < δ) (hd : δ ≤ θ) (hnδ : 4 ≤ (n : ℝ) * δ) :
    |cost n k e f - pull n θ f (point n k ∘ e)| ≤ Real.exp (-(δ^2/8) * n) := by
  by_cases h : ∑ i, point n k (e i) < θ
  · rw [pull_eq hn hk e hf h, sub_self, abs_zero]
    exact (Real.exp_pos _).le
  have hh := le_of_not_gt h
  rw [(pull_test n θ ht).2 (point n k ∘ e) hh, sub_zero, cost, ← Real.norm_eq_abs]
  let s := univ.map e
  refine le_trans ?_ (low_tail hk s (sub_nonneg.mpr hd) hδ (by linarith) hnδ
    (by simpa [s] using hh))
  refine norm_integral_le_of_norm_le ((pdf_integrable n k).indicator (low_meas s (θ-δ))) ?_
  filter_upwards [pdf_nonneg n k] with u hu
  by_cases hmem : u ∈ low s (θ-δ)
  · rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul, abs_of_nonneg hu]
    exact mul_le_of_le_one_right hu (ht.1 _)
  · have hge : θ - δ ≤ ∑ i, (chart u ∘ e) i := by
      simpa [low,s] using hmem
    rw [Set.indicator_of_notMem hmem, marked, ht.2 _ hge, mul_zero, norm_zero]

theorem retained_cost_le (hk : k ∈ gridPoints (j+1) n)
    (e : Fin r ↪ Fin (j+1)) (hf : Measurable f) (ht : TestAt θ f)
    (hb : 0 ≤ b) (hδ : 0 < δ) (hsep : b + δ ≤ 1) (hnδ : 4 ≤ (n : ℝ) * δ)
    (hhigh : ∀ i, b + δ ≤ point n k i) :
    |retained b n k e f - cost n k e f| ≤
      (j+1 : ℝ) * Real.exp (-(δ^2/8) * n) := by
  let loss (i : Fin (j+1)) := (low {i} b).indicator (pdf n k)
  have hi (i : Fin (j+1)) : Integrable (loss i) (patchVol j) :=
    (pdf_integrable n k).indicator (low_meas _ _)
  have ht' := term_integrable n k e hf ht
  rw [retained, cost, ← integral_sub (ht'.indicator (trimmed_meas b j)) ht', ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ u, ∑ i, loss i u ∂patchVol j := by
      refine norm_integral_le_of_norm_le (integrable_finsetSum _ fun i _ => hi i) ?_
      filter_upwards [pdf_nonneg n k] with u hu
      have hpos (i : Fin (j+1)) : 0 ≤ loss i u := by
        unfold loss Set.indicator
        split <;> first | exact hu | exact le_rfl
      by_cases h : u ∈ trimmed b j
      · rw [Set.indicator_of_mem h, sub_self, norm_zero]
        exact sum_nonneg fun i _ => hpos i
      · change ¬ ∀ i, b ≤ chart u i at h
        obtain ⟨i,hi'⟩ := not_forall.mp h
        have hmem : u ∈ low {i} b := by simpa [low] using hi'
        refine le_trans ?_ (single_le_sum (f := fun a => loss a u) (fun a _ => hpos a) (mem_univ i))
        unfold loss
        rw [Set.indicator_of_notMem (show u ∉ trimmed b j from h),
          Set.indicator_of_mem hmem, zero_sub, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg hu]
        exact mul_le_of_le_one_right hu (ht.1 _)
    _ ≤ ∑ _ : Fin (j+1), Real.exp (-(δ^2/8) * n) := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      refine sum_le_sum fun i _ => low_tail hk {i} hb hδ hsep hnδ ?_
      simpa using hhigh i
    _ = _ := by simp

/-- Expand a reconstructed row into retained posterior costs. -/
theorem post_row (hn : 0 < n) (hf : Measurable f) (ht : TestAt θ f) :
    continuousRow K (post n z b) f =
      ∑ j ∈ range K, ∑ k ∈ gridPoints (j+1) n,
        z (j+1) k * ∑ e : Fin r ↪ Fin (j+1), retained b n k e f := by
  unfold continuousRow
  refine sum_congr rfl fun j _ => ?_
  let H (k : Counts (j+1)) (e : Fin r ↪ Fin (j+1)) :=
    (trimmed b j).indicator (fun u => pdf n k u * marked e f u)
  have hi k e : Integrable (H k e) (patchVol j) :=
    (term_integrable n k e hf ht).indicator (trimmed_meas b j)
  calc
    _ = ∫ u, ∑ k ∈ gridPoints (j+1) n,
        z (j+1) k * ∑ e, H k e u ∂patchVol j := by
      apply integral_congr_ae
      filter_upwards [ae_patch j] with u hu
      by_cases h : chart u ∈ keep (j+1) b
      · have h' : u ∈ trimmed b j := h
        simp only [post, Set.indicator_of_mem h, full_eq hn hu, H, Set.indicator_of_mem h',
          pdf, marked, projects, ← mul_sum, sum_mul, mul_assoc]
      · have h' : u ∉ trimmed b j := h
        simp [post, Set.indicator_of_notMem h, H, Set.indicator_of_notMem h']
    _ = _ := by
      rw [integral_finsetSum _ (fun k _ =>
        (integrable_finsetSum _ (fun e _ => hi k e)).const_mul (z (j+1) k))]
      refine sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, integral_finsetSum _ (fun e _ => hi k e)]
      rfl

theorem grid_card (m n : ℕ) : (gridPoints m n).card ≤ n^m := by
  unfold gridPoints
  exact (card_filter_le _ _).trans (by simp [Fintype.card_piFinset])

theorem weight_le (hn : 0 < n) (hC : 0 < C) {ε : ℝ}
    (hz : GridData K n η C θ ε z) (hj : j < K)
    (hk : k ∈ gridPoints (j+1) n) : |z (j+1) k| ≤ (1+C)*n := by
  have hw := (hz.2.1 (j+1) (by omega) (by omega) k hk).1
  have hp := Sampling.gridMass_pos hn hk
  have hd : 1 ≤ ((j+1).factorial : ℝ) * ∏ i, (k i : ℝ) := by
    apply one_le_mul_of_one_le_of_one_le
    · exact_mod_cast Nat.factorial_pos (j+1)
    · apply one_le_prod₀
      intro i _
      exact_mod_cast (Sampling.mem_gridPoints.mp hk).2 i
  have hle : gridMass n k ≤ n := div_le_self (by positivity) hd
  have h₁ := mul_nonneg hC.le (Nat.cast_nonneg (α := ℝ) n)
  have h₂ := mul_le_mul_of_nonneg_left hle hC.le
  rw [abs_le]
  constructor <;> linarith [hw.1, hw.2, Nat.cast_nonneg (α := ℝ) n]

/-- The error is uniform in the test. Its polynomial prefactor deliberately
uses the crude counts bound and requires no limiting lattice asymptotic. -/
def lossBound (K r n : ℕ) (C δ : ℝ) : ℝ :=
  ∑ j ∈ range K, (n : ℝ)^(j+1) *
    ((1+C)*n * (Fintype.card (Fin r ↪ Fin (j+1)) *
      ((j+2 : ℝ) * Real.exp (-(δ^2/8) * n))))

theorem row_gap (hn : 0 < n) (hC : 0 < C) {ε : ℝ}
    (hz : GridData K n η C θ ε z) (hf : Measurable f) (ht : TestAt (θ-δ) f)
    (hθ : θ ≤ 1) (hb : 0 ≤ b) (hδ : 0 < δ) (hd : δ ≤ θ)
    (hsep : b + δ ≤ 1) (hη : b + δ ≤ η) (hnδ : 4 ≤ (n : ℝ) * δ) :
    |continuousRow K (post n z b) f - gridRow K n z (pull n θ f)| ≤ lossBound K r n C δ := by
  rw [post_row hn hf ht, gridRow, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [← sum_sub_distrib]
  let E := Real.exp (-(δ^2/8) * n)
  let P := (Fintype.card (Fin r ↪ Fin (j+1)) : ℝ) * ((j+2 : ℝ) * E)
  have hP : 0 ≤ P := by unfold P E; positivity
  calc
    _ ≤ ∑ _k ∈ gridPoints (j+1) n, ((1+C)*n * P) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
      by_cases h : z (j+1) k = 0
      · rw [h, zero_mul, zero_mul, sub_self, abs_zero]; positivity
      have hhigh (i) : b + δ ≤ point n k i := by
        refine hη.trans (le_of_not_gt fun hi => h ?_)
        exact (hz.2.1 _ (by omega) (mem_range.mp hj) k hk).2.1 ⟨i, hi⟩
      rw [← mul_sub, abs_mul]
      refine mul_le_mul (weight_le hn hC hz (mem_range.mp hj) hk) ?_ (abs_nonneg _) (by positivity)
      rw [projects, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hterm (e : Fin r ↪ Fin (j+1)) :
          |retained b n k e f - pull n θ f (point n k ∘ e)| ≤ (j+2 : ℝ) * E := by
        have h₁ := retained_cost_le hk e hf ht hb hδ hsep hnδ hhigh
        have h₂ := cost_pull_le hn hk e hf ht hθ hδ hd hnδ
        exact (abs_sub_le _ (cost n k e f) _).trans (by unfold E; linarith)
      exact (sum_le_sum (fun e _ => hterm e)).trans (by simp [P])
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast grid_card (j+1) n)
        (by positivity : 0 ≤ (1+C)*(n : ℝ)*P)

theorem damped_pow (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (n : ℝ)^m * Real.exp (-a * n)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha)).const_mul (a^m)⁻¹
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, mul_pow, neg_mul]
  field_simp

theorem loss_limit (K r : ℕ) (C : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => lossBound K r n C δ + 1/(n : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 1/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [← add_zero (0 : ℝ)]
  refine Tendsto.add ?_ ht
  have he : (0 : ℝ) = ∑ _j ∈ range K, (0 : ℝ) := by simp
  rw [he]
  unfold lossBound
  refine tendsto_finsetSum _ fun j _ => ?_
  have h := (damped_pow (j+2) (by positivity : 0 < δ^2/8)).const_mul
    ((1+C) * Fintype.card (Fin r ↪ Fin (j+1)) * (j+2 : ℝ))
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  ring

end FixedLayers.Reconstruction
