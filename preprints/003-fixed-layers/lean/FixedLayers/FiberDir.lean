module

public import FixedLayers.FiberDirTail

/-! # Pointwise integration of a Dirichlet mixture on every open fiber

We work in the omitted-coordinate chart, including zero free dimensions.
There are no exceptional marked points in these identities. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory
namespace FixedLayers.FiberDir
open Reconstruction

variable {r j n : ℕ} {y : Vec r} {u : Vec j} {b η : ℝ}
  {k : Counts (r+(j+1))} {z : GridWeights}

theorem fiber_eq (y : Vec r) (j : ℕ) :
    fiberSet (j := j) y = Bernstein.openChart j (1 - ∑ i, y i) := by
  ext u
  simp only [fiberSet, freePoint, Bernstein.openChart, Set.mem_ofPred_eq, Fin.forall_fin_succ,
    Fin.cons_zero, Fin.cons_succ, sub_pos]
  exact and_comm

theorem fiber_meas (y : Vec r) (j : ℕ) : MeasurableSet (fiberSet (j := j) y) := by
  rw [fiber_eq]
  exact Bernstein.openChart_measurable _ _

theorem fiber_coords (hy : ∀ i, 0 < y i) (hu : u ∈ fiberSet y) :
    Fin.append y (freePoint y u) ∈ simplex (r+(j+1)) := by
  constructor
  · rw [Fin.forall_fin_add]
    exact ⟨fun i => by simpa using hy i, fun i => by simpa using (show ∀ a, 0 < freePoint y u a from hu) i⟩
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    exact (congrArg ((∑ i, y i) + ·) (Bernstein.sum_fill (1 - ∑ i, y i) u)).trans (by ring)

theorem fiber_cont (y : Vec r) (j : ℕ) :
    Continuous (fun u : Vec j => Fin.append y (freePoint y u)) := by
  apply continuous_pi
  rw [Fin.forall_fin_add]
  constructor
  · intro i
    simp only [Fin.append_left]
    exact continuous_const
  · intro i
    simp only [Fin.append_right]
    exact (continuous_apply i).comp (Bernstein.continuous_fill (1 - ∑ i, y i))

theorem free_density (hy : ∀ i, 0 < y i) (hu : u ∈ fiberSet y) :
    density (freePoint y u) = pref r j y * density (Fin.append y (freePoint y u)) := by
  have hp : 0 < ∏ i, y i := prod_pos fun i _ => hy i
  have hq : 0 < ∏ i, freePoint y u i := prod_pos fun i _ => hu i
  unfold density pref
  rw [Fin.prod_univ_add (fun i => Fin.append y (freePoint y u) i)]
  simp only [Fin.append_left, Fin.append_right]
  field_simp

/-- Split a density into the marked factors and a scaled free density. -/
theorem split_dir (n : ℕ) (k : Counts (r+(j+1))) (y : Vec r) (u : Vec j) :
    Bernstein.dir n k (Fin.append y (freePoint y u)) =
      let q := k ∘ Fin.castAdd (j+1)
      let l := k ∘ Fin.natAdd r
      let N := ∑ i, l i
      (((n-1).factorial : ℝ) /
        (((N-1).factorial : ℝ) * ∏ i, ((q i - 1).factorial : ℝ)) *
        (∏ i, y i ^ (q i - 1))) * Bernstein.dir N l (freePoint y u) := by
  simp only [Bernstein.dir, Function.comp_apply]
  rw [Fin.prod_univ_add (fun i => ((k i - 1).factorial : ℝ)),
    Fin.prod_univ_add (fun i => Fin.append y (freePoint y u) i ^ (k i - 1))]
  simp only [Fin.append_left, Fin.append_right]
  field_simp

theorem fiber_integrable (n : ℕ) (k : Counts (r+(j+1))) (y : Vec r) :
    IntegrableOn (fun u => Bernstein.dir n k (Fin.append y (freePoint y u))) (fiberSet y) volume := by
  rw [fiber_eq]
  exact Bernstein.integrableOn_openChart
    ((Bernstein.continuous_dir n k).comp (fiber_cont y j)) _

theorem retained_integrable (b : ℝ) (n : ℕ) (k : Counts (r+(j+1))) (y : Vec r) :
    IntegrableOn (fun u => (keep _ b).indicator (Bernstein.dir n k)
      (Fin.append y (freePoint y u))) (fiberSet y) volume := by

  have hi := (fiber_integrable n k y).indicator
    ((keep_meas _ b).preimage (fiber_cont y j).measurable)
  refine IntegrableOn.congr_fun hi (fun u _ => ?_) (fiber_meas y j)
  by_cases h : Fin.append y (freePoint y u) ∈ keep _ b
  · have h' : u ∈ (fun v : Vec j => Fin.append y (freePoint y v)) ⁻¹' keep _ b := h
    rw [Set.indicator_of_mem h', Set.indicator_of_mem h]
  · have h' : u ∉ (fun v : Vec j => Fin.append y (freePoint y v)) ⁻¹' keep _ b := h
    rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]

theorem integral_fiber (hk : k ∈ gridPoints (r+(j+1)) n) (hs : ∑ i, y i < 1) :
    (∫ u in fiberSet y, Bernstein.dir n k (Fin.append y (freePoint y u))) =
      markPdf n (k ∘ Fin.castAdd (j+1)) y := by
  let q := k ∘ Fin.castAdd (j+1)
  let l := k ∘ Fin.natAdd r
  let N := ∑ i, l i
  obtain ⟨ht,hp⟩ := Sampling.mem_gridPoints.mp hk
  have hn : (∑ i, q i) + N = n := (Fin.sum_univ_add k).symm.trans ht
  have he : n - (∑ i, q i) = N := by omega
  rw [fiber_eq]
  simp only [split_dir]
  rw [integral_const_mul]
  have hv : (∫ u in Bernstein.openChart j (1 - ∑ i, y i),
      Bernstein.dir N l (freePoint y u)) = (1 - ∑ i, y i) ^ (N - 1) :=
    Bernstein.integral_dir_scaled (fun i => hp _) rfl (sub_pos.mpr hs)
  change _ * (∫ u in Bernstein.openChart j (1 - ∑ i, y i),
    Bernstein.dir N l (freePoint y u)) = markPdf n q y
  rw [hv, markPdf, he, Bernstein.dir]
  simp only [Fin.prod_univ_succ, chart, Fin.cons_zero, Fin.cons_succ]
  ring

private theorem fiber_mix (hy : ∀ i, 0 < y i)
    (g : Factors) (D : Counts (r+(j+1)) → Vec (r+(j+1)) → ℝ)
    (hi : ∀ k, IntegrableOn (fun u => D k (Fin.append y (freePoint y u))) (fiberSet y) volume)
    (he : ∀ x ∈ simplex (r+(j+1)), g _ x * density x =
      ∑ k ∈ gridPoints (r+(j+1)) n, z _ k * D k x) :
    fiberTerm g y j = pref r j y * ∑ k ∈ gridPoints (r+(j+1)) n, z _ k *
      ∫ u in fiberSet y, D k (Fin.append y (freePoint y u)) := by
  unfold fiberTerm
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun k _ => (hi k).const_mul (z _ k)), ← integral_const_mul]
  refine setIntegral_congr_fun (fiber_meas y j) fun u hu => ?_
  rw [free_density hy hu, ← he _ (fiber_coords hy hu)]
  ring

theorem fiber_full (hn : 0 < n) (hy : ∀ i, 0 < y i) (hs : ∑ i, y i < 1) :
    fiberTerm (full n z) y j = pref r j y *
      ∑ k ∈ gridPoints (r+(j+1)) n, z _ k * markPdf n (k ∘ Fin.castAdd (j+1)) y := by
  rw [fiber_mix (z := z) hy _ (Bernstein.dir n) (fun k => fiber_integrable n k y)
    (fun _ hx => full_eq hn hx)]
  congr 1
  exact sum_congr rfl fun k hk => congrArg _ (integral_fiber hk hs)

theorem fiber_post (hn : 0 < n) (hy : ∀ i, 0 < y i) (_hs : ∑ i, y i < 1) :
    fiberTerm (post n z b) y j = pref r j y *
      ∑ k ∈ gridPoints (r+(j+1)) n, z _ k * retainedPdf b n k y := by
  refine fiber_mix (z := z) hy _ (fun k => (keep _ b).indicator (Bernstein.dir n k))
    (fun k => retained_integrable b n k y) ?_
  intro x hx
  by_cases h : x ∈ keep (r+(j+1)) b
  · simpa only [post, Set.indicator_of_mem h] using (full_eq (z := z) hn hx)
  · simp [post, Set.indicator_of_notMem h]

private theorem fiber_const_le (hy : ∀ i, 0 < y i) (hs : ∑ i, y i < 1) (j : ℕ) :
    (∫ _u in fiberSet (j := j) y, (1 : ℝ)) ≤ 1 := by
  have ht := sub_pos.mpr hs
  have hu : 1 - ∑ i, y i ≤ 1 := sub_le_self _ (sum_nonneg fun i _ => (hy i).le)
  have he := Bernstein.integral_monoChart (1 - ∑ i, y i) ht 0 (fun _ : Fin j => 0)
  have hfac : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hpow := pow_le_one₀ ht.le hu (n := j)
  rw [fiber_eq]
  have h1 : (∫ _u in Bernstein.openChart j (1 - ∑ i, y i), (1 : ℝ)) =
      (1 - ∑ i, y i)^j * (1 / (j.factorial : ℝ)) := by
    simpa [Bernstein.monoChart] using he
  rw [h1]
  exact (mul_le_of_le_one_left (by positivity : 0 ≤ 1 / (j.factorial : ℝ)) hpow).trans
    (div_le_self zero_le_one hfac)

/-- The pointwise loss on a fiber comes from some coordinate below η/2.
That coordinate may be marked. The density is exponentially small there. -/
theorem retained_gap (hη : 0 < η) (hη1 : η ≤ 1)
    (hn : 4*(r+(j+1) : ℝ) ≤ (n : ℝ)*η)
    (hk : k ∈ gridPoints (r+(j+1)) n) (hh : ∀ i, η ≤ point n k i)
    (hy : ∀ i, 0 < y i) (hs : ∑ i, y i < 1) :
    |retainedPdf (η/2) n k y - markPdf n (k ∘ Fin.castAdd (j+1)) y| ≤
      (n : ℝ)^(r+(j+1)) * Real.exp (-(η^2/128)*n) := by
  let E := (n : ℝ)^(r+(j+1)) * Real.exp (-(η^2/128)*n)
  have hE : 0 ≤ E := by unfold E; positivity
  have hn' : 0 < (n : ℝ) := pos_of_mul_pos_left (by linarith) hη.le
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 0 < n by exact_mod_cast hn')
  have hi := retained_integrable (η/2) n k y
  have hf := fiber_integrable n k y
  have hc : IntegrableOn (fun _ => E * (1 : ℝ)) (fiberSet (j := j) y) volume := by
    rw [fiber_eq]
    exact Bernstein.integrableOn_openChart continuous_const _
  rw [retainedPdf, ← integral_fiber hk hs, ← integral_sub hi hf, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hc ?_).trans ?_
  · filter_upwards [ae_restrict_mem (fiber_meas y j)] with u hu
    let x := Fin.append y (freePoint y u)
    have hx : x ∈ simplex _ := fiber_coords hy hu
    have hx0 := fun i => (hx.1 i).le
    by_cases h : x ∈ keep _ (η/2)
    · change ‖(keep _ (η/2)).indicator (Bernstein.dir n k) x - Bernstein.dir n k x‖ ≤ E * 1
      rw [Set.indicator_of_mem h, sub_self, norm_zero, mul_one]
      exact hE
    · change ‖(keep _ (η/2)).indicator (Bernstein.dir n k) x - Bernstein.dir n k x‖ ≤ E * 1
      rw [Set.indicator_of_notMem h, zero_sub, norm_neg, Real.norm_eq_abs,
        abs_of_nonneg (dir_nonneg hx0 _ _), mul_one]
      obtain ⟨i,hi'⟩ := not_forall.mp (show ¬ ∀ i, η/2 ≤ x i from h)
      have hgap : (n : ℝ)*(x i + η/2) ≤ k i := by
        have hq := (le_div_iff₀ hn').mp (hh i)
        nlinarith [lt_of_not_ge hi']
      obtain ⟨ht,hp⟩ := Sampling.mem_gridPoints.mp hk
      have hd := dir_tail (m := r+j) hp ht hx0 hx.2 {i} (half_pos hη)
        (by linarith) (by push_cast; linarith) (by simpa using hgap)
      rw [show (η/2)^2/32 = η^2/128 by ring] at hd
      exact hd.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hn1 (by omega : r+j ≤ r+(j+1))) (Real.exp_pos _).le)
  · rw [integral_const_mul]
    exact mul_le_of_le_one_right hE (fiber_const_le hy hs j)

end FixedLayers.FiberDir
