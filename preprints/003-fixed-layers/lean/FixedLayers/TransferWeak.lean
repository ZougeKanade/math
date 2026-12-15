module

public import FixedLayers.Necessity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A prime-pair obstruction without an exceptional-set theorem for Goldbach

The ordinary source weights may vary independently at every target. For a
level above the continuous cutoff and a fixed weight bound, a positive share
of the ordered prime pairs in a fixed product window must land at targets
where even the interval rows have a fixed positive loss on the Y/log²Y scale.

The subsequence argument adapts the fixed-layer project's Empirical and
Necessary modules. We keep their finite estimates, replacing the hypothesis
of typical weights by vanishing lost pair mass along just one sequence.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Topology Classical
namespace FixedLayers.Weak
open Exclusion Empirical Sampling

variable {K r j n : ℕ} {θ η α β C h a δ Y : ℝ}

def bad (K : ℕ) (θ C δ Y : ℝ) : Finset ℕ :=
  (targets Y).filter fun N => ¬ ∃ w, Admissible K N C w ∧
    RowsAt N (level N θ) 1 w (δ * Y / Real.log Y ^ 2)

/-- Each term counts the ordered pairs at a single target once. -/
def dropped (Y : ℝ) (E : Finset ℕ) : ℝ :=
  ∑ N ∈ E, ∑ p ∈ sources Y, if p < N ∧ (N-p).Prime ∧ inWindow Y (N-p)
    then (1 : ℝ) else 0

theorem dropped_nonneg (Y : ℝ) (E : Finset ℕ) : 0 ≤ dropped Y E :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

theorem dropped_le (Y : ℝ) (E : Finset ℕ) :
    dropped Y E ≤ E.card * ((sources Y).card : ℝ) := by
  have h (N p : ℕ) : (if p < N ∧ (N-p).Prime ∧ inWindow Y (N-p)
      then (1 : ℝ) else 0) ≤ 1 := by split <;> norm_num
  simpa [dropped] using (sum_le_sum (s := E) (fun N _ =>
    sum_le_sum (s := sources Y) (fun p _ => h N p)))

def primeIndicator (m : ℕ) : ℝ := if m.Prime then 1 else 0

theorem missing {E : Finset ℕ} (hY : 4 ≤ Y)
    (hs : ∀ m, inWindow Y m → 2 < (m : ℝ)^η) :
    |((sources Y).card : ℝ) * (∑ m ∈ complements K Y η, primeIndicator m) -
      referenceMass K Y η E primeIndicator| ≤ dropped Y E := by
  rw [← full_reference hY hs, ← sum_inter_add_sum_sdiff (targets Y) E, referenceMass,
      add_sub_cancel_right]
  apply (abs_sum_le_sum_abs _ _).trans
  let f (N p : ℕ) : ℝ := if p < N ∧ (N-p).Prime ∧ inWindow Y (N-p) then 1 else 0
  have hn (N p) : 0 ≤ f N p := by unfold f; split <;> norm_num
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f := fun N => ∑ p ∈ sources Y, f N p) (show targets Y ∩ E ⊆ E from inter_subset_right)
    (fun N _ _ => sum_nonneg fun p _ => hn N p))
  refine sum_le_sum fun N hN => ?_
  have ht := mem_filter.mp (mem_inter.mp hN).1
  have hp (p) (h : p ∈ atTarget K Y η N) : p < N :=
    mem_range.mp (mem_filter.mp h).1
  have hsub : atTarget K Y η N ⊆ sources Y := by
    intro p h
    obtain ⟨hpr,hw,_⟩ := (mem_atTarget_iff (hp p h)).mp h
    exact mem_filter.mpr ⟨mem_range.mpr ((hp p h).trans (mem_range.mp ht.1)),hpr,hw⟩
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hn N p))
  refine sum_le_sum fun p h => ?_
  have hm : inWindow Y (N-p) := ((mem_atTarget_iff (hp p h)).mp h).2.2.2.1
  by_cases hpr : (N-p).Prime <;> simp [f,primeIndicator,hpr,hp p h,hm]

structure Samples (K : ℕ) (θ C : ℝ) where
  y : ℕ → ℝ
  e : ℕ → ℝ
  E : ℕ → Finset ℕ
  w : ℕ → ℕ → ℕ → ℝ
  large : Tendsto y atTop atTop
  small : Tendsto e atTop (𝓝 0)
  pos : ∀ i, 0 < e i
  lost : ∀ i, (Real.log (y i)^2 / (y i)^2) * dropped (y i) (E i) ≤ e i
  good : ∀ i, ∀ N ∈ targets (y i) \ E i,
    Admissible K N C (w i N) ∧ RowsAt N (level N θ) 1 (w i N) (e i * y i / Real.log (y i)^2)

theorem Samples.first (v : Samples K θ C) (o : Exclusion.Ordering) (n : ℕ) (hη : 0 < η)
    (ref : ProductWindow K η) :
    Tendsto (fun i => scale (v.y i) * signedMass K (v.y i) η (v.E i) (v.w i)
      (symmetricTest o (fun _ : Fin 1 => n))) atTop (𝓝 (-1)) := by
  have hl : Tendsto (fun i => (Real.log (v.y i)^2 / (v.y i)^2) *
      (((sources (v.y i)).card : ℝ) * (∑ m ∈ complements K (v.y i) η, primeIndicator m) -
        referenceMass K (v.y i) η (v.E i) primeIndicator)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ v.small
    filter_upwards [v.large.eventually (eventually_ge_atTop (4 : ℝ)),
      v.large.eventually (eventually_pair_size hη)] with i hy hs
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.log (v.y i)^2 / (v.y i)^2)]
    exact (mul_le_mul_of_nonneg_left (missing (K := K) (E := v.E i) hy hs)
      (by positivity : 0 ≤ Real.log (v.y i)^2 / (v.y i)^2)).trans (v.lost i)
  have ho : Tendsto (fun i => (Real.log (v.y i)^2 / (v.y i)^2) *
      ((sources (v.y i)).card : ℝ) *
      (∑ m ∈ complements K (v.y i) η, primeIndicator m)) atTop (𝓝 (1/100)) := by
    refine ((ref.one n o).comp v.large).congr' (Eventually.of_forall fun i => ?_)
    simp only [Function.comp_apply]
    congr 1
    exact sum_congr rfl fun _ hm => symmetricTest_one o n (mem_filter.mp hm).2
  have ht := (hl.sub ho).const_mul (100 : ℝ)
  rw [show (100 : ℝ) * (0 - 1/100) = -1 by norm_num] at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  have he : signedMass K (v.y i) η (v.E i) (v.w i)
      (symmetricTest o (fun _ : Fin 1 => n)) =
      -referenceMass K (v.y i) η (v.E i) primeIndicator := by
    rw [← signed_prime (w := v.w i) (C := C) (fun N hN => (v.good i N hN).1)
      (F := primeIndicator) (fun m hm => by simp [primeIndicator,hm])]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ hp =>
      congrArg (fun t => _ * t) (symmetricTest_one o n (pair_retained hp))
  dsimp only
  rw [he]
  unfold scale
  ring


theorem Samples.mono_limit (v : Samples K θ C) (hη : 0 < η) (hθ : 0 ≤ θ)
    (hgap : α + K*η ≤ θ) (hc : 0 ≤ C)
    (o : Exclusion.Ordering) (k : Counts r) (l : ℕ) :
    Tendsto (fun i => (Real.log (v.y i)^2 / (v.y i)^2) *
      signedMass K (v.y i) η (v.E i) (v.w i) (fun m =>
        projects (visibleMono α k l) (orderedCoord m (o m)))) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => (3 * (K : ℝ)^r) * v.e i +
      (6 * ((C+1)*(K : ℝ)^r)) / Real.log (v.y i)^2) atTop (𝓝 0) := by
    have h₁ := v.small.const_mul (3 * (K : ℝ)^r)
    have h₂ : Tendsto (fun i => (6 * ((C+1)*(K : ℝ)^r)) / Real.log (v.y i)^2)
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
        (Real.tendsto_log_atTop.comp v.large))
    simpa using h₁.add h₂
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ ht
  filter_upwards [v.large.eventually (eventually_ge_atTop (1 : ℝ)),
    v.large.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    v.large.eventually (eventually_cutoff hη)] with i hy hx hs
  have hy' : 0 < v.y i := by linarith
  have hx' : 0 < Real.log (v.y i) := by linarith
  have he := v.pos i
  let M := (K : ℝ)^r * (v.e i * v.y i / Real.log (v.y i)^2) +
    (2 * v.y i / Real.log (v.y i)^4)*((C+1)*(K : ℝ)^r)
  have hM : 0 ≤ M := by unfold M; positivity
  have hp : 0 < ⌈Real.log (v.y i)^4⌉₊ := Nat.ceil_pos.mpr (by positivity)
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.log (v.y i)^2 / (v.y i)^2),
    signed_projects_eq]
  calc
    _ ≤ (Real.log (v.y i)^2 / (v.y i)^2) * (3 * v.y i * M) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right (target_card_le hy (v.E i)) hM)
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun N hN => ?_
      obtain ⟨ha,hr⟩ := v.good i N hN
      apply (abs_empirical_visibleMono_le o hη.le hθ hgap hc ha le_rfl hr hp
        (fun m hm _ => hs N m hm) k l).trans
      have hn : (N : ℝ) ≤ 2 * v.y i :=
        (mem_filter.mp (Finset.mem_sdiff.mp hN).1).2.2.2.le
      have hdiv : (N : ℝ) / (⌈Real.log (v.y i)^4⌉₊ : ℝ) ≤
          (2 * v.y i) / (Real.log (v.y i))^4 :=
        div_le_div₀ (by positivity) hn (by positivity) (Nat.le_ceil _)
      have h2 : (N : ℝ) / (⌈Real.log (v.y i)^4⌉₊ : ℝ) * ((C+1)*(K : ℝ)^r) ≤
          (2 * v.y i / (Real.log (v.y i))^4) * ((C+1)*(K : ℝ)^r) :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)
      have h1 : (K : ℝ)^r * (v.e i * v.y i / Real.log (v.y i)^2) ≤
          (K : ℝ)^r * (v.e i * v.y i / Real.log (v.y i)^2) := le_rfl
      simpa [M] using add_le_add h1 h2
    _ = _ := by unfold M; field_simp <;> ring

theorem Samples.moment_limit (v : Samples K θ C) (hη : 0 < η) (hθ : 0 ≤ θ)
    (hgap : α + K*η ≤ θ) (hc : 0 ≤ C)
    (o : Exclusion.Ordering) (k : Counts (r+1)) :
    Tendsto (fun i => moment o K (v.y i) η α (v.E i) (v.w i) k) atTop (𝓝 0) := by
  have hh := (v.mono_limit hη hθ hgap hc o (fun i => k i.succ) (k 0)).const_mul
    (100 * (Nat.multinomial univ k : ℝ))
  rw [mul_zero] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  simp only [moment, signed_bern_eq, scale]
  ring

theorem Samples.rows (v : Samples K θ C) (o : Exclusion.Ordering) {M : ℝ}
    (hη : 0 < η) (hθ : 0 ≤ θ) (hg : α + K*η ≤ θ)
    (hC : 0 ≤ C) (hh : 0 < h) (ha : 0 < a) (hgap : h + 2*a ≤ η)
    (hβ : 0 ≤ β) (hsep : β + 2*a ≤ α)
    (hmass : ∀ᶠ Y : ℝ in atTop, (Real.log Y ^ 2 / Y^2) *
      ((sources Y).card : ℝ) * ((complements K Y η).card : ℝ) ≤ M) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ i : ℕ in atTop,
      ∀ r < K, ∀ f : Vec r → ℝ, TestAt β f →
        |gridRow K n (rawGrid o K n (v.y i) η h (v.E i) (v.w i)) f| ≤ 1/(2*n) := by
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ r ∈ range K,
      400*M*(C+1)*Empirical.cost K r*Real.exp (-(a^2)*n) ≤ 1/(n : ℝ) := by
    apply (eventually_all_finset _).mpr
    intro r _
    filter_upwards [eventually_absorb (400*M*(C+1)*Empirical.cost K r) ha,
      eventually_inverse (show 0 < a^2/2 by positivity)] with n h₁ h₂
    exact h₁.trans h₂
  filter_upwards [hsmall, eventually_gt_atTop (0 : ℕ)] with n hn hp
  have hn' : 0 < (n : ℝ) := by positivity
  have ht : ∀ᶠ i : ℕ in atTop, ∀ r ∈ range K,
      (∑ k ∈ allCounts (r+1) n, |moment o K (v.y i) η α (v.E i) (v.w i) k|) ≤ 1/(4*n) := by
    apply (eventually_all_finset _).mpr
    intro r _
    have hl : Tendsto (fun i => ∑ k ∈ allCounts (r+1) n,
        |moment o K (v.y i) η α (v.E i) (v.w i) k|) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (allCounts (r+1) n)
        (fun k _ => (v.moment_limit hη hθ hg hC o k).abs)
    exact hl.eventually_le_const (by positivity)
  filter_upwards [v.large.eventually hmass, ht, v.large.eventually (eventually_ge_atTop (4 : ℝ)),
    v.large.eventually (eventually_pair_size hη)] with i hM ht hY hs
  intro r hr f hf
  have hd := raw_bound o hp hY hs hC
    (E := v.E i) (w := v.w i) (fun N hN => (v.good i N hN).1)
    hh ha hgap hβ hsep hf
  have hs' : scale (v.y i) * ((sources (v.y i)).card : ℝ) *
      ((complements K (v.y i) η).card : ℝ) ≤ 100*M := by
    unfold scale
    linarith
  have hu := mul_le_mul_of_nonneg_right hs'
    (mul_nonneg (mul_nonneg (by linarith : 0 ≤ C+1) (Empirical.cost_nonneg K r))
      (Real.exp_pos (-(a^2)*(n:ℝ))).le)
  refine hd.trans ((add_le_add hu (ht r (mem_range.mpr hr))).trans ?_)
  have he := hn r (mem_range.mpr hr)
  rw [show 1/(4*(n:ℝ)) = (1/(n:ℝ))/4 by field_simp,
      show 1/(2*(n:ℝ)) = (1/(n:ℝ))/2 by field_simp]
  linarith


theorem Samples.bounds (v : Samples K θ C) (o : Exclusion.Ordering) (hn : 0 < n) (hη : 0 < η)
    (hC : 0 < C) (hδ : 0 < δ) (hδ' : δ ≤ 1) (ref : ProductWindow K η)
    (hj : 1 ≤ j) (hjK : j ≤ K) {k : Counts j} (hk : k ∈ gridPoints j n) :
    ∀ᶠ i : ℕ in atTop,
      -(1+δ)*gridMass n k ≤ rawGrid o K n (v.y i) η h (v.E i) (v.w i) j k ∧
      rawGrid o K n (v.y i) η h (v.E i) (v.w i) j k ≤ (2*C)*gridMass n k := by
  have hp := Sampling.gridMass_pos hn hk
  filter_upwards [v.large.eventually (eventually_ge_atTop (4 : ℝ)), v.large.eventually (eventually_pair_size hη),
    v.large.eventually (ref.upper j hj hjK n k hk o (δ*gridMass n k/100) (by positivity))] with i hY hs hu
  have hsc : 0 ≤ scale (v.y i) := by unfold scale; positivity
  have hm := (positive_bound (K := K) (S := v.E i) (k := k) o hY hs).2
  have he : scale (v.y i) * referenceMass K (v.y i) η (v.E i) (symmetricTest o k) ≤
      (1+δ) * gridMass n k := by
    have h₁ := mul_le_mul_of_nonneg_left hm hsc
    unfold scale at h₁ ⊢
    linarith
  unfold rawGrid
  split
  · obtain ⟨hl,hv⟩ := signed_local_bounds (η := η) o k hC (S := v.E i) (v := v.w i)
      (fun N hN => (v.good i N hN).1)
    have ht := mul_le_mul_of_nonneg_left he hC.le
    have hh := mul_le_mul_of_nonneg_right hδ' (mul_nonneg hC.le hp.le)
    constructor <;> linarith [mul_le_mul_of_nonneg_left hl hsc, mul_le_mul_of_nonneg_left hv hsc]
  · exact ⟨mul_nonpos_of_nonpos_of_nonneg (by linarith) hp.le, by positivity⟩


theorem Samples.almost (v : Samples K θ C) (o : Exclusion.Ordering)
    (hη : 0 < η) (hθ : 0 ≤ θ) (hg : α + K*η ≤ θ) (hC : 0 < C)
    (hh : 0 < h) (hh' : h ≤ 1) (ha : 0 < a) (hgap : h+2*a ≤ η)
    (hβ : 0 ≤ β) (hsep : β+2*a ≤ α) (ref : ProductWindow K η) :
    ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ z, AlmostGrid K n h (2*C) β δ z := by
  obtain ⟨M,_,hM⟩ := ref.total
  filter_upwards [v.rows o hη hθ hg hC.le hh ha hgap hβ hsep hM,
    eventually_gt_atTop (0 : ℕ)] with n hr hn
  intro δ hd hd'
  have ht : ∀ᶠ i : ℕ in atTop, ∀ j ∈ Icc 1 K, ∀ k ∈ gridPoints j n,
      -(1+δ)*gridMass n k ≤ rawGrid o K n (v.y i) η h (v.E i) (v.w i) j k ∧
      rawGrid o K n (v.y i) η h (v.E i) (v.w i) j k ≤ (2*C)*gridMass n k := by
    apply (eventually_all_finset _).mpr
    intro j hj
    exact (eventually_all_finset _).mpr fun k hk => v.bounds o hn hη hC hd hd'
      ref (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hk
  have hl := ((v.first o n hη ref).add_const 1).abs
  rw [neg_add_cancel, abs_zero] at hl
  obtain ⟨i,hy,hy',hy''⟩ := (hr.and (ht.and (hl.eventually_le_const hd))).exists
  refine ⟨symmWeights (rawGrid o K n (v.y i) η h (v.E i) (v.w i)), ?_, ?_, ?_⟩
  · have hk : (fun _ : Fin 1 => n) ∈ kept 1 n h := by
      refine mem_filter.mpr ⟨mem_allCounts.mpr (by simp), fun i => ?_⟩
      simpa [point, hn.ne'] using hh'
    rw [symmWeights_single, rawGrid, ite_eq_left hk]
    exact hy''
  · intro m hm₁ hmK k hk
    refine ⟨symmWeights_bounds (fun σ => ?_), symm_raw_zero (E := fun _ => v.E i)
      (w := fun _ => v.w i) o (v.y i) k, symmWeights_perm _ _⟩
    rw [← perm_mass σ n k]
    exact hy' m (mem_Icc.mpr ⟨hm₁,hmK⟩) _ (perm_mem_grid σ hk)
  · intro r hr f hf
    rw [symmWeights_row]
    exact hy r hr f hf


theorem Samples.grid (v : Samples K θ C) (hK : 1 ≤ K) (hu : θ < 1) (hC : 0 < C)
    (hb : 0 < β) (hlt : β < θ) : Grid K β := by
  let α := (β+θ)/2
  have hα : β < α := by unfold α; linarith
  have hθ : α < θ := by unfold α; linarith
  let η := (θ-α)/(K+1)
  have hη : 0 < η := div_pos (sub_pos.mpr hθ) (by positivity)
  have he : (K+1 : ℝ)*η = θ-α := mul_div_cancel₀ _ (by positivity)
  have hk : 0 ≤ (K : ℝ)*η := mul_nonneg (by positivity) hη.le
  have he' : η ≤ 1 := by linarith [hu]
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hη
  let a := min ((η-q)/2) ((α-β)/2)
  have ha : 0 < a := lt_min (by linarith) (by linarith)
  have heq := v.almost defaultOrdering hη (by linarith : 0 ≤ θ)
    (show α+K*η ≤ θ by linarith) hC hq (hq'.le.trans he') ha
    (by linarith [show a ≤ (η-q)/2 from min_le_left _ _]) hb.le
    (by linarith [show a ≤ (α-β)/2 from min_le_right _ _])
    (product_window hK η hη he')
  obtain ⟨R,hR⟩ := exists_rat_gt (2*C)
  have hr : 0 < (R : ℝ) := lt_trans (by linarith) hR
  refine ⟨⟨hb, hlt.trans hu⟩, q, R, by exact_mod_cast hq, by exact_mod_cast hr,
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



/-- A positive fraction of the ordered prime pairs must be lost. -/
theorem pair_obstruction (hk : 0 < K) (hθ : cutoff (Continuum K) < θ)
    (hu : θ < 1) (hc : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ Y : ℝ in atTop,
      δ * Y^2 / Real.log Y^2 ≤ dropped Y (bad K θ C δ Y) := by
  by_contra h
  let e (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  have hp (i) : 0 < e i := by unfold e; positivity
  have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs (i : ℕ) : ∃ Y : ℝ, max 2 (i : ℝ) ≤ Y ∧
      dropped Y (bad K θ C (e i) Y) < e i * Y^2 / Real.log Y^2 := by
    by_contra hf
    apply h
    refine ⟨e i, hp i, ?_⟩
    filter_upwards [eventually_ge_atTop (max 2 (i : ℝ))] with Y hY
    exact le_of_not_gt fun hlt => hf ⟨Y,hY,hlt⟩
  let y (i : ℕ) := Classical.choose (hs i)
  have hy (i : ℕ) : max 2 (i : ℝ) ≤ y i := (Classical.choose_spec (hs i)).1
  have hl (i : ℕ) : dropped (y i) (bad K θ C (e i) (y i)) < e i * (y i)^2 /
      Real.log (y i)^2 := (Classical.choose_spec (hs i)).2
  let E i := bad K θ C (e i) (y i)
  have hw (i : ℕ) (N : ℕ) (hN : N ∈ targets (y i) \ E i) :
      ∃ w, Admissible K N C w ∧
        RowsAt N (level N θ) 1 w (e i * y i / Real.log (y i)^2) := by
    by_contra hneg
    exact (mem_sdiff.mp hN).2 (mem_filter.mpr ⟨(mem_sdiff.mp hN).1,hneg⟩)
  let w (i N : ℕ) := Classical.epsilon fun u =>
    Admissible K N C u ∧ RowsAt N (level N θ) 1 u (e i * y i / Real.log (y i)^2)
  have hy' : Tendsto y atTop atTop := by
    apply tendsto_atTop_mono (f := fun i : ℕ => (i : ℝ))
      (fun i => (le_max_right _ _).trans (hy i))
    exact tendsto_natCast_atTop_atTop
  have he (i : ℕ) : (Real.log (y i)^2 / (y i)^2) * dropped (y i) (E i) ≤ e i := by
    have hn := (le_max_left _ _).trans (hy i)
    have hy₀ : 0 < y i := by linarith
    have hx : 0 < Real.log (y i) := Real.log_pos (by linarith)
    exact (mul_le_mul_of_nonneg_left (hl i).le
      (by positivity : 0 ≤ Real.log (y i)^2 / (y i)^2)).trans (by
        apply le_of_eq
        field_simp)
  let v : Samples K θ C := ⟨y,e,E,w,hy',ht,hp,he,
    fun i N hN => Classical.epsilon_spec (hw i N hN)⟩
  obtain ⟨β,hb,hb'⟩ := exists_between hθ
  have hb₀ := (cutoff_nonneg (P := Continuum K) (fun _ h => h.1)).trans_lt hb
  exact (neither_above hk hb).2 (v.grid hk hu hc hb₀ hb')

/-- A target supports at most one partner per source prime. This weaker
consequence for distinct targets does not use an upper-bound sieve. -/
theorem target_obstruction (hk : 0 < K) (hθ : cutoff (Continuum K) < θ)
    (hu : θ < 1) (hc : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ Y : ℝ in atTop,
      δ * Y / Real.log Y ≤ ((bad K θ C δ Y).card : ℝ) := by
  obtain ⟨d,hd,he⟩ := pair_obstruction hk hθ hu hc
  refine ⟨d,hd,?_⟩
  filter_upwards [he, eventually_gt_atTop (1 : ℝ),
    tendsto_sources.eventually_le_const (show (1/10 : ℝ) < 1 by norm_num)] with Y hh hY hs
  have hy : 0 < Y := by linarith
  have hx : 0 < Real.log Y := Real.log_pos hY
  have hp : ((sources Y).card : ℝ) ≤ Y / Real.log Y :=
    (le_div_iff₀ hx).2 (by simpa using (div_le_iff₀ hy).mp hs)
  apply le_of_mul_le_mul_right _ (div_pos hy hx)
  rw [show (d * Y / Real.log Y) * (Y / Real.log Y) = d * Y^2 / Real.log Y^2 by ring]
  exact (hh.trans (dropped_le Y _)).trans (mul_le_mul_of_nonneg_left hp (by positivity))

end FixedLayers.Weak

