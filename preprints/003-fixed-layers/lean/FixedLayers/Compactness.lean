module

public import FixedLayers.Energy

/-! # From arbitrarily small simultaneous marginal errors to exact cancellation -/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace FixedLayers

def Approx (K : ℕ) (η C θ δ : ℝ) (g : Factors) : Prop :=
  Shape K η C g ∧
  ∀ r < K, ∀ f : Vec r → ℝ, Measurable f → TestAt (θ - δ) f →
    |continuousRow K g f| ≤ δ

def middle (g h : Factors) : Factors := fun m x => (g m x + h m x) / 2

theorem Shape.middle {K η C g h} (a : Shape K η C g) (b : Shape K η C h) :
    Shape K η C (FixedLayers.middle g h) := by
  refine ⟨by simp [FixedLayers.middle, a.1, b.1], ?_⟩
  intro m hm hK
  obtain ⟨ag, ax⟩ := a.2 m hm hK
  obtain ⟨bg, bx⟩ := b.2 m hm hK
  refine ⟨(ag.add bg).div_const 2, ?_⟩
  intro x hx
  obtain ⟨⟨a₁,a₂⟩,a₃,a₄⟩ := ax x hx
  obtain ⟨⟨b₁,b₂⟩,b₃,b₄⟩ := bx x hx
  refine ⟨⟨?_,?_⟩, ?_, ?_⟩
  · dsimp [FixedLayers.middle]; linarith
  · dsimp [FixedLayers.middle]; linarith
  · intro hsmall
    simp [FixedLayers.middle, a₃ hsmall, b₃ hsmall]
  · intro σ
    simp only [FixedLayers.middle, a₄ σ, b₄ σ]

theorem row_middle {K η C g h} (a : Shape K η C g) (b : Shape K η C h) (hη : 0 < η)
    {r θ} {f : Vec r → ℝ} (hf : Measurable f) (ht : TestAt θ f) :
    continuousRow K (middle g h) f =
      (continuousRow K g f + continuousRow K h f) / 2 := by
  unfold continuousRow
  rw [← sum_add_distrib, Finset.sum_div]
  refine sum_congr rfl ?_
  intro j hj
  have a' := a.row_integrable hη (mem_range.mp hj) hf ht
  have b' := b.row_integrable hη (mem_range.mp hj) hf ht
  change (∫ u, _ ∂patchVol j) = ((∫ u, _ ∂patchVol j) + (∫ u, _ ∂patchVol j)) / 2
  rw [← integral_add a' b', ← integral_div]
  apply integral_congr_ae
  filter_upwards with u
  dsimp [middle]
  ring

theorem approx_middle {K η C θ δ g h} (a : Approx K η C θ δ g)
    (b : Approx K η C θ δ h) (hη : 0 < η) :
    Approx K η C θ δ (middle g h) := by
  refine ⟨a.1.middle b.1, ?_⟩
  intro r hr f hf ht
  rw [row_middle a.1 b.1 hη hf ht]
  obtain ⟨al, au⟩ := abs_le.mp (a.2 r hr f hf ht)
  obtain ⟨bl, bu⟩ := abs_le.mp (b.2 r hr f hf ht)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem approx_mono {K η C θ δ ε g} (a : Approx K η C θ δ g) (h : δ ≤ ε) :
    Approx K η C θ ε g := by
  refine ⟨a.1, ?_⟩
  intro r hr f hf ht
  exact (a.2 r hr f hf ⟨ht.1, fun x hx => ht.2 x (by linarith)⟩).trans h

def onChart (g : Factors) (j : ℕ) (u : Vec j) := g (j+1) (chart u)
def energy (K : ℕ) (g : Factors) : ℝ :=
  ∑ j ∈ range K, ∫ u, (onChart g j u)^2 ∂patchVol j
def stepCost (j : ℕ) (g h : Factors) : ℝ :=
  ∫ u, (onChart g j u - onChart h j u)^2 ∂patchVol j

theorem Shape.chart_meas {K η C g} (a : Shape K η C g) {j} (hj : j < K) :
    Measurable (onChart g j) :=
  (a.2 _ (Nat.succ_pos j) hj).1.comp (chart_continuous j).measurable

theorem Shape.square {K η C g} (a : Shape K η C g) {j} (hj : j < K) :
    Integrable (fun u => (onChart g j u)^2) (patchVol j) := by
  apply Integrable.of_bound ((a.chart_meas hj).pow_const 2).aestronglyMeasurable ((1 + |C|)^2)
  filter_upwards [ae_patch j] with u hu
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (a.abs_le (Nat.succ_pos j) hj hu) _

theorem Shape.energy_bounds {K η C g} (a : Shape K η C g) :
    0 ≤ energy K g ∧ energy K g ≤
      ∑ j ∈ range K, ∫ _ : Vec j, (1 + |C|)^2 ∂patchVol j := by
  refine ⟨sum_nonneg (fun j _ => integral_nonneg fun _ => sq_nonneg _), ?_⟩
  apply sum_le_sum
  intro j hj
  apply integral_mono_ae (a.square (mem_range.mp hj)) (integrable_const _)
  filter_upwards [ae_patch j] with u hu
  exact sq_le_sq.mpr ((a.abs_le (Nat.succ_pos j) (mem_range.mp hj) hu).trans (le_abs_self _))

theorem Shape.step_integrals {K η C g h} (a : Shape K η C g) (b : Shape K η C h)
    {j} (hj : j < K) :
    Integrable (fun u => |onChart g j u - onChart h j u|) (patchVol j) ∧
    Integrable (fun u => (onChart g j u - onChart h j u)^2) (patchVol j) := by
  have hm := (a.chart_meas hj).sub (b.chart_meas hj)
  have hb : ∀ᵐ u ∂patchVol j, |onChart g j u - onChart h j u| ≤ 2 * (1 + |C|) := by
    filter_upwards [ae_patch j] with u hu
    exact (abs_sub _ _).trans (by
      rw [two_mul]
      exact add_le_add (a.abs_le (Nat.succ_pos j) hj hu) (b.abs_le (Nat.succ_pos j) hj hu))
  constructor
  · have hm' : Measurable (fun u => |onChart g j u - onChart h j u|) := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using hm.norm
    apply Integrable.of_bound hm'.aestronglyMeasurable (2 * (1 + |C|))
    simpa only [Real.norm_eq_abs, abs_abs] using hb
  · apply Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable ((2 * (1 + |C|))^2)
    filter_upwards [hb] with u hu
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hu _

theorem step_total {K η C g h} (a : Shape K η C g) (b : Shape K η C h) :
    ∑ j ∈ range K, stepCost j g h =
      2 * energy K g + 2 * energy K h - 4 * energy K (middle g h) := by
  unfold energy
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  have hK := mem_range.mp hj
  have ia := (a.square hK).const_mul (2 : ℝ)
  have ib := (b.square hK).const_mul (2 : ℝ)
  have im := ((a.middle b).square hK).const_mul (4 : ℝ)
  have iab : Integrable (fun u => 2 * onChart g j u ^ 2 + 2 * onChart h j u ^ 2)
      (patchVol j) := ia.add ib
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ia ib, ← integral_sub iab im]
  unfold stepCost
  apply integral_congr_ae
  filter_upwards with u
  dsimp [onChart, middle]
  ring

def upperLimit (g : ℕ → Factors) : Factors :=
  fun m x => limsup (fun n => g n m x) atTop

theorem shape_upperLimit {K η C} {g : ℕ → Factors} (a : ∀ n, Shape K η C (g n)) :
    Shape K η C (upperLimit g) := by
  refine ⟨?_, ?_⟩
  · unfold upperLimit
    rw [show (fun n => g n 1 (fun _ => 1)) = (fun _ => (-1 : ℝ)) from
      funext fun n => (a n).1]
    exact tendsto_const_nhds.limsup_eq
  intro m hm hK
  refine ⟨Measurable.limsup (fun n => ((a n).2 m hm hK).1), ?_⟩
  intro x hx
  have hh n := ((a n).2 m hm hK).2 x hx
  have lo : ∀ n, -1 ≤ g n m x := fun n => (hh n).1.1
  have hi : ∀ n, g n m x ≤ C := fun n => (hh n).1.2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact le_limsup_of_frequently_le (Eventually.of_forall lo).frequently
      (isBoundedUnder_of_eventually_le (Eventually.of_forall hi))
  · exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop lo) (Eventually.of_forall hi)
  · intro hs
    have e : (fun n => g n m x) = fun _ => (0 : ℝ) := funext fun n => (hh n).2.1 hs
    unfold upperLimit
    rw [e]
    exact tendsto_const_nhds.limsup_eq
  · intro σ
    unfold upperLimit
    rw [show (fun n => g n m (x ∘ σ)) = (fun n => g n m x) from
      funext fun n => (hh n).2.2 σ]

theorem select_limits {K η C θ} (hη : 0 < η)
    (h : ∀ n, ∃ g, Approx K η C θ (halfPow n) g) :
    ∃ g : ℕ → Factors, (∀ n, Approx K η C θ (halfPow n) (g n)) ∧
      ∀ j < K, ∀ᵐ u ∂patchVol j, Tendsto (fun n => onChart (g n) j u)
        atTop (𝓝 (onChart (upperLimit g) j u)) := by
  let S := fun n => {g | Approx K η C θ (halfPow n) g}
  have ha : Antitone S := fun _ _ hij _ hx => approx_mono hx (halfPow_anti hij)
  obtain ⟨g,hg,he⟩ := select_near_minima S (energy K) middle h ha
    (fun _ _ a _ b => approx_middle a b hη)
    ⟨_, fun _ _ a => Shape.energy_bounds (show Approx K η C θ _ _ from a).1⟩
  have a (n) : Shape K η C (g n) := (show Approx K η C θ _ _ from hg n).1
  refine ⟨g,hg,?_⟩
  intro j hj
  have hs (n : ℕ) : stepCost j (g n) (g (n+1)) ≤ 8 * halfPow n ^ 2 := by
    have hx := he n
    rw [← step_total (a n) (a (n+1))] at hx
    exact le_trans (single_le_sum (f := fun j => stepCost j (g n) (g (n+1)))
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (mem_range.mpr hj)) hx
  have hc := ae_converges_of_squares (μ := patchVol j) (fun n => onChart (g n) j)
    (fun n => ((a n).step_integrals (a (n+1)) hj).1)
    (fun n => ((a n).step_integrals (a (n+1)) hj).2) hs
  filter_upwards [hc] with u hu
  obtain ⟨v,hv⟩ := hu
  change Tendsto _ _ (𝓝 (limsup (fun n => onChart (g n) j u) atTop))
  rw [hv.limsup_eq]
  exact hv

end FixedLayers
namespace FixedLayers

def clipTest {r : ℕ} (θ : ℝ) (n : ℕ) (f : Vec r → ℝ) (x : Vec r) : ℝ :=
  if (∑ i, x i) < θ - halfPow n then f x else 0

theorem clip_meas {r θ} {f : Vec r → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (clipTest θ n f) := by
  have hs : MeasurableSet {x : Vec r | (∑ i, x i) < θ - halfPow n} :=
    measurableSet_lt (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i)
      measurable_const
  exact Measurable.ite hs hf measurable_const

theorem clip_test {r θ} {f : Vec r → ℝ} (h : TestAt θ f) (n : ℕ) :
    TestAt (θ - halfPow n) (clipTest θ n f) := by
  constructor
  · intro x
    unfold clipTest
    split
    · exact h.1 x
    · simp
  · intro x hx
    simp [clipTest, not_lt_of_ge hx]

theorem clip_lim {r θ} {f : Vec r → ℝ} (h : TestAt θ f) (x : Vec r) :
    Tendsto (fun n => clipTest θ n f x) atTop (𝓝 (f x)) := by
  apply tendsto_const_nhds.congr'
  by_cases hx : (∑ i, x i) < θ
  · filter_upwards [halfPow_lim.eventually (gt_mem_nhds (sub_pos.mpr hx))] with n hn
    exact (ite_eq_left (show (∑ i, x i) < θ - halfPow n by linarith)).symm
  · exact Eventually.of_forall fun n => by simp [clipTest, h.2 x (le_of_not_gt hx)]

theorem row_limit {K η C θ} (hη : 0 < η) {g : ℕ → Factors}
    (a : ∀ n, Shape K η C (g n))
    (hc : ∀ j < K, ∀ᵐ u ∂patchVol j, Tendsto (fun n => onChart (g n) j u)
        atTop (𝓝 (onChart (upperLimit g) j u)))
    {r} {f : Vec r → ℝ} (hf : Measurable f) (ht : TestAt θ f) :
    Tendsto (fun n => continuousRow K (g n) (clipTest θ n f))
      atTop (𝓝 (continuousRow K (upperLimit g) f)) := by
  apply tendsto_finsetSum
  intro j hj
  have hj' := mem_range.mp hj
  apply tendsto_integral_filter_of_norm_le_const (μ := patchVol j)
  · exact Eventually.of_forall fun n =>
      ((a n).row_integrable hη hj' (clip_meas hf n) (clip_test ht n)).1
  · refine ⟨(1 + |C|) * (1 / (((j+1).factorial : ℝ) * η^(j+1))) *
        (Fintype.card (Fin r ↪ Fin (j+1)) : ℝ), Eventually.of_forall fun n => ?_⟩
    filter_upwards [ae_patch j] with u hu
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((a n).density_bound hη (Nat.succ_pos j) hj' hu)
      (projects_bound (clip_test ht n) _) (abs_nonneg _) (by positivity)
  · filter_upwards [hc j hj'] with u hu
    exact (hu.mul_const (density (chart u))).mul
      (tendsto_finsetSum _ fun e _ => clip_lim ht (chart u ∘ e))

/-- Compactness at the original open level. The approximations may each
lose a small strip at the moving boundary. The cutoff and bounds are uniform. -/
theorem continuum_of_approx {K : ℕ} {η C θ : ℝ}
    (ht : θ ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η) (hC : 0 < C)
    (h : ∀ δ : ℝ, 0 < δ → ∃ g, Approx K η C θ δ g) :
    Continuum K θ := by
  obtain ⟨g, hg, hc⟩ := select_limits hη (fun n => h _ (halfPow_pos n))
  have a n := (hg n).1
  have b := shape_upperLimit a
  refine ⟨ht, η, C, hη, hC, upperLimit g, b.1, b.2, ?_⟩
  intro r hr f hf htest
  have hlim := (row_limit hη a hc hf htest).abs
  have hle := le_of_tendsto_of_tendsto hlim halfPow_lim (Eventually.of_forall
    fun n => (hg n).2 r hr _ (clip_meas hf n) (clip_test htest n))
  exact abs_nonpos_iff.mp hle

end FixedLayers
