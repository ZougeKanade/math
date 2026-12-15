module

public import FixedLayers.Chart
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# A compactness argument that preserves all pointwise constraints

For nested approximate constraints closed under midpoints, pick near-minimizers
of the sum of the chart L² energies. The midpoint identity gives summable
successive L¹ distances along a suitable sequence. The pointwise limsup is
measurable and symmetric even on the exceptional null set.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter
open scoped ENNReal Topology
namespace FixedLayers

def halfPow (n : ℕ) : ℝ := (1/2 : ℝ)^n

theorem halfPow_pos (n : ℕ) : 0 < halfPow n := by unfold halfPow; positivity

theorem halfPow_anti : Antitone halfPow := by
  intro m n h
  exact pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) h

theorem halfPow_sum : Summable halfPow :=
  summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)

theorem halfPow_lim : Tendsto halfPow atTop (𝓝 0) := halfPow_sum.tendsto_atTop_zero

section Selection

variable {α : Type*}

/-- A selection lemma for nested families. No topology on the objects is needed. -/
theorem select_near_minima (S : ℕ → Set α) (E : α → ℝ) (mid : α → α → α)
    (hne : ∀ n, (S n).Nonempty) (hanti : Antitone S)
    (hm : ∀ n, ∀ x ∈ S n, ∀ y ∈ S n, mid x y ∈ S n)
    (hb : ∃ B, ∀ n, ∀ x ∈ S n, 0 ≤ E x ∧ E x ≤ B) :
    ∃ g : ℕ → α, (∀ n, g n ∈ S n) ∧
      ∀ n, 2 * E (g n) + 2 * E (g (n+1)) - 4 * E (mid (g n) (g (n+1))) ≤
        8 * halfPow n ^ 2 := by
  obtain ⟨B, hb⟩ := hb
  let a (n : ℕ) := sInf (E '' S n)
  have hne' (n : ℕ) : (E '' S n).Nonempty := (hne n).image E
  have hbd (n : ℕ) : BddBelow (E '' S n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hb n x hx).1
  have hlo (n : ℕ) (x : α) (hx : x ∈ S n) : a n ≤ E x :=
    csInf_le (hbd n) ⟨x, hx, rfl⟩
  have ham : Monotone a := by
    intro i j hij
    apply le_csInf (hne' j)
    rintro _ ⟨x, hx, rfl⟩
    exact hlo i x (hanti hij hx)
  have hba : BddAbove (Set.range a) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    obtain ⟨x, hx⟩ := hne n
    exact (hlo n x hx).trans (hb n x hx).2
  let L := sSup (Set.range a)
  have pick (n : ℕ) : ∃ i ≥ n, ∃ x ∈ S i,
      L - halfPow n ^ 2 < a i ∧ E x < L + halfPow n ^ 2 := by
    have he : 0 < halfPow n ^ 2 := pow_pos (halfPow_pos n) _
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := exists_lt_of_lt_csSup (Set.range_nonempty a)
      (show L - halfPow n ^ 2 < L by linarith)
    let i := max n j
    have hai : a i ≤ L := le_csSup hba (Set.mem_range_self i)
    obtain ⟨_, ⟨x, hx, rfl⟩, hex⟩ := exists_lt_of_csInf_lt (hne' i)
      (show a i < L + halfPow n ^ 2 by linarith)
    exact ⟨i, le_max_left _ _, x, hx, hj.trans_le (ham (le_max_right _ _)), hex⟩
  choose i hi g hg hl hu using pick
  refine ⟨g, fun n => hanti (hi n) (hg n), ?_⟩
  intro n
  have he : halfPow (n+1) ^ 2 ≤ halfPow n ^ 2 :=
    pow_le_pow_left₀ (halfPow_pos _).le (halfPow_anti n.le_succ) _
  have hm' : L - halfPow n ^ 2 ≤ E (mid (g n) (g (n+1))) := by
    rcases le_total (i n) (i (n+1)) with h | h
    · exact (hl n).le.trans (hlo _ _ (hm _ _ (hg n) _ (hanti h (hg (n+1)))))
    · exact le_trans (by linarith [hl (n+1)] : L - halfPow n ^ 2 ≤ a (i (n+1)))
        (hlo _ _ (hm _ _ (hanti h (hg n)) _ (hg (n+1))))
  linarith [hu n, hu (n+1)]

end Selection

section Convergence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Summable integrated increments give convergence at almost every point. -/
theorem ae_converges_of_steps (f : ℕ → Ω → ℝ)
    (hi : ∀ n, Integrable (fun x => |f n x - f (n+1) x|) μ)
    (hs : Summable (fun n => ∫ x, |f n x - f (n+1) x| ∂μ)) :
    ∀ᵐ x ∂μ, ∃ a, Tendsto (fun n => f n x) atTop (𝓝 a) := by
  let b (n : ℕ) (x : Ω) := ENNReal.ofReal |f n x - f (n+1) x|
  have hb (n : ℕ) : AEMeasurable (b n) μ := (hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hsum : (∫⁻ x, ∑' n, b n x ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hb]
    have he (n : ℕ) : (∫⁻ x, b n x ∂μ) =
        ENNReal.ofReal (∫ x, |f n x - f (n+1) x| ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n)
        (Eventually.of_forall fun _ => abs_nonneg _)).symm
    simp_rw [he]
    exact hs.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hb) hsum] with x hx
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_summable_dist
  simpa [b, Real.dist_eq, abs_nonneg] using ENNReal.summable_toReal hx.ne

variable [IsFiniteMeasure μ]

theorem ae_converges_of_squares (f : ℕ → Ω → ℝ)
    (ha : ∀ n, Integrable (fun x => |f n x - f (n+1) x|) μ)
    (hi : ∀ n, Integrable (fun x => (f n x - f (n+1) x)^2) μ)
    (hs : ∀ n, (∫ x, (f n x - f (n+1) x)^2 ∂μ) ≤ 8 * halfPow n ^ 2) :
    ∀ᵐ x ∂μ, ∃ a, Tendsto (fun n => f n x) atTop (𝓝 a) := by
  apply ae_converges_of_steps f ha
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => abs_nonneg _) ?_
    (halfPow_sum.mul_left (μ.real Set.univ + 8))
  intro n
  have he := halfPow_pos n
  have hi' := (hi n).div_const (halfPow n)
  have hc : Integrable (fun _ : Ω => halfPow n) μ := integrable_const _
  calc
    _ ≤ ∫ x, halfPow n + (f n x - f (n+1) x)^2 / halfPow n ∂μ := by
      apply integral_mono (ha n) (hc.add hi')
      intro x
      let t := f n x - f (n+1) x
      change |t| ≤ halfPow n + t^2 / halfPow n
      rw [← sub_le_iff_le_add', le_div_iff₀ he]
      nlinarith [sq_nonneg (|t| - halfPow n), sq_abs t, mul_nonneg (abs_nonneg t) he.le]
    _ ≤ _ := by
      rw [integral_add hc hi', integral_const, smul_eq_mul, integral_div]
      have hl := (div_le_iff₀ he).mpr
        (show (∫ x, (f n x - f (n+1) x)^2 ∂μ) ≤ 8 * halfPow n * halfPow n by
          nlinarith [hs n])
      linarith

end Convergence
end FixedLayers
