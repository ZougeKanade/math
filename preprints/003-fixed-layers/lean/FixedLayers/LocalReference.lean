module

public import FixedLayers.LocalMoments

/-! # One-sided reference moment hypotheses for individual targets -/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace FixedLayers.Obstruction
open Exclusion

variable {K N n B : ℕ} {η α θ H C R M t A : ℝ} {I : Set ℕ} {w : ℕ → ℝ}

/-- Only unchanged prime counts occur in these hypotheses. The free interval
may depend on the target. R is its exact count of ordered prime pairs. -/
structure Reference (K N n : ℕ) (η M A t : ℝ) (I : Set ℕ) (B : ℕ) (R : ℝ) : Prop where
  interval : I.OrdConnected
  large : 0 < B
  size : ∀ m ∈ I, 1 < m → (B : ℝ) < (m : ℝ)^η
  positive : 0 < R
  count : ∑ p ∈ source K N I η, (if (N-p).Prime then (1:ℝ) else 0) = R
  scale : goldbachScale N ≤ A * R
  repeats : (N : ℝ) / B ≤ t * R
  total : ((source K N I η).card : ℝ) ≤ M * R
  upper : ∀ j, 1 ≤ j → j ≤ K → ∀ k ∈ gridPoints j n,
    ∑ p ∈ source K N I η, symmetricTest defaultOrdering k (N-p) ≤
      (1+tolerance n) * gridMass n k * R

theorem local_eval (F : ℕ → ℝ) :
    (localSample K N I η R w).eval F =
      (∑ p ∈ source K N I η, (w p - 1) * F (N-p)) / R := by
  simp only [Sample.eval, localSample, div_mul_eq_mul_div, sum_div]

theorem local_first (ref : Reference K N n η M A t I B R) (hw : Admissible K N C w) :
    (localSample K N I η R w).eval (symmetricTest defaultOrdering (fun _ : Fin 1 => n)) = -1 := by
  rw [local_eval, div_eq_iff ref.positive.ne', neg_one_mul, ← ref.count, ← sum_neg_distrib]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hp,hp',hr⟩ := mem_filter.mp hp
  rw [symmetricTest_one defaultOrdering n hr]
  split
  · rename_i h
    rw [(hw p (mem_range.mp hp) hp').2.2.1 h]
    ring
  · ring

theorem local_mass (ref : Reference K N n η M A t I B R) (hw : Admissible K N C w) :
    ∑ p ∈ (localSample K N I η R w).s, |(localSample K N I η R w).v p| ≤ (1+C)*M := by
  simp only [localSample, abs_div, abs_of_pos ref.positive, ← sum_div]
  rw [div_le_iff₀ ref.positive, mul_assoc]
  have hc : 0 ≤ C ∨ source K N I η = ∅ := by
    rcases (source K N I η).eq_empty_or_nonempty with h|⟨p,hp⟩
    · exact Or.inr h
    obtain ⟨hp,hp',_⟩ := mem_filter.mp hp
    exact Or.inl ((hw p (mem_range.mp hp) hp').1.trans (hw p (mem_range.mp hp) hp').2.1)
  rcases hc with hc|he
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left ref.total (by linarith))
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp,hp',_⟩ := mem_filter.mp hp
    obtain ⟨hl,hu,_⟩ := hw p (mem_range.mp hp) hp'
    rw [abs_le]
    constructor <;> linarith
  · have h := ref.count
    rw [he,sum_empty] at h
    exact False.elim (ref.positive.ne h)

theorem local_bounds (ref : Reference K N n η M A t I B R) (hw : Admissible K N C w)
    (hC : 0 ≤ C) (hn : 0 < n) {D : ℝ} (hD : 2*C ≤ D)
    {j : ℕ} (hj : 1 ≤ j) (hjK : j ≤ K) (k : Counts j) (hk : k ∈ gridPoints j n) :
    -(1+tolerance n)*gridMass n k ≤
      (localSample K N I η R w).eval (symmetricTest defaultOrdering k) ∧
    (localSample K N I η R w).eval (symmetricTest defaultOrdering k) ≤ D*gridMass n k := by
  rw [local_eval, le_div_iff₀ ref.positive, div_le_iff₀ ref.positive]
  have he := ref.upper j hj hjK k hk
  constructor
  · rw [neg_mul,neg_mul]
    refine (neg_le_neg he).trans ?_
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp,hp',hr⟩ := mem_filter.mp hp
    have ht := (symmetricTest_unit defaultOrdering k hr).1
    nlinarith [(hw p (mem_range.mp hp) hp').1]
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left he hC).trans ?_)
    · rw [mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨hp,hp',hr⟩ := mem_filter.mp hp
      exact mul_le_mul_of_nonneg_right (by linarith [(hw p (mem_range.mp hp) hp').2.1])
        (symmetricTest_unit defaultOrdering k hr).1
    · have ht : tolerance n ≤ 1 := by
        have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
        exact (div_le_one (by positivity : 0 < (4*n : ℝ))).mpr (by linarith)
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by nlinarith : C*(1+tolerance n) ≤ D) (mass_nonneg n k)) ref.positive.le


theorem positive_budget (K n : ℕ) (hn : 0 < n) (C : ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ r < K, charge K n r C * t ≤ tolerance n := by
  let D := 1 + ∑ r ∈ range K, |charge K n r C|
  have hD : 0 < D := by unfold D; positivity
  have ht : 0 < tolerance n := by unfold tolerance; positivity
  refine ⟨tolerance n / D, by positivity, ?_⟩
  intro r hr
  have hle : charge K n r C ≤ D :=
    (le_abs_self _).trans ((single_le_sum (f := fun r => |charge K n r C|)
      (fun _ _ => abs_nonneg _) (mem_range.mpr hr)).trans (le_add_of_nonneg_left zero_le_one))
  exact (mul_le_mul_of_nonneg_right hle (div_nonneg ht.le hD.le)).trans_eq
    (mul_div_cancel₀ _ hD.ne')

theorem local_pass (ref : Reference K N n η M A t I B R)
    (hη : 0 ≤ η) (hθ : 0 ≤ θ) (hgap : α + K*η ≤ θ)
    (hC : 0 ≤ C) (hw : Admissible K N C w)
    (hr : RowsAt N (level N θ) 1 w H) (hH : H ≤ t * R)
    (hn : 0 < n) {D : ℝ} (hD : 2*C ≤ D)
    (ht : ∀ r < K, charge K n r C * t ≤ tolerance n) :
    Pass K n η α ((1+C)*M) D (localSample K N I η R w) := by
  refine ⟨?_,local_mass ref hw,local_first ref hw,fun _ hj hjK =>
    local_bounds ref hw hC hn hD hj hjK,?_⟩
  · intro p hp
    have h : retained K (N-p) I η := (mem_filter.mp hp).2.2
    exact ⟨h.1,Set.mem_univ _,h.2.2⟩
  · intro r hr'
    exact small_of_rows hη hθ hgap hC hw hr ref.positive ref.interval ref.large
      ref.size hH ref.repeats (ht r hr')

/-- The remaining arithmetic input for the quantitative strengthening.
The constants controlling the positive measures precede the choice of
denominator, moment tolerance and exceptional-set exponent. -/
def TypicalReference (K : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ M A : ℝ, 0 < A ∧
    ∀ n : ℕ, 0 < n → ∀ t J : ℝ, 0 < t → 0 < J →
      Typically J (fun _ N => ∃ I B R, Reference K N n η M A t I B R)

theorem loss_of_reference (hK : 0 < K) (ref : TypicalReference K) :
    QuantitativeObstruction K := by
  intro θ hθ hu C hC
  obtain ⟨α,h₁,h₂⟩ := exists_between hθ
  have hp : 0 ≤ θ := (cutoff_nonneg (P := Continuum K) (fun _ h => h.1)).trans hθ.le
  let η := (θ-α)/((K:ℝ)+1)
  have hη : 0 < η := div_pos (sub_pos.mpr h₂) (by positivity)
  have he : ((K:ℝ)+1)*η = θ-α := mul_div_cancel₀ _ (by positivity)
  have hα := (cutoff_nonneg (P := Continuum K) (fun _ h => h.1)).trans h₁.le
  have hη1 : η ≤ 1 := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hη.le]
  obtain ⟨M,A,hA,hr⟩ := ref η hη hη1
  obtain ⟨D,hD⟩ := exists_rat_gt (2*C)
  have hD' : 0 < (D : ℝ) := by linarith
  obtain ⟨n,hno,hn⟩ := ((finite_obstruction hK hη hη1 (h₂.trans hu) h₁
    ((1+C)*M) D (by exact_mod_cast hD')).and (eventually_gt_atTop (0 : ℕ))).exists
  obtain ⟨t,ht,hsmall⟩ := positive_budget K n hn C
  refine ⟨t/A,by positivity,?_⟩
  intro J hJ
  obtain ⟨c,hc,hgood⟩ := hr n hn t J ht hJ
  refine ⟨c,hc,?_⟩
  filter_upwards [hgood] with Y hy
  obtain ⟨S,hs,hh⟩ := hy
  refine ⟨S,hs,?_⟩
  intro N hN hNS w hw hrows
  obtain ⟨I,B,R,hbase⟩ := hh N hN hNS
  have hH : t/A * goldbachScale N ≤ t * R :=
    (mul_le_mul_of_nonneg_left hbase.scale (by positivity : 0 ≤ t/A)).trans_eq (by field_simp)
  exact hno _ (local_pass hbase hη.le hp (by linarith) hC.le hw hrows hH hn hD.le hsmall)

end FixedLayers.Obstruction

