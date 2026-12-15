module

public import FixedLayers.CanonicalRows
public import FixedLayers.ProbeRows

/-! # From one lower bound to the finite positive reference tests -/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace FixedLayers.Calibration
open Obstruction Exclusion Transfer

variable {K N n j : ℕ} {η A c J t : ℝ} {q : ℝ → ℕ}

def tailSet (q : ℝ → ℕ) (Y : ℝ) : Set ℕ := Set.Ici (q Y)

def tailPairs (q : ℝ → ℕ) (Y : ℝ) (N : ℕ) := pairs N (tailSet q Y)

structure GoodTail (q : ℝ → ℕ) (η A c t Y : ℝ) (N : ℕ) : Prop where
  fits : q Y ≤ N
  positive : 0 < tailPairs q Y N
  scale : goldbachScale N ≤ A * tailPairs q Y N
  broad : c * Y / Real.log Y ^ 2 ≤ tailPairs q Y N
  large : ∃ B : ℕ, 0 < B ∧
    (∀ m ∈ tailSet q Y, 1 < m → (B : ℝ) < (m : ℝ)^η) ∧
    (N : ℝ) / B ≤ t * tailPairs q Y N

def LowerReference : Prop :=
  ∃ (q : ℝ → ℕ) (A c : ℝ), 0 < A ∧ 0 < c ∧
    ∀ η t J : ℝ, 0 < η → η ≤ 1 → 0 < t → 0 < J → Typically J (GoodTail q η A c t)

def upperTest (K n : ℕ) (η : ℝ) (q : ℝ → ℕ) (k : Counts j) (Y : ℝ) (N : ℕ) : Prop :=
  (∑ p ∈ source K N (tailSet q Y) η, symmetricTest defaultOrdering k (N-p)) ≤
    (1+tolerance n) * gridMass n k * tailPairs q Y N

theorem first_row_eq {Y : ℝ} (h : q Y ≤ N) (G : ℕ → ℝ) :
    row N 1 0 (N-q Y) 1 0 (shifted N G) =
      ∑ p ∈ window N (tailSet q Y), G (N-p) := by
  rw [row,window,sum_filter]
  apply sum_congr rfl
  intro p hp
  have he : N-p ∈ tailSet q Y ↔ p ≤ N-q Y := by
    change q Y ≤ N-p ↔ _
    have := mem_range.mp hp
    omega
  simp [shifted,he,Nat.mod_one]

theorem small_error (hc : 0 < c) {e : ℝ} (he : 0 < e) (D : ℝ) :
    ∀ᶠ Y : ℝ in atTop, D * Y / Real.log Y ^ (3:ℝ) ≤ e * (c * Y / Real.log Y ^ 2) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (D/(e*c)))] with Y hy hx h
  have ha := (div_le_iff₀ (by positivity : 0 < e*c)).mp h
  norm_num
  field_simp
  <;> nlinarith

theorem singleton_test (hK : 1 ≤ K) (hη : η ≤ 1) (hn : 0 < n)
    (q : ℝ → ℕ) (Y : ℝ) (N : ℕ) :
    upperTest K n η q (fun _ : Fin 1 => n) Y N := by
  unfold upperTest
  have he : (∑ p ∈ source K N (tailSet q Y) η,
      symmetricTest defaultOrdering (fun _ : Fin 1 => n) (N-p)) = tailPairs q Y N := by
    unfold tailPairs
    rw [← pairs_eq hK hη]
    exact sum_congr rfl fun p hp =>
      symmetricTest_one defaultOrdering n (mem_filter.mp hp).2.2
  have hg : gridMass n (fun _ : Fin 1 => n) = 1 := by
    simp [gridMass,div_self (by positivity : (n : ℝ) ≠ 0)]
  rw [he,hg,mul_one]
  have hp : 0 ≤ tailPairs q Y N := by
    unfold tailPairs pairs
    exact sum_nonneg fun _ _ => by split <;> norm_num
  exact le_mul_of_one_le_left hp (le_add_of_nonneg_right (by unfold tolerance; positivity))

theorem typical_test (hK : 1 ≤ K) (ha : ArcEstimates K) (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : 0 < c) (hg : Typically J (GoodTail q η A c t)) (hJ : 0 < J)
    (hj : 1 ≤ j) (hjK : j ≤ K) (hn : 0 < n) {k : Counts j} (hk : k ∈ gridPoints j n) :
    Typically J (upperTest K n η q k) := by
  cases j with
  | zero => omega
  | succ l =>
    by_cases hl : l = 0
    · subst l
      rw [grid_one_eq hn,mem_singleton] at hk
      subst k
      exact hg.weaken (Eventually.of_forall fun Y N _ _ => singleton_test hK hη1 hn q Y N)
    have hl' : 0 < l := Nat.pos_of_ne_zero hl
    obtain ⟨b,hb,hbη,ht,hu⟩ := choose_cut hn hk hη
    have hb1 := hbη.trans hη1
    have hf := probe_analytic hl' hjK hk hn hb hb1 ht
    have hr := canonical_first_row hK ha (by positivity) (by linarith) hf
      (by norm_num : (0:ℝ)<3) hJ
    have he : 0 < tolerance n := by unfold tolerance; positivity
    apply (hg.inter hr).weaken
    filter_upwards [small_error hc he (2*(1+7*(1/trimmedMass k b+1)))] with Y hy
    intro N _ h
    apply upper_of_probe hK hl' hb hbη hη1 ht hu
    rw [← first_row_eq h.1.fits]
    exact (h.2 _ _).trans (hy.trans (mul_le_mul_of_nonneg_left h.1.broad he.le))

def LayerChecks (K n : ℕ) (η : ℝ) (q : ℝ → ℕ) (Y : ℝ) (N : ℕ) : Prop :=
  ∀ j ∈ Icc 1 K, ∀ k ∈ gridPoints j n, upperTest K n η q k Y N

theorem typical_checks (hK : 1 ≤ K) (ha : ArcEstimates K) (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : 0 < c) (hg : Typically J (GoodTail q η A c t)) (hJ : 0 < J) (hn : 0 < n) :
    Typically J (LayerChecks K n η q) := by
  refine typically_finite (Icc 1 K) (fun j Y N =>
    ∀ k ∈ gridPoints j n, upperTest K n η q k Y N) ?_
  intro j hj
  exact typically_finite _ (upperTest K n η q) (fun k hk =>
    typical_test hK ha hη hη1 hc hg hJ (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hn hk)


def ceilingMass (K : ℕ) (η : ℝ) :=
  (∑ j ∈ Icc 1 K, (1+tolerance j) * gridMass j (fun _ : Fin j => 1)) / η^K

theorem total_of_checks (hη : 0 < η) (hη1 : η ≤ 1) {Y : ℝ}
    (h : ∀ j ∈ Icc 1 K, LayerChecks K j η q Y N) :
    ((source K N (tailSet q Y) η).card : ℝ) ≤ ceilingMass K η * tailPairs q Y N := by
  rw [ceilingMass,div_mul_eq_mul_div,le_div_iff₀ (pow_pos hη _),sum_mul]
  let S := source K N (tailSet q Y) η
  let F (j p : ℕ) := symmetricTest defaultOrdering (fun _ : Fin j => 1) (N-p)
  have hu (j : ℕ) (hj : j ∈ Icc 1 K) : (∑ p ∈ S, F j p) ≤
      (1+tolerance j)*gridMass j (fun _ : Fin j => 1)*tailPairs q Y N := by
    apply h j hj j hj
    exact Sampling.mem_gridPoints.mpr ⟨by simp,fun _ => one_pos⟩
  refine le_trans ?_ (sum_le_sum hu)
  rw [← nsmul_eq_mul,← sum_const,sum_comm]
  apply sum_le_sum
  intro p hp
  have hr : retained K (N-p) (tailSet q Y) η := (mem_filter.mp hp).2.2
  have hj := hr.2.2.2.1
  have hl : 1 ≤ (N-p).primeFactors.card := card_pos.mpr (Nat.nonempty_primeFactors.mpr hr.1)
  apply (pow_le_pow_of_le_one hη.le hη1 hj).trans
  apply (symmetricTest_ones_lower defaultOrdering hr hη.le rfl).trans
  exact single_le_sum (f := fun j => F j p)
    (fun _ _ => (symmetricTest_unit defaultOrdering _ hr).1) (mem_Icc.mpr ⟨hl,hj⟩)

theorem reference_of_lower (hK : 0 < K) (ha : ArcEstimates K) (hl : LowerReference) :
    TypicalReference K := by
  obtain ⟨q,A,c,hA,hc,hl⟩ := hl
  intro η hη hη1
  refine ⟨ceilingMass K η,A,hA,?_⟩
  intro n hn t J ht hJ
  have hg := hl η t J hη hη1 ht hJ
  have he := typical_checks hK ha hη hη1 hc hg hJ hn
  have hu := typically_finite (Icc 1 K) (fun j => LayerChecks K j η q)
    (fun j hj => typical_checks hK ha hη hη1 hc hg hJ (mem_Icc.mp hj).1)
  apply ((hg.inter he).inter hu).weaken
  filter_upwards with Y
  rintro N _ ⟨⟨h,h'⟩,h''⟩
  obtain ⟨B,hB,hs,hr⟩ := h.large
  exact ⟨tailSet q Y,B,tailPairs q Y N,
    ⟨Set.ordConnected_Ici,hB,hs,h.positive,pairs_eq hK hη1,h.scale,hr,
      total_of_checks hη hη1 h'',fun j hj hjK => h' j (mem_Icc.mpr ⟨hj,hjK⟩)⟩⟩

theorem quantitative_of_lower (hK : 0 < K) (ha : ArcEstimates K) (hl : LowerReference) :
    QuantitativeObstruction K :=
  loss_of_reference hK (reference_of_lower hK ha hl)

end FixedLayers.Calibration

