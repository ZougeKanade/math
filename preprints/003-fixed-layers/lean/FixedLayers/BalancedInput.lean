module

public import FixedLayers.TailLower

/-!
# A sufficient external estimate for the quantitative strengthening

The following predicate spells out the statement of
Conjectures.Goldbach.BalancedRoughSmallFactorException in
CGandGameEngineLearner/goldbach-proofs, revision
bc079c289aeb68e72d51cefb41f71dac3a6fd677,
lean/Conjectures/Goldbach/BalancedRoughSmallFactorException.lean
(blob 1340195f007979dcf00e576985894a9dea6e4f89, Apache License 2.0).
We give names to the local quantities. The final implication takes the
external estimate as an explicit hypothesis.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace FixedLayers.Balanced
open Calibration

def eta : ℝ := 1/(1+Real.exp 1)
def kappa : ℝ := 27/50000
def tau : ℝ := 1/100000
def J : ℝ := Real.log ((25027:ℝ)/24973)
def C₂ : ℝ := ∏' p : Nat.Primes, if 2 < p.val then 1-1/((p.val:ℝ)-1)^2 else 1

def H (N : ℕ) : ℝ :=
  C₂ * (∏ p ∈ N.primeFactors.filter (2 < ·), ((p:ℝ)-1)/((p:ℝ)-2)) *
    (N:ℝ) / (Real.log N)^2

def R (X : ℕ) := ⌊(X:ℝ)^(1/2-kappa)⌋₊

def P (N : ℕ) : ℝ :=
  ((range (N+1)).filter (fun p => p.Prime ∧ (N-p).Prime)).card

def Qsmall (X N : ℕ) : ℝ :=
  ((range (N+1)).filter (fun p => p.Prime ∧ ∃ r q : ℕ,
    r.Prime ∧ q.Prime ∧ r ≤ q ∧ r*q = N-p ∧ (r:ℝ) ≥ ((N-p : ℕ) : ℝ) ^ eta ∧ r ≤ R X)).card

def bad (X : ℕ) :=
  (Ioc X (2*X)).filter (fun N => Even N ∧ Qsmall X N - P N + 2*J*H N > tau*H N)

def Input : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    ((bad X).card : ℝ) ≤ C * (X:ℝ)^(1-δ)

theorem normalization (N : ℕ) : goldbachScale N = 2 * H N := by
  unfold H C₂ goldbachScale singularSeries
  rw [Series.over_all_primes]
  unfold Series.twin Series.loss
  ring

theorem pairs_eq_count (N : ℕ) : pairs N Set.univ = P N := by
  unfold pairs window P
  rw [← sum_filter, filter_filter, range_add_one, filter_insert]
  simp [sum_const,nsmul_eq_mul,Nat.not_prime_zero]

theorem margin : 0 < 2*J-tau := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (25027:ℝ)/24973)
  apply lt_of_lt_of_le _ (sub_le_sub_right
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)) tau)
  norm_num [tau]

theorem good {X N : ℕ} (hN : N ∈ Ioc X (2*X)) (he : Even N) (h : N ∉ bad X) :
    goldbachScale N ≤ (2/(2*J-tau))*pairs N Set.univ := by
  have hu : Qsmall X N - P N + 2*J*H N ≤ tau*H N :=
    le_of_not_gt fun hgt => h (mem_filter.mpr ⟨hN,he,hgt⟩)
  have hq : 0 ≤ Qsmall X N := Nat.cast_nonneg _
  rw [normalization,pairs_eq_count,div_mul_eq_mul_div,le_div_iff₀ margin]
  linarith

theorem cost {δ C L : ℝ} (hd : 0 < δ) (hd' : δ < 1) (hc : 0 < C) :
    ∀ᶠ Y : ℝ in atTop,
      C * (⌊Y⌋₊ : ℝ)^(1-δ) + 2 ≤ (C+2)*Y / Real.log Y ^ L := by
  have ho := (isLittleO_log_rpow_rpow_atTop L hd).bound one_pos
  filter_upwards [ho,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with Y h hy hx
  have hp : 0 < Y := zero_lt_one.trans_le hy
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul] at h
  have hs := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hp.le) (sub_nonneg.mpr hd'.le)
  have ht := Real.one_le_rpow hy (sub_nonneg.mpr hd'.le)
  have he : Y^(1-δ)*Y^δ = Y := by rw [← Real.rpow_add hp,sub_add_cancel,Real.rpow_one]
  calc
    _ ≤ (C+2)*Y^(1-δ) := by nlinarith
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity),mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq he) (by positivity)

theorem full_lower (h : Input) : FullLower := by
  obtain ⟨δ,C,hd,hd',hc,X₀,h⟩ := h
  refine ⟨2/(2*J-tau), div_pos (by norm_num) margin,?_⟩
  intro L _
  refine ⟨C+2,by positivity,?_⟩
  filter_upwards [cost (L := L) hd hd' hc,eventually_ge_atTop (X₀:ℝ)] with Y hcost hy
  let X := ⌊Y⌋₊
  have hx : X₀ ≤ X := Nat.le_floor hy
  refine ⟨insert X (insert (2*X+1) (bad X)),?_,?_⟩
  · have hu : (insert X (insert (2*X+1) (bad X))).card ≤ (bad X).card + 2 := by
      have := card_insert_le X (insert (2*X+1) (bad X))
      have := card_insert_le (2*X+1) (bad X)
      omega
    exact (show ((insert X (insert (2*X+1) (bad X))).card:ℝ) ≤ ((bad X).card:ℝ)+2
      by exact_mod_cast hu).trans ((add_le_add (h X hx) le_rfl).trans hcost)
  · intro N hn hb
    obtain ⟨_,he,hl,hu⟩ := mem_filter.mp hn
    simp only [mem_insert,not_or] at hb
    have hp : 0 ≤ Y := (Nat.cast_nonneg _).trans hy
    have hl' : X ≤ N := by exact_mod_cast (Nat.floor_le hp).trans hl
    have he' : Y < (X:ℝ)+1 := Nat.lt_floor_add_one _
    have hu' : N < 2*X+2 := by exact_mod_cast (by linarith : (N:ℝ) < 2*X+2)
    exact good (mem_Ioc.mpr ⟨by omega,by omega⟩) he hb.2.2

theorem quantitative_of_input {K : ℕ} (hK : 0 < K) (ha : ArcEstimates K)
    (h : Input) : QuantitativeObstruction K :=
  quantitative_of_lower hK ha (lower_reference (full_lower h))

end FixedLayers.Balanced
