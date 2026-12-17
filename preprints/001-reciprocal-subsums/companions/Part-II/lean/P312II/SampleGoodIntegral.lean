module

public import P312II.SampleBad
public import P312II.SampleIntegralBounds

@[expose] public section

open scoped BigOperators Classical
open MeasureTheory Set

namespace P312II

noncomputable section

set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

lemma sample_F_integral_lower
    (P : Finset ℕ) (x : ℝ) (T m J U : ℕ)
    (hA0 : (0 : ℝ) ≤ 2 * (U : ℝ) + 1)
    (hAa : 2 * (U : ℝ) + 1 ≤ Real.exp (3 * x))
    (hzero : (∫ t in Ioi (0 : ℝ), ∑ S : Fin m ↪ PCols P,
        sampleWeight P x T m J S t) = 0)
    (hsmall : (Fintype.card (Fin m ↪ PCols P) : ℝ) / 80 ≤
      ∫ t in Icc (0 : ℝ) (2 * (U : ℝ) + 1), ∑ S : Fin m ↪ PCols P,
        sampleWeight P x T m J S t)
    (htail : |∫ t in Ioi (Real.exp (3 * x)), ∑ S : Fin m ↪ PCols P,
        sampleWeight P x T m J S t| ≤
      (Fintype.card (Fin m ↪ PCols P) : ℝ) * (bumpFTEnergy * Real.exp (-x)))
    (hE : bumpFTEnergy * Real.exp (-x) ≤ 1 / 160) :
    (Fintype.card (Fin m ↪ PCols P) : ℝ) / 160 ≤
      ∫ t in Ioc (2 * (U : ℝ) + 1) (Real.exp (3 * x)), ∑ S : Fin m ↪ PCols P,
        sampleFS P x T m J S (2 * Real.pi * t) := by
  let N : ℝ := Fintype.card (Fin m ↪ PCols P)
  let F : ℝ → ℝ := fun t => ∑ S : Fin m ↪ PCols P, sampleFS P x T m J S (2 * Real.pi * t)
  let H : ℝ → ℝ := fun t => ∑ S : Fin m ↪ PCols P, sampleWeight P x T m J S t
  have hlow := sample_H_remainder_neg_lower P x T m J U hA0 hAa hzero hsmall htail hE
  have hsumabs : ∀ t : ℝ, |H t| ≤ F t := by
    intro t
    calc |H t| = |∑ S : Fin m ↪ PCols P, sampleWeight P x T m J S t| := rfl
      _ ≤ ∑ S : Fin m ↪ PCols P, |sampleWeight P x T m J S t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S : Fin m ↪ PCols P, sampleFS P x T m J S (2 * Real.pi * t) := by
          exact Finset.sum_le_sum (fun S _ => abs_sampleWeight_le_sampleFS P x T m J S t)
      _ = F t := rfl
  have hHInt : IntegrableOn H (Ioc (2 * (U : ℝ) + 1) (Real.exp (3 * x))) := by
    exact (integrable_finsetSum Finset.univ
      (fun S _ => sampleWeight_integrable P x T m J S)).integrableOn
  have hFcont : Continuous F := by
    apply continuous_finsetSum
    intro S hS
    exact (continuous_sampleFS P x T m J S).comp (continuous_const.mul continuous_id)
  have hFInt : IntegrableOn F (Ioc (2 * (U : ℝ) + 1) (Real.exp (3 * x))) :=
    hFcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hpoint : ∀ t ∈ Ioc (2 * (U : ℝ) + 1) (Real.exp (3 * x)),
      (-F) t ≤ H t := by
    intro t ht
    have hneg := (abs_le.mp (hsumabs t)).1
    simpa using hneg
  have hnegint : (∫ t in Ioc (2 * (U : ℝ) + 1) (Real.exp (3 * x)), (-F) t) ≤
      ∫ t in Ioc (2 * (U : ℝ) + 1) (Real.exp (3 * x)), H t := by
    refine setIntegral_mono_on hFInt.neg hHInt measurableSet_Ioc ?_
    exact hpoint
  have hnegval : (∫ t in Ioc (2 * (U : ℝ) + 1) (Real.exp (3 * x)), (-F) t) =
      -(∫ t in Ioc (2 * (U : ℝ) + 1) (Real.exp (3 * x)), F t) := by
    exact integral_neg (f := F) (μ := volume.restrict
      (Ioc (2 * (U : ℝ) + 1) (Real.exp (3 * x))))
  rw [hnegval] at hnegint
  linarith

def badFloorSet (P : Finset ℕ) (x : ℝ) (U : ℕ) : Set ℝ :=
  ⋃ q ∈ ((Finset.range (Nat.floor (Real.exp (3 * x)) + 1)).filter
      (fun q => ∃ p ∈ P, U < (ZMod.valMinAbs (q : ZMod p)).natAbs)),
    Ico (q : ℝ) ((q : ℝ) + 1)

lemma measurableSet_badFloorSet (P : Finset ℕ) (x : ℝ) (U : ℕ) :
    MeasurableSet (badFloorSet P x U) := by
  unfold badFloorSet
  apply MeasurableSet.iUnion
  intro q
  by_cases hq : q ∈ (Finset.range (Nat.floor (Real.exp (3 * x)) + 1)).filter
      (fun q => ∃ p ∈ P, U < (ZMod.valMinAbs (q : ZMod p)).natAbs)
  · simp [hq]
  · simp [hq]

lemma volume_badFloorSet_le (P : Finset ℕ) (x : ℝ) (U : ℕ) :
    volume (badFloorSet P x U) ≤
      ((Nat.floor (Real.exp (3 * x)) + 1 : ℕ) : ENNReal) := by
  let Bq : Finset ℕ := (Finset.range (Nat.floor (Real.exp (3 * x)) + 1)).filter
      (fun q => ∃ p ∈ P, U < (ZMod.valMinAbs (q : ZMod p)).natAbs)
  have h1 : volume (badFloorSet P x U) ≤ ∑ q ∈ Bq, volume (Ico (q : ℝ) ((q : ℝ) + 1)) := by
    exact measure_biUnion_finset_le Bq (fun q : ℕ => Ico (q : ℝ) ((q : ℝ) + 1))
  have h2 : (∑ q ∈ Bq, volume (Ico (q : ℝ) ((q : ℝ) + 1))) = (Bq.card : ENNReal) := by
    have hterm : ∀ q ∈ Bq, volume (Ico (q : ℝ) ((q : ℝ) + 1)) = (1 : ENNReal) := by
      intro q hq
      rw [Real.volume_Ico]
      norm_num
    rw [Finset.sum_congr rfl hterm]
    simp
  have h3 : (Bq.card : ENNReal) ≤ ((Nat.floor (Real.exp (3 * x)) + 1 : ℕ) : ENNReal) := by
    have hcardN : Bq.card ≤ Nat.floor (Real.exp (3 * x)) + 1 := by
      dsimp only [Bq]
      exact (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast hcardN
  rw [h2] at h1
  exact h1.trans (by simpa using h3)

lemma sample_F_good_integral_lower
    (P : Finset ℕ) (x : ℝ) (T m J U : ℕ)
    (hA0 : (0 : ℝ) ≤ 2 * (U : ℝ) + 1)
    (hAa : 2 * (U : ℝ) + 1 ≤ Real.exp (3 * x))
    (hzero : (∫ t in Ioi (0 : ℝ), ∑ S : Fin m ↪ PCols P,
        sampleWeight P x T m J S t) = 0)
    (hsmall : (Fintype.card (Fin m ↪ PCols P) : ℝ) / 80 ≤
      ∫ t in Icc (0 : ℝ) (2 * (U : ℝ) + 1), ∑ S : Fin m ↪ PCols P,
        sampleWeight P x T m J S t)
    (htail : |∫ t in Ioi (Real.exp (3 * x)), ∑ S : Fin m ↪ PCols P,
        sampleWeight P x T m J S t| ≤
      (Fintype.card (Fin m ↪ PCols P) : ℝ) * (bumpFTEnergy * Real.exp (-x)))
    (hE : bumpFTEnergy * Real.exp (-x) ≤ 1 / 160)
    (hD : 0 < sampleD x T) (hpos : ∀ p ∈ P, 0 < p)
    (hU2 : ∀ p ∈ P, 2 * U < p)
    (hDU : (sampleD x T : ℝ) ≤ (U : ℝ) - 1)
    (hBadsmall : (Fintype.card (Fin m ↪ PCols P) : ℝ) * (1 / 4 : ℝ) ^ J *
        ((Nat.floor (Real.exp (3 * x)) + 1 : ℕ) : ℝ) <
      (Fintype.card (Fin m ↪ PCols P) : ℝ) / 320) :
    (Fintype.card (Fin m ↪ PCols P) : ℝ) / 320 ≤
      ∫ t in Ioc (2 * (U : ℝ) + 1) (Real.exp (3 * x)) \ badFloorSet P x U,
        ∑ S : Fin m ↪ PCols P, sampleFS P x T m J S (2 * Real.pi * t) := by
  let N : ℝ := Fintype.card (Fin m ↪ PCols P)
  let F : ℝ → ℝ := fun t => ∑ S : Fin m ↪ PCols P, sampleFS P x T m J S (2 * Real.pi * t)
  let A : ℝ := 2 * (U : ℝ) + 1
  let B : ℝ := Real.exp (3 * x)
  have hFlow := sample_F_integral_lower P x T m J U hA0 hAa hzero hsmall htail hE
  have hFcont : Continuous F := by
    apply continuous_finsetSum
    intro S hS
    exact (continuous_sampleFS P x T m J S).comp (continuous_const.mul continuous_id)
  have hFint : IntegrableOn F (Ioc A B) := hFcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let Sbad : Set ℝ := badFloorSet P x U
  have hSbadm : MeasurableSet Sbad := measurableSet_badFloorSet P x U
  have hIbadm : MeasurableSet (Ioc A B ∩ Sbad) := measurableSet_Ioc.inter hSbadm
  have hvol : volume Sbad ≤ ((Nat.floor (Real.exp (3 * x)) + 1 : ℕ) : ENNReal) :=
    volume_badFloorSet_le P x U
  have hpointbad : ∀ t ∈ Ioc A B ∩ Sbad, F t ≤ N * (1 / 4 : ℝ) ^ J := by
    intro t ht
    have htB : t ∈ badFloorSet P x U := ht.2
    simp only [badFloorSet, mem_iUnion, mem_Ico] at htB
    rcases htB with ⟨q, hq, htq⟩
    have hqB : q ∈ (Finset.range (Nat.floor (Real.exp (3 * x)) + 1)).filter
        (fun q => ∃ p ∈ P, U < (ZMod.valMinAbs (q : ZMod p)).natAbs) := hq
    have hqprop : ∃ p ∈ P, U < (ZMod.valMinAbs (q : ZMod p)).natAbs :=
      (Finset.mem_filter.mp hqB).2
    have ht0 : (0 : ℝ) ≤ t := le_trans (by exact_mod_cast Nat.zero_le q) htq.1
    have hfloor : Nat.floor t = q := (Nat.floor_eq_iff ht0).mpr ⟨htq.1, by simpa using htq.2⟩
    have hbadfloor : ∃ p ∈ P, U < (ZMod.valMinAbs ((Nat.floor t : ℕ) : ZMod p)).natAbs := by
      simpa [hfloor] using hqprop
    have hfs : ∀ S : Fin m ↪ PCols P,
        sampleFS P x T m J S (2 * Real.pi * t) ≤ (1 / 4 : ℝ) ^ J := by
      intro S
      exact sampleFS_le_pow_of_bad hD hpos hU2 hDU ht0 hbadfloor S
    calc F t = ∑ S : Fin m ↪ PCols P, sampleFS P x T m J S (2 * Real.pi * t) := rfl
      _ ≤ ∑ _S : Fin m ↪ PCols P, (1 / 4 : ℝ) ^ J :=
          Finset.sum_le_sum (fun S _ => hfs S)
      _ = (Fintype.card (Fin m ↪ PCols P) : ℝ) * (1 / 4 : ℝ) ^ J := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = N * (1 / 4 : ℝ) ^ J := rfl
  have hFbadInt : IntegrableOn F (Ioc A B ∩ Sbad) := hFint.mono_set inter_subset_left
  have hIocvol : volume (Ioc A B) ≠ ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hconstIoc : IntegrableOn (fun _ : ℝ => N * (1 / 4 : ℝ) ^ J) (Ioc A B) := by
    refine integrableOn_const (C := N * (1 / 4 : ℝ) ^ J) ?_ ?_
    · exact hIocvol
    · finiteness
  have hconstBad : IntegrableOn (fun _ : ℝ => N * (1 / 4 : ℝ) ^ J) (Ioc A B ∩ Sbad) :=
    hconstIoc.mono_set inter_subset_left
  have hbadIntLe : (∫ t in Ioc A B ∩ Sbad, F t) ≤
      ∫ t in Ioc A B ∩ Sbad, (fun _ : ℝ => N * (1 / 4 : ℝ) ^ J) t := by
    refine setIntegral_mono_on hFbadInt hconstBad hIbadm ?_
    intro t ht
    exact hpointbad t ht
  have hvolSbadfin : volume Sbad ≠ ⊤ := by
    exact ne_top_of_le_ne_top (by simp) hvol
  have hrealInter : volume.real (Ioc A B ∩ Sbad) ≤
      ((Nat.floor (Real.exp (3 * x)) + 1 : ℕ) : ℝ) := by
    calc volume.real (Ioc A B ∩ Sbad) ≤ volume.real Sbad :=
        measureReal_mono inter_subset_right hvolSbadfin
      _ ≤ ((Nat.floor (Real.exp (3 * x)) + 1 : ℕ) : ℝ) := by
        rw [Measure.real]
        exact ENNReal.toReal_mono (by simp) hvol
  have hconstVal : (∫ t in Ioc A B ∩ Sbad, (fun _ : ℝ => N * (1 / 4 : ℝ) ^ J) t) =
      volume.real (Ioc A B ∩ Sbad) • (N * (1 / 4 : ℝ) ^ J) := by
    exact setIntegral_const (N * (1 / 4 : ℝ) ^ J)
  have hbadBound : (∫ t in Ioc A B ∩ Sbad, F t) ≤
      N * (1 / 4 : ℝ) ^ J * ((Nat.floor (Real.exp (3 * x)) + 1 : ℕ) : ℝ) := by
    refine hbadIntLe.trans ?_
    rw [hconstVal, smul_eq_mul]
    have hCnonneg : 0 ≤ N * (1 / 4 : ℝ) ^ J := by positivity
    have hm := mul_le_mul_of_nonneg_right hrealInter hCnonneg
    calc volume.real (Ioc A B ∩ Sbad) * (N * (1 / 4 : ℝ) ^ J)
        ≤ ((Nat.floor (Real.exp (3 * x)) + 1 : ℕ) : ℝ) * (N * (1 / 4 : ℝ) ^ J) := hm
      _ = N * (1 / 4 : ℝ) ^ J * ((Nat.floor (Real.exp (3 * x)) + 1 : ℕ) : ℝ) := by ring
  have hsplit := setIntegral_sdiff (s := Ioc A B) (t := Ioc A B ∩ Sbad)
    (f := F) hIbadm hFint inter_subset_left
  have hseteq : Ioc A B \ (Ioc A B ∩ Sbad) = Ioc A B \ Sbad := by
    ext t
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  rw [hseteq] at hsplit
  have hNnonneg : 0 ≤ N := by positivity
  have hmid : (N / 160 : ℝ) - N * (1 / 4 : ℝ) ^ J *
      ((Nat.floor (Real.exp (3 * x)) + 1 : ℕ) : ℝ) ≥ N / 320 := by
    nlinarith [hBadsmall]
  linarith

end

end P312II
