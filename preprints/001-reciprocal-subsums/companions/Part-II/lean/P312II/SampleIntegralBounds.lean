module
public import P312II.SamplePointwise
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
open scoped BigOperators Classical
open MeasureTheory Set
namespace P312II
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

def bumpNearD : ℝ := Classical.choose exists_near_zero_bumpFT

lemma bumpNearD_pos : 0 < bumpNearD := (Classical.choose_spec exists_near_zero_bumpFT).1

lemma bumpNearD_spec {u : ℝ} (hu : |u| ≤ bumpNearD) :
    (1 / 2 : ℝ) ≤ (bumpFT u).re :=
  (Classical.choose_spec exists_near_zero_bumpFT).2 u hu

lemma abs_sampleWeight_le_sampleFS (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (S : Fin m ↪ PCols P) (t : ℝ) :
    |sampleWeight P x T m J S t| ≤ sampleFS P x T m J S (2 * Real.pi * t) := by
  unfold sampleWeight
  have h0 := sampleFS_nonneg P x T m J S (2 * Real.pi * t)
  rw [abs_mul, abs_of_nonneg h0]
  have hre : |(Complex.exp (Complex.ofReal (2 * Real.pi * t *
      sampleDelta P T m (embRange P S)) * Complex.I) *
      bumpFT (Real.exp (-x) * t)).re| ≤ 1 := by
    calc _ ≤ ‖Complex.exp (Complex.ofReal (2 * Real.pi * t *
          sampleDelta P T m (embRange P S)) * Complex.I) *
          bumpFT (Real.exp (-x) * t)‖ := Complex.abs_re_le_norm _
      _ = ‖bumpFT (Real.exp (-x) * t)‖ := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      _ ≤ 1 := bumpFT_norm_le_one _
  calc sampleFS P x T m J S (2 * Real.pi * t) * _
      ≤ sampleFS P x T m J S (2 * Real.pi * t) * 1 :=
        mul_le_mul_of_nonneg_left hre h0
    _ = sampleFS P x T m J S (2 * Real.pi * t) := mul_one _

lemma sample_H_integral_small_lower (P : Finset ℕ) (x : ℝ) (T m J U : ℕ)
    (hA : (1 / 10 : ℝ) ≤ 2 * (U : ℝ) + 1)
    (hwnonneg : ∀ (S : Fin m ↪ PCols P) (t : ℝ), t ∈ Icc (0 : ℝ) (2 * (U : ℝ) + 1) →
      0 ≤ sampleWeight P x T m J S t)
    (hwge : ∀ (S : Fin m ↪ PCols P) (t : ℝ), t ∈ Icc (0 : ℝ) (1 / 10) →
      (1 / 8 : ℝ) ≤ sampleWeight P x T m J S t) :
    (Fintype.card (Fin m ↪ PCols P) : ℝ) / 80 ≤
      ∫ t in Icc (0 : ℝ) (2 * (U : ℝ) + 1),
        ∑ S : Fin m ↪ PCols P, sampleWeight P x T m J S t := by
  let FS : ℝ → ℝ := fun t => ∑ S : Fin m ↪ PCols P, sampleWeight P x T m J S t
  have hInt : Integrable FS := by
    exact integrable_finsetSum Finset.univ (fun S _ => sampleWeight_integrable P x T m J S)
  have hsmallInt : IntegrableOn FS (Icc (0 : ℝ) (1 / 10)) := hInt.integrableOn
  have hlargeInt : IntegrableOn FS (Icc (0 : ℝ) (2 * (U : ℝ) + 1)) := hInt.integrableOn
  have hnonneg_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) (2 * (U : ℝ) + 1)), (0 : ℝ) ≤ FS t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    dsimp only [FS]
    exact Finset.sum_nonneg (fun S _ => hwnonneg S t ht)
  have hsubset : Icc (0 : ℝ) (1 / 10) ≤ᵐ[volume] Icc (0 : ℝ) (2 * (U : ℝ) + 1) := by
    filter_upwards with t ht
    exact ⟨ht.1, ht.2.trans hA⟩
  have hmono : (∫ t in Icc (0 : ℝ) (1 / 10), FS t) ≤
      ∫ t in Icc (0 : ℝ) (2 * (U : ℝ) + 1), FS t := by
    exact setIntegral_mono_set hlargeInt hnonneg_ae hsubset
  have hpoint : ∀ t ∈ Icc (0 : ℝ) (1 / 10),
      (Fintype.card (Fin m ↪ PCols P) : ℝ) * (1 / 8) ≤ FS t := by
    intro t ht
    dsimp only [FS]
    calc (Fintype.card (Fin m ↪ PCols P) : ℝ) * (1 / 8)
        = ∑ _S : Fin m ↪ PCols P, (1 / 8 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ S : Fin m ↪ PCols P, sampleWeight P x T m J S t := by
          exact Finset.sum_le_sum (fun S _ => hwge S t ht)
  have hconstInt : IntegrableOn (fun _ : ℝ => (Fintype.card (Fin m ↪ PCols P) : ℝ) * (1 / 8))
      (Icc (0 : ℝ) (1 / 10)) := by
    exact integrableOn_const (C := (Fintype.card (Fin m ↪ PCols P) : ℝ) * (1 / 8))
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (by finiteness)
  have hsmall : (∫ t in Icc (0 : ℝ) (1 / 10),
      (Fintype.card (Fin m ↪ PCols P) : ℝ) * (1 / 8)) ≤
      ∫ t in Icc (0 : ℝ) (1 / 10), FS t := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_Icc ?_
    · exact hconstInt
    · exact hsmallInt
    · exact hpoint
  have hconst : (∫ t in Icc (0 : ℝ) (1 / 10),
      (Fintype.card (Fin m ↪ PCols P) : ℝ) * (1 / 8)) =
      (Fintype.card (Fin m ↪ PCols P) : ℝ) / 80 := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc]
    norm_num
    ring
  rw [hconst] at hsmall
  exact hsmall.trans hmono

lemma sample_H_remainder_neg_lower (P : Finset ℕ) (x : ℝ) (T m J U : ℕ)
    (hA0 : (0 : ℝ) ≤ 2 * (U : ℝ) + 1)
    (hAa : 2 * (U : ℝ) + 1 ≤ Real.exp (3 * x))
    (hzero : (∫ t in Ioi (0 : ℝ),
        ∑ S : Fin m ↪ PCols P, sampleWeight P x T m J S t) = 0)
    (hsmall : (Fintype.card (Fin m ↪ PCols P) : ℝ) / 80 ≤
      ∫ t in Icc (0 : ℝ) (2 * (U : ℝ) + 1),
        ∑ S : Fin m ↪ PCols P, sampleWeight P x T m J S t)
    (htail : |∫ t in Ioi (Real.exp (3 * x)),
        ∑ S : Fin m ↪ PCols P, sampleWeight P x T m J S t| ≤
      (Fintype.card (Fin m ↪ PCols P) : ℝ) * (bumpFTEnergy * Real.exp (-x)))
    (hE : bumpFTEnergy * Real.exp (-x) ≤ 1 / 160) :
    (Fintype.card (Fin m ↪ PCols P) : ℝ) / 160 ≤
      -(∫ t in Ioc (2 * (U : ℝ) + 1) (Real.exp (3 * x)),
        ∑ S : Fin m ↪ PCols P, sampleWeight P x T m J S t) := by
  let F : ℝ → ℝ := fun t => ∑ S : Fin m ↪ PCols P, sampleWeight P x T m J S t
  let A : ℝ := 2 * (U : ℝ) + 1
  let a : ℝ := Real.exp (3 * x)
  let N : ℝ := Fintype.card (Fin m ↪ PCols P)
  have hInt : Integrable F := by
    exact integrable_finsetSum Finset.univ (fun S _ => sampleWeight_integrable P x T m J S)
  have hfIoi0 : IntegrableOn F (Ioi (0 : ℝ)) := hInt.integrableOn
  have hfA : IntegrableOn F (Ioi A) := by
    apply hfIoi0.mono_set
    intro t ht
    have : (0 : ℝ) < A := by linarith [hA0]
    exact lt_trans this ht
  have hdisj1 : Disjoint (Ioc (0 : ℝ) A) (Ioi A) := Set.Ioc_disjoint_Ioi_same
  have hunion1 : Ioc (0 : ℝ) A ∪ Ioi A = Ioi (0 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi hA0
  have hsplit1 : (∫ t in Ioi (0 : ℝ), F t) =
      (∫ t in Ioc (0 : ℝ) A, F t) + (∫ t in Ioi A, F t) := by
    rw [← hunion1]
    exact setIntegral_union hdisj1 measurableSet_Ioi (hfIoi0.mono_set Ioc_subset_Ioi_self) hfA
  have hI1 : N / 80 ≤ ∫ t in Ioc (0 : ℝ) A, F t := by
    rw [← integral_Icc_eq_integral_Ioc]
    exact hsmall
  have hsplit2 : (∫ t in Ioi A, F t) =
      (∫ t in Ioc A a, F t) + (∫ t in Ioi a, F t) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hAa]
    exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hfA.mono_set Ioc_subset_Ioi_self) (hfA.mono_set (Set.Ioi_subset_Ioi hAa))
  have hzero' : (∫ t in Ioi (0 : ℝ), F t) = 0 := by simpa [F] using hzero
  have hI1 : N / 80 ≤ ∫ t in Ioc (0 : ℝ) A, F t := by
    rw [← integral_Icc_eq_integral_Ioc]
    simpa [F,N,A] using hsmall
  have hIoiA : (∫ t in Ioi A, F t) = -(∫ t in Ioc (0 : ℝ) A, F t) := by
    linarith [hzero', hsplit1]
  have htail' : |∫ t in Ioi a, F t| ≤ N * (bumpFTEnergy * Real.exp (-x)) := by
    simpa [F,N,a] using htail
  have hI3low : -(N * (bumpFTEnergy * Real.exp (-x))) ≤ ∫ t in Ioi a, F t :=
    (abs_le.mp htail').1
  have hI2upper : (∫ t in Ioc A a, F t) ≤
      -(N / 80) + N * (bumpFTEnergy * Real.exp (-x)) := by
    linarith [hsplit2, hI1, hIoiA, hI3low]
  have hneg : N / 80 - N * (bumpFTEnergy * Real.exp (-x)) ≤
      -(∫ t in Ioc A a, F t) := by linarith
  have hNe : N * (bumpFTEnergy * Real.exp (-x)) ≤ N * (1 / 160) :=
    mul_le_mul_of_nonneg_left hE (by positivity)
  have hN1 : N * (1 / 160) = N / 160 := by ring
  linarith

end
end P312II