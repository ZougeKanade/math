module
public import P312II.SampleWeight
public import P312II.SampleNearZero2

@[expose] public section
open scoped BigOperators Classical
open MeasureTheory
open Set
namespace P312II
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

lemma exp_phase_norm_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.ofReal θ * Complex.I) - 1‖ ≤ |θ| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
  simpa [mul_comm, Real.norm_eq_abs] using h

lemma re_mul_ge_quarter {θ : ℝ} {w : ℂ} (hw : (1 / 2 : ℝ) ≤ w.re)
    (hwn : ‖w‖ ≤ 1) (hθ : |θ| ≤ 1 / 4) :
    (1 / 4 : ℝ) ≤ (Complex.exp (Complex.ofReal θ * Complex.I) * w).re := by
  have hsub : ‖(Complex.exp (Complex.ofReal θ * Complex.I) - 1) * w‖ ≤ 1 / 4 := by
    rw [norm_mul]
    calc ‖Complex.exp (Complex.ofReal θ * Complex.I) - 1‖ * ‖w‖
        ≤ |θ| * 1 := mul_le_mul (exp_phase_norm_sub_one_le θ) hwn (norm_nonneg w) (abs_nonneg θ)
      _ ≤ 1 / 4 := by linarith
  have habs : |((Complex.exp (Complex.ofReal θ * Complex.I) - 1) * w).re| ≤ 1 / 4 :=
    (Complex.abs_re_le_norm _).trans hsub
  have hlow := (abs_le.mp habs).1
  have hsplit : Complex.exp (Complex.ofReal θ * Complex.I) * w =
      w + (Complex.exp (Complex.ofReal θ * Complex.I) - 1) * w := by ring
  rw [hsplit, Complex.add_re]
  linarith

lemma sampleWeight_nonneg_of_phase (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (S : Fin m ↪ PCols P) {t : ℝ}
    (hphase : |2 * Real.pi * t * sampleDelta P T m (embRange P S)| ≤ 1 / 4)
    (hbf : (1 / 2 : ℝ) ≤ (bumpFT (Real.exp (-x) * t)).re) :
    0 ≤ sampleWeight P x T m J S t := by
  unfold sampleWeight
  have hfs := sampleFS_nonneg P x T m J S (2 * Real.pi * t)
  have hre := re_mul_ge_quarter (θ := 2 * Real.pi * t * sampleDelta P T m (embRange P S))
    (w := bumpFT (Real.exp (-x) * t)) hbf (bumpFT_norm_le_one _) hphase
  exact mul_nonneg hfs (by linarith)

lemma sampleWeight_ge_eighth {P : Finset ℕ} {x : ℝ} {T m : ℕ}
    (hPcard : P.card = T) (hT : 0 < T) (hm : 0 < m) (hJ : 0 < sampleJ x)
    (hp : ∀ p ∈ P, 0 < p) (S : Fin m ↪ PCols P) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 10)
    (hphase : |2 * Real.pi * t * sampleDelta P T m (embRange P S)| ≤ 1 / 4)
    (hbf : (1 / 2 : ℝ) ≤ (bumpFT (Real.exp (-x) * t)).re) :
    (1 / 8 : ℝ) ≤ sampleWeight P x T m (sampleJ x) S t := by
  unfold sampleWeight
  have hfs := sampleFS_ge_half (x := x) (m := m) hPcard hT hm hJ hp S ht0 ht1
  have hre := re_mul_ge_quarter (θ := 2 * Real.pi * t * sampleDelta P T m (embRange P S))
    (w := bumpFT (Real.exp (-x) * t)) hbf (bumpFT_norm_le_one _) hphase
  have hmul := mul_le_mul hfs hre (by norm_num) (by linarith)
  linarith

lemma sampleWeight_le_sampleFS (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (S : Fin m ↪ PCols P) (t : ℝ) :
    sampleWeight P x T m J S t ≤ sampleFS P x T m J S (2 * Real.pi * t) := by
  unfold sampleWeight
  have h0 := sampleFS_nonneg P x T m J S (2 * Real.pi * t)
  have hznorm : ‖Complex.exp (Complex.ofReal (2 * Real.pi * t *
      sampleDelta P T m (embRange P S)) * Complex.I) *
      bumpFT (Real.exp (-x) * t)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact bumpFT_norm_le_one _
  have hre : (Complex.exp (Complex.ofReal (2 * Real.pi * t *
      sampleDelta P T m (embRange P S)) * Complex.I) *
      bumpFT (Real.exp (-x) * t)).re ≤ 1 := by
    calc _ ≤ |(Complex.exp (Complex.ofReal (2 * Real.pi * t *
            sampleDelta P T m (embRange P S)) * Complex.I) *
            bumpFT (Real.exp (-x) * t)).re| := le_abs_self _
      _ ≤ ‖Complex.exp (Complex.ofReal (2 * Real.pi * t *
            sampleDelta P T m (embRange P S)) * Complex.I) *
            bumpFT (Real.exp (-x) * t)‖ := Complex.abs_re_le_norm _
      _ ≤ 1 := hznorm
  have hm := mul_le_mul_of_nonneg_left hre h0
  simpa using hm

lemma abs_sampleWeight_le_bumpFT (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (S : Fin m ↪ PCols P) (t : ℝ) :
    |sampleWeight P x T m J S t| ≤ ‖bumpFT (Real.exp (-x) * t)‖ := by
  unfold sampleWeight
  have h0 := sampleFS_nonneg P x T m J S (2 * Real.pi * t)
  have h1 := sampleFS_le_one P x T m J S (2 * Real.pi * t)
  rw [abs_mul, abs_of_nonneg h0]
  have hz : |(Complex.exp (Complex.ofReal (2 * Real.pi * t *
      sampleDelta P T m (embRange P S)) * Complex.I) *
      bumpFT (Real.exp (-x) * t)).re| ≤ ‖bumpFT (Real.exp (-x) * t)‖ := by
    calc _ ≤ ‖Complex.exp (Complex.ofReal (2 * Real.pi * t *
          sampleDelta P T m (embRange P S)) * Complex.I) *
          bumpFT (Real.exp (-x) * t)‖ := Complex.abs_re_le_norm _
      _ = ‖bumpFT (Real.exp (-x) * t)‖ := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc sampleFS P x T m J S (2 * Real.pi * t) * _
      ≤ sampleFS P x T m J S (2 * Real.pi * t) * ‖bumpFT (Real.exp (-x) * t)‖ :=
        mul_le_mul_of_nonneg_left hz h0
    _ ≤ 1 * ‖bumpFT (Real.exp (-x) * t)‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖bumpFT (Real.exp (-x) * t)‖ := one_mul _

lemma abs_sampleWeight_tail_integral_le (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (S : Fin m ↪ PCols P) (hx : 0 ≤ x) :
    (∫ t in Ioi (Real.exp (3 * x)), |sampleWeight P x T m J S t|) ≤
      bumpFTEnergy * Real.exp (-x) := by
  have hbpos : 0 < Real.exp (-x) := Real.exp_pos _
  have hminor : IntegrableOn (fun t : ℝ => |sampleWeight P x T m J S t|)
      (Ioi (Real.exp (3 * x))) := (sampleWeight_integrable P x T m J S).abs.integrableOn
  have hmajor : IntegrableOn (fun t : ℝ => ‖bumpFT (Real.exp (-x) * t)‖)
      (Ioi (Real.exp (3 * x))) := by
    exact ((bumpFT_integrable.norm).comp_mul_left' (R := Real.exp (-x))
      (Real.exp_ne_zero _)).integrableOn
  have hmono : (∫ t in Ioi (Real.exp (3 * x)), |sampleWeight P x T m J S t|) ≤
      ∫ t in Ioi (Real.exp (3 * x)), ‖bumpFT (Real.exp (-x) * t)‖ := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi ?_
    · exact hminor
    · exact hmajor
    · intro t _ht
      exact abs_sampleWeight_le_bumpFT P x T m J S t
  have hbase : (∫ t in Ioi (Real.exp (3 * x)), ‖bumpFT (Real.exp (-x) * t)‖) ≤
      bumpFTEnergy * Real.exp (-x) := by
    have hscale := integral_comp_mul_left_Ioi (g := fun u : ℝ => ‖bumpFT u‖)
      (a := Real.exp (3 * x)) (b := Real.exp (-x)) hbpos
    rw [hscale]
    have hprod : Real.exp (-x) * Real.exp (3 * x) = Real.exp (2 * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hinv : (Real.exp (-x))⁻¹ = Real.exp x := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [hprod, hinv, smul_eq_mul]
    have hT1 : (1 : ℝ) ≤ Real.exp (2 * x) := by
      simpa using Real.one_le_exp (show (0 : ℝ) ≤ 2 * x by linarith)
    have htail := bumpFT_tail_bound (T := Real.exp (2 * x)) hT1
    have hmul := mul_le_mul_of_nonneg_left htail (Real.exp_pos x).le
    refine hmul.trans (le_of_eq ?_)
    have hsq : Real.exp (2 * x) = Real.exp x * Real.exp x := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsq, Real.exp_neg]
    field_simp [Real.exp_ne_zero]
  exact hmono.trans hbase

lemma sampleWeight_sum_tail_integral_le (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (hx : 0 ≤ x) :
    |∫ t in Ioi (Real.exp (3 * x)), ∑ S : Fin m ↪ PCols P,
      sampleWeight P x T m J S t| ≤
      (Fintype.card (Fin m ↪ PCols P) : ℝ) * (bumpFTEnergy * Real.exp (-x)) := by
  have hIntSum : Integrable (fun t : ℝ => ∑ S : Fin m ↪ PCols P,
      sampleWeight P x T m J S t) :=
    integrable_finsetSum Finset.univ (fun S _ => sampleWeight_integrable P x T m J S)
  have hIntTerm : Integrable (fun t : ℝ => ∑ S : Fin m ↪ PCols P,
      |sampleWeight P x T m J S t|) :=
    integrable_finsetSum Finset.univ
      (fun S _ => (sampleWeight_integrable P x T m J S).abs)
  have h1 : |∫ t in Ioi (Real.exp (3 * x)), ∑ S : Fin m ↪ PCols P,
      sampleWeight P x T m J S t| ≤
      ∫ t in Ioi (Real.exp (3 * x)), |∑ S : Fin m ↪ PCols P,
        sampleWeight P x T m J S t| :=
    abs_integral_le_integral_abs
  have h2 : (∫ t in Ioi (Real.exp (3 * x)), |∑ S : Fin m ↪ PCols P,
      sampleWeight P x T m J S t|) ≤
      ∫ t in Ioi (Real.exp (3 * x)), ∑ S : Fin m ↪ PCols P,
        |sampleWeight P x T m J S t| := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi ?_
    · exact hIntSum.abs.integrableOn
    · exact hIntTerm.integrableOn
    · intro t _ht
      exact Finset.abs_sum_le_sum_abs _ _
  have h3 : (∫ t in Ioi (Real.exp (3 * x)), ∑ S : Fin m ↪ PCols P,
      |sampleWeight P x T m J S t|) =
      ∑ S : Fin m ↪ PCols P, ∫ t in Ioi (Real.exp (3 * x)),
        |sampleWeight P x T m J S t| := by
    rw [integral_finsetSum (μ := volume.restrict (Ioi (Real.exp (3 * x)))) Finset.univ
      (fun S _ => (sampleWeight_integrable P x T m J S).abs.integrableOn)]
  have h4 : (∑ S : Fin m ↪ PCols P, ∫ t in Ioi (Real.exp (3 * x)),
      |sampleWeight P x T m J S t|) ≤
      ∑ S : Fin m ↪ PCols P, bumpFTEnergy * Real.exp (-x) := by
    exact Finset.sum_le_sum (fun S _ => abs_sampleWeight_tail_integral_le P x T m J S hx)
  have h5 : (∑ S : Fin m ↪ PCols P, bumpFTEnergy * Real.exp (-x)) =
      (Fintype.card (Fin m ↪ PCols P) : ℝ) * (bumpFTEnergy * Real.exp (-x)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc |∫ t in Ioi (Real.exp (3 * x)), ∑ S : Fin m ↪ PCols P,
      sampleWeight P x T m J S t|
      ≤ ∫ t in Ioi (Real.exp (3 * x)), |∑ S : Fin m ↪ PCols P,
        sampleWeight P x T m J S t| := h1
    _ ≤ ∫ t in Ioi (Real.exp (3 * x)), ∑ S : Fin m ↪ PCols P,
        |sampleWeight P x T m J S t| := h2
    _ = ∑ S : Fin m ↪ PCols P, ∫ t in Ioi (Real.exp (3 * x)),
        |sampleWeight P x T m J S t| := h3
    _ ≤ ∑ S : Fin m ↪ PCols P, bumpFTEnergy * Real.exp (-x) := h4
    _ = (Fintype.card (Fin m ↪ PCols P) : ℝ) * (bumpFTEnergy * Real.exp (-x)) := h5

end
end P312II