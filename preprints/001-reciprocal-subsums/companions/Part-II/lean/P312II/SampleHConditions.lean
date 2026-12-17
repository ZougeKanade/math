module

public import P312II.SampleGoodIntegral
public import P312II.SampleLegality

@[expose] public section

open scoped BigOperators Classical
open MeasureTheory Set

namespace P312II

noncomputable section

set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

lemma sample_H_conditions
    (P : Finset ℕ) (A : Multiset ℕ) (x y R : ℝ) (T m J U : ℕ)
    (hBad : P312.Bad x A)
    (hPcard : P.card = T) (hT : 0 < T) (hm : 0 < m)
    (hJ : J = sampleJ x) (hJpos : 0 < sampleJ x)
    (hPpos : ∀ p ∈ P, 0 < p)
    (hp_exp : ∀ p ∈ P, Real.exp y ≤ (p : ℝ))
    (hparlow : Real.exp (-y) < 3 / (8 * (T : ℝ)))
    (hparup : 5 / (8 * (T : ℝ)) + 5 / (8 * (m : ℝ)) + Real.exp (-y) ≤ 2 / R)
    (hwt : ∀ p ∈ P, 2 / R ≤ (A.count p : ℝ) / (p : ℝ))
    (hA10 : (1 / 10 : ℝ) ≤ 2 * (U : ℝ) + 1)
    (hphaseA : 2 * Real.pi * (2 * (U : ℝ) + 1) * (T : ℝ) * Real.exp (-y) ≤ 1 / 4)
    (hbfA : Real.exp (-x) * (2 * (U : ℝ) + 1) ≤ bumpNearD)
    (hx0 : 0 ≤ x) :
    ((∫ t in Ioi (0 : ℝ), ∑ S : Fin m ↪ PCols P,
        sampleWeight P x T m J S t) = 0) ∧
    ((Fintype.card (Fin m ↪ PCols P) : ℝ) / 80 ≤
      ∫ t in Icc (0 : ℝ) (2 * (U : ℝ) + 1), ∑ S : Fin m ↪ PCols P,
        sampleWeight P x T m J S t) ∧
    (|∫ t in Ioi (Real.exp (3 * x)), ∑ S : Fin m ↪ PCols P,
        sampleWeight P x T m J S t| ≤
      (Fintype.card (Fin m ↪ PCols P) : ℝ) * (bumpFTEnergy * Real.exp (-x))) := by
  subst J
  have hcnt : ∀ (S : Fin m ↪ PCols P) (ω : SampleDom P x T m (sampleJ x))
      (p : PCols P), 0 ≤ sampleCount P x T m (sampleJ x) S ω p ∧
        sampleCount P x T m (sampleJ x) S ω p ≤ (A.count p.val : ℤ) := by
    intro S ω p
    have h := sampleCount_bounds (S := S) (ω := ω) (A := A) p rfl hJpos hT hm (hPpos p.val p.2)
      (hp_exp p.val p.2) hparlow hparup (hwt p.val p.2)
    exact ⟨h.1, h.2.1⟩
  have hzb : ∀ (S : Fin m ↪ PCols P) (ω : SampleDom P x T m (sampleJ x)),
      bumpF (Real.exp x * (sampleX P x T m (sampleJ x) S ω - 1)) = 0 := by
    intro S ω
    exact sample_bump_eq_zero hBad (fun p => (hcnt S ω p).1)
      (fun p => (hcnt S ω p).2)
  have hzero := sample_weight_sum_integral_Ioi_zero P x T m (sampleJ x) hPpos hzb
  have hDelta : ∀ S : Fin m ↪ PCols P,
      |sampleDelta P T m (embRange P S)| ≤ (T : ℝ) * Real.exp (-y) := by
    intro S
    have hb := sample_delta_bounds hPcard (card_embRange P S)
      (embRange_subset P S) hT hm hp_exp
    exact abs_le.mpr ⟨by simpa [neg_mul] using hb.1, hb.2⟩
  have hphaseS : ∀ (S : Fin m ↪ PCols P) (t : ℝ), 0 ≤ t →
      t ≤ 2 * (U : ℝ) + 1 →
      |2 * Real.pi * t * sampleDelta P T m (embRange P S)| ≤ 1 / 4 := by
    intro S t ht0 htA
    have hd := hDelta S
    have h1 : 0 ≤ 2 * Real.pi * t := by positivity
    calc |2 * Real.pi * t * sampleDelta P T m (embRange P S)|
        = (2 * Real.pi * t) * |sampleDelta P T m (embRange P S)| := by
            rw [abs_mul, abs_of_nonneg h1]
      _ ≤ (2 * Real.pi * (2 * (U : ℝ) + 1)) * ((T : ℝ) * Real.exp (-y)) := by
            exact mul_le_mul (by nlinarith [htA, Real.pi_pos]) hd (abs_nonneg _)
              (by positivity)
      _ = 2 * Real.pi * (2 * (U : ℝ) + 1) * (T : ℝ) * Real.exp (-y) := by ring
      _ ≤ 1 / 4 := hphaseA
  have hbfGen : ∀ t : ℝ, 0 ≤ t → t ≤ 2 * (U : ℝ) + 1 →
      (1 / 2 : ℝ) ≤ (bumpFT (Real.exp (-x) * t)).re := by
    intro t ht0 htA
    apply bumpNearD_spec
    have harg0 : 0 ≤ Real.exp (-x) * t := by positivity
    rw [abs_of_nonneg harg0]
    exact (mul_le_mul_of_nonneg_left htA (Real.exp_pos (-x)).le).trans hbfA
  have hwnonneg : ∀ (S : Fin m ↪ PCols P) (t : ℝ),
      t ∈ Icc (0 : ℝ) (2 * (U : ℝ) + 1) →
      0 ≤ sampleWeight P x T m (sampleJ x) S t := by
    intro S t ht
    exact sampleWeight_nonneg_of_phase P x T m (sampleJ x) S
      (hphaseS S t ht.1 ht.2) (hbfGen t ht.1 ht.2)
  have hwge : ∀ (S : Fin m ↪ PCols P) (t : ℝ),
      t ∈ Icc (0 : ℝ) (1 / 10) → (1 / 8 : ℝ) ≤ sampleWeight P x T m (sampleJ x) S t := by
    intro S t ht
    have htA : t ≤ 2 * (U : ℝ) + 1 := ht.2.trans hA10
    exact sampleWeight_ge_eighth hPcard hT hm hJpos hPpos S ht.1 ht.2
      (hphaseS S t ht.1 htA) (hbfGen t ht.1 htA)
  have hsmall := sample_H_integral_small_lower P x T m (sampleJ x) U hA10 hwnonneg hwge
  have htail := sampleWeight_sum_tail_integral_le P x T m (sampleJ x) hx0
  exact ⟨hzero, hsmall, htail⟩

end

end P312II
