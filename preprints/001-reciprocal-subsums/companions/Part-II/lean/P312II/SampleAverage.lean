module

public import P312II.SampleExtraGap
public import P312II.Flight

@[expose] public section

open scoped BigOperators Classical

namespace P312II

noncomputable section

set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

/-- Columns whose residue at the integer label q has small absolute representative. -/
def smallResidueSet (P : Finset ℕ) (R : ℝ) (q : ℕ) : Finset ℕ :=
  P.filter (fun p => (ZMod.valMinAbs (q : ZMod p)).natAbs ≤ Nat.floor R)

lemma sampleExtra_le_one_sub_extraGap_of_not_small {m p : ℕ} {R t : ℝ} {q : ℕ}
    (hh : 32 ≤ sampleH1 m p) (hp : 0 < p) (hm : 0 < m)
    (hp16 : (16 : ℝ) * (m : ℝ) ≤ (p : ℝ))
    (hm2 : (m : ℝ) ≤ 2 * R) (hR4 : 4 ≤ R)
    (hU2 : 2 * Nat.floor R < p)
    (ht0 : 0 ≤ t) (hfloor : Nat.floor t = q)
    (hnot : ¬ (ZMod.valMinAbs (q : ZMod p)).natAbs ≤ Nat.floor R) :
    sampleExtra m (2 * Real.pi * t) p ≤ 1 - extraGap := by
  have hgt : Nat.floor R < (ZMod.valMinAbs (q : ZMod p)).natAbs := Nat.lt_of_not_ge hnot
  have hgtfloor : Nat.floor R <
      (ZMod.valMinAbs ((Nat.floor t : ℕ) : ZMod p)).natAbs := by
    simpa [hfloor] using hgt
  have hδ := floor_distance_gt_of_valMinAbs_gt hp hU2 ht0 hgtfloor
  have hδR : R / 2 ≤ |t - ((round (t / (p : ℝ)) : ℤ) : ℝ) * (p : ℝ)| := by
    have hfl : R - 1 < (Nat.floor R : ℝ) := Nat.sub_one_lt_floor R
    have hrhalf : R - 2 ≥ R / 2 := by linarith
    linarith
  by_cases h8 : (8 : ℝ) * (m : ℝ) ≤ |t - ((round (t / (p : ℝ)) : ℤ) : ℝ) * (p : ℝ)|
  · have hqr := sampleExtra_le_quarter_of_dist_ge hm hp h8
    have hgap : (1 / 4 : ℝ) ≤ 1 - extraGap := by
      norm_num [extraGap]
    linarith
  · have hlt : |t - ((round (t / (p : ℝ)) : ℤ) : ℝ) * (p : ℝ)| < 8 * (m : ℝ) :=
      lt_of_not_ge h8
    have hnear := normSq_osc_le_one_sub_extraGap_of_near (sampleH1 m p) hh hp hm rfl
      hp16 hm2 hR4 hδR hlt
    rw [sampleExtra_two_pi_eq]
    exact hnear

lemma sampleFS_sum_le_exp_of_smallResidueSet
    (P : Finset ℕ) (x : ℝ) (T m J : ℕ) (R : ℝ) (q : ℕ) (t : ℝ)
    (hPcard : P.card = T) (hm : 0 < m)
    (hPpos : ∀ p ∈ P, 0 < p)
    (hhlarge : ∀ p ∈ P, 32 ≤ sampleH1 m p)
    (hp16 : ∀ p ∈ P, (16 : ℝ) * (m : ℝ) ≤ (p : ℝ))
    (hR4 : 4 ≤ R) (hm2 : (m : ℝ) ≤ 2 * R)
    (hU2 : ∀ p ∈ P, 2 * Nat.floor R < p)
    (ht0 : 0 ≤ t) (hfloor : Nat.floor t = q)
    (hDsmall : 8 * (smallResidueSet P R q).card ≤ T)
    (hmT : 8 * m ≤ T) :
    (∑ S : Fin m ↪ PCols P, sampleFS P x T m J S (2 * Real.pi * t)) ≤
      (Fintype.card (Fin m ↪ PCols P) : ℝ) *
        Real.exp (-(3 / 4) * extraGap * (m : ℝ)) := by
  let D : Finset ℕ := smallResidueSet P R q
  let Dsub : Finset (PCols P) := Finset.univ.filter (fun p => p.val ∈ D)
  let G : Finset (PCols P) := Finset.univ.filter (fun p => p.val ∉ D)
  have hDsubcard : Dsub.card = D.card := by
    have himg : Dsub.image (fun p : PCols P => p.val) = D := by
      ext p
      constructor
      · intro hp
        rcases Finset.mem_image.mp hp with ⟨a, ha, hap⟩
        subst p
        exact (Finset.mem_filter.mp ha).2
      · intro hp
        have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
        refine Finset.mem_image.mpr ⟨⟨p, hpP⟩, ?_, rfl⟩
        simp [Dsub, D, hp]
    rw [← himg]
    exact (Finset.card_image_of_injective (s := Dsub) (f := fun p : PCols P => p.val) Subtype.val_injective).symm
  have hcardP : Fintype.card (PCols P) = T := by
    simp [PCols, hPcard]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (PCols P))) (p := fun p : PCols P => p.val ∈ D)
  have hpartG : Dsub.card + G.card = Fintype.card (PCols P) := by
    simpa [Dsub, G] using hpart
  have hpartD : D.card + G.card = T := by
    simpa [hDsubcard, hcardP] using hpartG
  have hDsmallD : 8 * D.card ≤ T := hDsmall
  have hGcard : 7 * Fintype.card (PCols P) ≤ 8 * G.card := by
    rw [hcardP]
    omega
  have hgood : ∀ p ∈ G, sampleExtra m (2 * Real.pi * t) p.val ≤ 1 - extraGap := by
    intro p hp
    have hpP : p.val ∈ P := p.2
    have hnot : p.val ∉ D := (Finset.mem_filter.mp hp).2
    have hnotfloor : ¬ (ZMod.valMinAbs (q : ZMod p.val)).natAbs ≤ Nat.floor R := by
      intro hle
      exact hnot (by simp [D, smallResidueSet, hpP, hle])
    exact sampleExtra_le_one_sub_extraGap_of_not_small (hhlarge p.val hpP) (hPpos p.val hpP) hm
      (hp16 p.val hpP) hm2 hR4 (hU2 p.val hpP) ht0 hfloor hnotfloor
  let w : PCols P → ℝ := fun p => sampleExtra m (2 * Real.pi * t) p.val
  have hw0 : ∀ p, 0 ≤ w p := fun p => sampleExtra_nonneg m _ _
  have hw1 : ∀ p, w p ≤ 1 := fun p => sampleExtra_le_one m _ _
  have hinj := injSum_le_exp (w := w) hw0 hw1 G hGcard (extraGap_pos.le) extraGap_le_one hgood
    (m := m) (by simpa [hcardP] using hmT)
  have hsumFS : (∑ S : Fin m ↪ PCols P, sampleFS P x T m J S (2 * Real.pi * t)) ≤
      injSum m w := by
    change (∑ S : Fin m ↪ PCols P, sampleFS P x T m J S (2 * Real.pi * t)) ≤
      ∑ S : Fin m ↪ PCols P, ∏ i : Fin m, w (S i)
    apply Finset.sum_le_sum
    intro S hS
    rw [sampleFS]
    have hb1 := sampleBase_le_one P x T J (2 * Real.pi * t)
    have hp0 : 0 ≤ ∏ i : Fin m, sampleExtra m (2 * Real.pi * t) (S i).val := by
      exact Finset.prod_nonneg (fun i hi => sampleExtra_nonneg m _ _)
    have := mul_le_mul_of_nonneg_right hb1 hp0
    simpa [w, one_mul] using this
  exact hsumFS.trans hinj

end

end P312II
