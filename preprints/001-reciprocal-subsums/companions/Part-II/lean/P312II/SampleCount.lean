module

public import P312II.SampleDsmall
public import P312II.SampleGoodIntegral

@[expose] public section

open scoped BigOperators Classical
open MeasureTheory Set

namespace P312II

noncomputable section

set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

def goodRows (P : Finset ℕ) (x : ℝ) (U : ℕ) : Finset ℕ :=
  (Finset.range (Nat.floor (Real.exp (3 * x)) + 1)).filter
    (fun q => 2 * U < q ∧ ∀ p ∈ P, (ZMod.valMinAbs (q : ZMod p)).natAbs ≤ U)

lemma floor_mem_goodRows_of_mem_diff {P : Finset ℕ} {x : ℝ} {U : ℕ} {t : ℝ}
    (ht : t ∈ Ioc (2 * (U : ℝ) + 1) (Real.exp (3 * x)) \ badFloorSet P x U) :
    Nat.floor t ∈ goodRows P x U := by
  rw [Set.mem_sdiff] at ht
  rcases ht with ⟨htIoc, htbad⟩
  have ht0 : (0 : ℝ) ≤ t := by linarith [htIoc.1]
  have hfloorle : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht0
  have hfloorlt : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
  have hrange : Nat.floor t ∈ Finset.range (Nat.floor (Real.exp (3 * x)) + 1) := by
    rw [Finset.mem_range]
    have hle : Nat.floor t ≤ Nat.floor (Real.exp (3 * x)) := Nat.floor_mono htIoc.2
    omega
  have hqgt : 2 * U < Nat.floor t := by
    have hA : ((2 * U + 1 : ℕ) : ℝ) ≤ t := by
      have hh : ((2 * U + 1 : ℕ) : ℝ) = 2 * (U : ℝ) + 1 := by push_cast; rfl
      have := htIoc.1
      linarith
    have hn := Nat.le_floor hA
    omega
  have hqall : ∀ p ∈ P, (ZMod.valMinAbs ((Nat.floor t : ℕ) : ZMod p)).natAbs ≤ U := by
    intro p hp
    by_contra hnot
    have hgt : U < (ZMod.valMinAbs ((Nat.floor t : ℕ) : ZMod p)).natAbs :=
      Nat.lt_of_not_le hnot
    have hqin : Nat.floor t ∈ (Finset.range (Nat.floor (Real.exp (3 * x)) + 1)).filter
        (fun q => ∃ p ∈ P, U < (ZMod.valMinAbs (q : ZMod p)).natAbs) := by
      rw [Finset.mem_filter]
      exact ⟨hrange, p, hp, hgt⟩
    have htbad' : t ∈ badFloorSet P x U := by
      simp only [badFloorSet, mem_iUnion, mem_Ico]
      exact ⟨Nat.floor t, hqin, hfloorle, hfloorlt⟩
    exact htbad htbad'
  rw [goodRows, Finset.mem_filter]
  exact ⟨hrange, hqgt, hqall⟩

lemma volume_sdiff_badFloorSet_le_goodRows (P : Finset ℕ) (x : ℝ) (U : ℕ) :
    volume (Ioc (2 * (U : ℝ) + 1) (Real.exp (3 * x)) \ badFloorSet P x U) ≤
      ((goodRows P x U).card : ENNReal) := by
  let Q : Finset ℕ := goodRows P x U
  have hsub : Ioc (2 * (U : ℝ) + 1) (Real.exp (3 * x)) \ badFloorSet P x U ⊆
      ⋃ q ∈ Q, Ico (q : ℝ) ((q : ℝ) + 1) := by
    intro t ht
    have hq := floor_mem_goodRows_of_mem_diff ht
    rw [Set.mem_sdiff] at ht
    have ht0 : (0 : ℝ) ≤ t := by linarith [ht.1.1]
    have htIco : t ∈ Ico (Nat.floor t : ℝ) ((Nat.floor t : ℝ) + 1) :=
      ⟨Nat.floor_le ht0, Nat.lt_floor_add_one t⟩
    simp only [Set.mem_iUnion]
    exact ⟨Nat.floor t, hq, htIco⟩
  have h1 : volume (Ioc (2 * (U : ℝ) + 1) (Real.exp (3 * x)) \ badFloorSet P x U) ≤
      ∑ q ∈ Q, volume (Ico (q : ℝ) ((q : ℝ) + 1)) :=
    (measure_mono hsub).trans (measure_biUnion_finset_le Q
      (fun q : ℕ => Ico (q : ℝ) ((q : ℝ) + 1)))
  have hterm : ∀ q ∈ Q, volume (Ico (q : ℝ) ((q : ℝ) + 1)) = (1 : ENNReal) := by
    intro q hq
    rw [Real.volume_Ico]
    norm_num
  have h2 : (∑ q ∈ Q, volume (Ico (q : ℝ) ((q : ℝ) + 1))) = (Q.card : ENNReal) := by
    rw [Finset.sum_congr rfl hterm]
    simp
  rw [h2] at h1
  exact h1

lemma goodRows_card_ge_exp
    (P : Finset ℕ) (x : ℝ) (T m J U : ℕ) (R : ℝ)
    (hPcard : P.card = T) (hm : 0 < m)
    (hPpos : ∀ p ∈ P, 0 < p)
    (hhlarge : ∀ p ∈ P, 32 ≤ sampleH1 m p)
    (hp16 : ∀ p ∈ P, 16 * m ≤ p)
    (hR4 : 4 ≤ R) (hm2 : (m : ℝ) ≤ 2 * R)
    (hU2 : ∀ p ∈ P, 2 * Nat.floor R < p) (hmT : 8 * m ≤ T)
    (hDsmall : ∀ q ∈ goodRows P x U,
      8 * (smallResidueSet P R q).card ≤ T)
    (hlower : (Fintype.card (Fin m ↪ PCols P) : ℝ) / 320 ≤
      ∫ t in Ioc (2 * (U : ℝ) + 1) (Real.exp (3 * x)) \ badFloorSet P x U,
        ∑ S : Fin m ↪ PCols P, sampleFS P x T m J S (2 * Real.pi * t)) :
    Real.exp ((3 / 4 : ℝ) * extraGap * (m : ℝ)) / 320 ≤
      ((goodRows P x U).card : ℝ) := by
  let N : ℕ := Fintype.card (Fin m ↪ PCols P)
  let Q : Finset ℕ := goodRows P x U
  let D : Set ℝ := Ioc (2 * (U : ℝ) + 1) (Real.exp (3 * x)) \ badFloorSet P x U
  let F : ℝ → ℝ := fun t => ∑ S : Fin m ↪ PCols P, sampleFS P x T m J S (2 * Real.pi * t)
  let C : ℝ := (N : ℝ) * Real.exp (-(3 / 4 : ℝ) * extraGap * (m : ℝ))
  have hFcont : Continuous F := by
    apply continuous_finsetSum
    intro S hS
    exact (continuous_sampleFS P x T m J S).comp (continuous_const.mul continuous_id)
  have hFint : IntegrableOn F D :=
    hFcont.integrableOn_Icc.mono_set (Set.sdiff_subset.trans Ioc_subset_Icc_self)
  have hDmeas : MeasurableSet D :=
    measurableSet_Ioc.diff (measurableSet_badFloorSet P x U)
  have hvolENN : volume D ≤ (Q.card : ENNReal) := by
    dsimp [D, Q]
    exact volume_sdiff_badFloorSet_le_goodRows P x U
  have hvolreal : volume.real D ≤ (Q.card : ℝ) := by
    rw [Measure.real]
    have := ENNReal.toReal_mono (by simp) hvolENN
    simpa using this
  have hvolfin : volume D ≠ ⊤ := ne_top_of_le_ne_top (by simp) hvolENN
  have hpoint : ∀ t ∈ D, F t ≤ C := by
    intro t ht
    have hq : Nat.floor t ∈ Q := floor_mem_goodRows_of_mem_diff ht
    have ht0 : (0 : ℝ) ≤ t := by
      rw [Set.mem_sdiff] at ht
      linarith [ht.1.1]
    have hDq : 8 * (smallResidueSet P R (Nat.floor t)).card ≤ T := hDsmall (Nat.floor t) hq
    have hp16R : ∀ p ∈ P, (16 : ℝ) * (m : ℝ) ≤ (p : ℝ) :=
      fun p hp => by exact_mod_cast hp16 p hp
    have hF := sampleFS_sum_le_exp_of_smallResidueSet P x T m J R
      (Nat.floor t) t hPcard hm hPpos hhlarge hp16R hR4 hm2 hU2 ht0 rfl hDq hmT
    dsimp [F, C, N]
    exact hF
  have hconstInt : IntegrableOn (fun _ : ℝ => C) D := by
    exact integrableOn_const (C := C) hvolfin (by finiteness)
  have hmono := setIntegral_mono_on hFint hconstInt hDmeas hpoint
  have hconstval : (∫ t in D, (fun _ : ℝ => C) t) = volume.real D * C :=
    by rw [setIntegral_const, smul_eq_mul]
  have hupper : (∫ t in D, F t) ≤ (Q.card : ℝ) * C := by
    calc
      (∫ t in D, F t) ≤ ∫ t in D, (fun _ : ℝ => C) t := hmono
      _ = volume.real D * C := hconstval
      _ ≤ (Q.card : ℝ) * C := mul_le_mul_of_nonneg_right hvolreal (by positivity)
  have hNpos : (0 : ℝ) < N := by
    have hmleT : m ≤ T := by omega
    have hmcard : Fintype.card (Fin m) ≤ Fintype.card (PCols P) := by
      simpa [PCols, hPcard] using hmleT
    have hnon : Nonempty (Fin m ↪ PCols P) :=
      Function.Embedding.nonempty_of_card_le hmcard
    have hpos : 0 < Fintype.card (Fin m ↪ PCols P) := Fintype.card_pos_iff.mpr hnon
    dsimp [N]
    exact_mod_cast hpos
  have hdec : (1 / 320 : ℝ) ≤ (Q.card : ℝ) * Real.exp (-(3 / 4 : ℝ) * extraGap * (m : ℝ)) := by
    have hlowN : (N : ℝ) / 320 ≤
        ∫ t in Ioc (2 * (U : ℝ) + 1) (Real.exp (3 * x)) \ badFloorSet P x U, F t :=
      by simpa [N] using hlower
    have hupperN : (∫ t in D, F t) ≤ (N : ℝ) * ((Q.card : ℝ) *
        Real.exp (-(3 / 4 : ℝ) * extraGap * (m : ℝ))) := by
      calc
        (∫ t in D, F t) ≤ (Q.card : ℝ) * C := hupper
        _ = (N : ℝ) * ((Q.card : ℝ) *
            Real.exp (-(3 / 4 : ℝ) * extraGap * (m : ℝ))) := by
              dsimp [C]
              ring
    have hh : (N : ℝ) * (1 / 320) ≤ (N : ℝ) * ((Q.card : ℝ) *
        Real.exp (-(3 / 4 : ℝ) * extraGap * (m : ℝ))) := by
      calc
        (N : ℝ) * (1 / 320) = (N : ℝ) / 320 := by ring
        _ ≤ ∫ t in Ioc (2 * (U : ℝ) + 1) (Real.exp (3 * x)) \ badFloorSet P x U, F t :=
          hlowN
        _ ≤ (N : ℝ) * ((Q.card : ℝ) *
            Real.exp (-(3 / 4 : ℝ) * extraGap * (m : ℝ))) := hupperN
    exact le_of_mul_le_mul_left hh hNpos
  have hmul := mul_le_mul_of_nonneg_right hdec (Real.exp_pos ((3 / 4 : ℝ) * extraGap * (m : ℝ))).le
  have hexp : Real.exp (-(3 / 4 : ℝ) * extraGap * (m : ℝ)) *
      Real.exp ((3 / 4 : ℝ) * extraGap * (m : ℝ)) = 1 := by
    rw [← Real.exp_add]
    norm_num
  calc
    Real.exp ((3 / 4 : ℝ) * extraGap * (m : ℝ)) / 320
        = (1 / 320 : ℝ) * Real.exp ((3 / 4 : ℝ) * extraGap * (m : ℝ)) := by ring
    _ ≤ ((Q.card : ℝ) * Real.exp (-(3 / 4 : ℝ) * extraGap * (m : ℝ))) *
        Real.exp ((3 / 4 : ℝ) * extraGap * (m : ℝ)) := hmul
    _ = (Q.card : ℝ) := by
      rw [mul_assoc, hexp, mul_one]


lemma smallResidueSet_card_le_of_goodRows
    (P : Finset ℕ) (x y R : ℝ) (U T q : ℕ)
    (hprime : ∀ p ∈ P, p.Prime)
    (hpexp : ∀ p ∈ P, Real.exp y ≤ (p : ℝ))
    (hy : 0 < y) (hR4 : 4 ≤ R) (hRU : Nat.floor R ≤ U)
    (hT : (T : ℝ) = 128 * (x / y) * R)
    (hg1 : 1 ≤ x / y)
    (hqRall : (Nat.floor (Real.exp (3 * x)) : ℝ) + R ≤ Real.exp (4 * x))
    (hq : q ∈ goodRows P x U) :
    8 * (smallResidueSet P R q).card ≤ T := by
  have hqdata := Finset.mem_filter.mp hq
  have hqgt : 2 * U < q := hqdata.2.1
  have hqrange : q ∈ Finset.range (Nat.floor (Real.exp (3 * x)) + 1) := hqdata.1
  have hqleNat : q ≤ Nat.floor (Real.exp (3 * x)) := by
    have := Finset.mem_range.mp hqrange
    omega
  have hqle : (q : ℝ) ≤ (Nat.floor (Real.exp (3 * x)) : ℝ) := by exact_mod_cast hqleNat
  have hqR : (q : ℝ) + R ≤ Real.exp (4 * x) := by linarith [hqle, hqRall]
  have hcard := smallResidueSet_card_le P R q U x y hprime hpexp hy (by linarith) hRU hqgt hqR
  let F : ℕ := Nat.floor R
  have hFle : (F : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hgpos : 0 < 4 * (x / y) := by nlinarith
  have hceil : (Nat.ceil (4 * x / y) : ℝ) ≤ 4 * (x / y) + 1 := by
    rw [show 4 * x / y = 4 * (x / y) by ring]
    exact le_of_lt (Nat.ceil_lt_add_one hgpos.le)
  have hsmallupper : ((2 * F + 1 : ℕ) : ℝ) ≤ 2 * R + 1 := by
    have hcast : ((2 * F + 1 : ℕ) : ℝ) = 2 * (F : ℝ) + 1 := by push_cast; rfl
    rw [hcast]
    linarith
  have hprod : ((2 * F + 1 : ℕ) : ℝ) * (Nat.ceil (4 * x / y) : ℝ) ≤
      (2 * R + 1) * (4 * (x / y) + 1) :=
    mul_le_mul hsmallupper hceil (Nat.cast_nonneg _) (by positivity)
  have hnum : 8 * ((2 * R + 1) * (4 * (x / y) + 1)) ≤ 128 * (x / y) * R := by
    nlinarith
  have hreal : ((8 * ((2 * F + 1) * Nat.ceil (4 * x / y)) : ℕ) : ℝ) ≤ (T : ℝ) := by
    have hcast : ((8 * ((2 * F + 1) * Nat.ceil (4 * x / y)) : ℕ) : ℝ) =
        8 * (((2 * F + 1 : ℕ) : ℝ) * (Nat.ceil (4 * x / y) : ℝ)) := by
      push_cast
      ring
    rw [hcast]
    calc
      8 * (((2 * F + 1 : ℕ) : ℝ) * (Nat.ceil (4 * x / y) : ℝ))
          ≤ 8 * ((2 * R + 1) * (4 * (x / y) + 1)) :=
            mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ ≤ 128 * (x / y) * R := hnum
      _ = (T : ℝ) := by rw [← hT]
  have hnat : 8 * ((2 * F + 1) * Nat.ceil (4 * x / y)) ≤ T := by exact_mod_cast hreal
  exact le_trans (Nat.mul_le_mul_left 8 hcard) hnat

end

end P312II
