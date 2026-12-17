import P312III.Thm3Aux

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

@[expose] public section

namespace P312III

open Finset

noncomputable section

/-- Difference vectors with large support (`≥ m/100`). -/
def diffLarge (m Q : ℕ) : Finset (Fin m → ℤ) :=
  (diffBox m Q).filter fun d => m ≤ 100 * (supportOf d).card

/-- Nonzero difference vectors with small support (`< m/100`). -/
def diffSmallNZ (m Q : ℕ) : Finset (Fin m → ℤ) :=
  ((diffBox m Q).filter fun d => 100 * (supportOf d).card < m).erase 0

lemma apStepCap_ge_half {x : ℝ} {m Q p : ℕ}
    (hm : 0 < m) (hQ : 0 < Q) (hLpos : 0 < L x)
    (ha : 2 ≤ (p : ℝ) / ((m : ℝ) * (Q : ℝ) * (L x) ^ 2)) :
    (p : ℝ) / (2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2) ≤
      (apStepCap x m Q p : ℝ) := by
  let a : ℝ := (p : ℝ) / ((m : ℝ) * (Q : ℝ) * (L x) ^ 2)
  have hUeq : (apStepCap x m Q p : ℝ) = (⌊a⌋₊ : ℝ) := rfl
  have hlt : a < (apStepCap x m Q p : ℝ) + 1 := by
    rw [hUeq]
    exact Nat.lt_floor_add_one a
  have hhalf : a / 2 = (p : ℝ) / (2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2) := by
    dsimp [a]
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    field_simp
  linarith

/-- Extract a good ordered prime tuple and step vector avoiding all short
difference collisions. -/
lemma exists_good_ap_data
    (x : ℝ) (m Q K : ℕ) (E : Finset ℕ) {h ρ Celig pTail : ℝ}
    (hE : Config x E) (hQ : 2 ≤ Q) (hm : 0 < m) (h2m : 2 * m ≤ E.card)
    (hLpos : 0 < L x) (hxpos : 0 < x) (hhpos : 0 < h)
    (hρ0 : 0 < ρ) (hρhalf : ρ ≤ 1 / 2)
    (hKpos : 0 < K) (hKexp : (K : ℝ) ≤ Real.exp x)
    (hh : 0 ≤ h) (hKh : (K : ℝ) * h ≤ 1 / 32)
    (hUbigCond : ∀ p ∈ E, 2 ≤ (p : ℝ) / ((m : ℝ) * (Q : ℝ) * (L x) ^ 2))
    (hstep_pos : ∀ p ∈ E, 0 < apStepCap x m Q p)
    (hmL2 : 1 ≤ (m : ℝ) * (L x) ^ 2)
    (helig : ((eligibleFin E ((m : ℝ) * (Q : ℝ) * (L x) ^ 2 / ρ)
        (((Q - 1 : ℕ) : ℝ) * Real.exp x) ρ).card : ℝ) ≤ Celig)
    (hTail : ∀ k : ℕ, m ≤ 200 * (Q - 1) * k → (2 * ρ) ^ k * 2 ^ m ≤ pTail)
    (hAlower : Real.exp (x / 3) ≤ 1 / h)
    (hspace : 2 * h * (Real.exp (x / 3)) ^ 2 < 1)
    (hbigfrac : ∀ p : ℕ,
      Real.exp (x / 3) ≤ (p : ℝ) →
        3 * (2 * h * (p : ℝ) + 1) / (apStepCap x m Q p : ℝ) ≤
          Real.exp (-(x / 10)))
    (hprefixE : ∀ S : Finset ℕ, S ⊆ E →
      Real.exp (x / 3) ≤ ∏ p ∈ S, (p : ℝ) →
        Real.exp (x / 10) ≤
          ∏ p ∈ S, (apStepCap x m Q p : ℝ))
    (hTotal : ((diffLarge m Q).card : ℝ) *
        ((4 / (K : ℝ)) * (2 * Celig + (2 * (K : ℝ) + 1) * pTail)) +
      ((diffSmallNZ m Q).card : ℝ) * Real.exp (-(x / 10)) < 1) :
    ∃ (f : Fin m → ℕ) (u : Fin m → ℕ),
      f ∈ injSamples E m ∧ u ∈ wBox x m Q f ∧
        ∀ d ∈ diffBox m Q, d ≠ 0 → h < |apDiffSum f d u| := by
  classical
  let Ω : Finset (Fin m → ℕ) := injSamples E m
  have hEpos : 0 < E.card := by
    have : 0 < 2 * m := by omega
    omega
  have hΩpos : 0 < Ω.card := injSamples_card_pos_of_two_mul_le E m hEpos h2m
  have hΩposR : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hΩpos
  have hprime : ∀ p ∈ E, p.Prime := Config.primes hE
  let fraction : (Fin m → ℤ) → (Fin m → ℕ) → ℝ := fun d f =>
    ((((wBox x m Q f).filter fun u => |apDiffSum f d u| ≤ h).card : ℝ) /
      ((wBox x m Q f).card : ℝ))
  let avg : (Fin m → ℤ) → ℝ := fun d =>
    (1 / (Ω.card : ℝ)) * (∑ f ∈ Ω, fraction d f)
  -- Large-support vectors have small average collision fraction.
  have hlarge_bound : ∀ d ∈ diffLarge m Q, avg d ≤
      (4 / (K : ℝ)) * (2 * Celig + (2 * (K : ℝ) + 1) * pTail) := by
    intro d hdLarge
    have hd' := Finset.mem_filter.mp hdLarge
    have hdBox : d ∈ diffBox m Q := hd'.1
    have hlarge : m ≤ 100 * (supportOf d).card := hd'.2
    have hd_abs : ∀ i, |d i| ≤ ((Q - 1 : ℕ) : ℤ) := mem_diffBox_iff.mp hdBox
    obtain ⟨j, hj0, hjabs, hmj⟩ := exists_max_frequency hQ hm d hd_abs hlarge
    let P : Finset (Fin m) := Finset.univ.filter fun i => d i = j
    have hP : ∀ i, i ∈ P ↔ d i = j := by intro i; simp [P]
    have hjk : m ≤ 200 * (Q - 1) * P.card := by simpa [P] using hmj
    have htail := hTail P.card hjk
    have hprob := avg_ap_w_prob_le (x := x) (m := m) (Q := Q) (K := K)
      (E := E) (d := d) (j := j) (P := P) (ρ := ρ) (Celig := Celig) (h := h)
      hE hQ hρ0 (by linarith) hm h2m hLpos hj0 hjabs hP hKpos hKexp hh hKh
      hUbigCond hstep_pos helig
    have hprob' : avg d ≤
        (4 / (K : ℝ)) * (2 * Celig + (2 * (K : ℝ) + 1) *
          ((2 * ρ) ^ P.card * 2 ^ m)) := by
      simpa [avg, fraction, Ω] using hprob
    refine hprob'.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hcoef_nonneg : 0 ≤ 2 * (K : ℝ) + 1 := by positivity
    nlinarith [htail, hcoef_nonneg]
  -- Small-support vectors have uniformly small collision fraction.
  have hsmall_fraction : ∀ d ∈ diffSmallNZ m Q, ∀ f ∈ Ω,
      fraction d f ≤ Real.exp (-(x / 10)) := by
    intro d hdSmall f hf
    have hdSmall' := Finset.mem_erase.mp hdSmall
    have hdne : d ≠ 0 := hdSmall'.1
    have hdFilt := Finset.mem_filter.mp hdSmall'.2
    have hdBox : d ∈ diffBox m Q := hdFilt.1
    have hdsmall : 100 * (supportOf d).card < m := hdFilt.2
    have hd_abs : ∀ i, |d i| ≤ ((Q - 1 : ℕ) : ℤ) := mem_diffBox_iff.mp hdBox
    have hf_mem := mem_injSamples_iff.mp hf
    have hfE : ∀ i, f i ∈ E := hf_mem.1
    have hf_inj : Function.Injective f := hf_mem.2
    have hTne : (supportOf d).Nonempty := by
      by_contra h
      have hT0 : supportOf d = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      apply hdne
      funext i
      by_contra hne
      have hi : i ∈ supportOf d := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hT0] at hi
      exact Finset.notMem_empty i hi
    have hT : ∀ i, i ∈ supportOf d ↔ d i ≠ 0 := fun i => by simp [supportOf]
    have hQposNat : 0 < Q := by omega
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQposNat
    have hL2pos : 0 < (L x) ^ 2 := sq_pos_of_pos hLpos
    have hdenpos : 0 < 2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 := by positivity
    have hUhalf : ∀ p ∈ E,
        (p : ℝ) / (2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2) ≤
          (apStepCap x m Q p : ℝ) :=
      fun p hp => apStepCap_ge_half hm hQposNat hLpos (hUbigCond p hp)
    have hU_geom : ∀ i ∈ supportOf d,
        ((Q - 1 : ℕ) : ℝ) * (apStepCap x m Q (f i) : ℝ) < (f i : ℝ) := by
      intro i hi
      have hiE : f i ∈ E := hfE i
      have hU := hUhalf (f i) hiE
      have hpR : 0 < (f i : ℝ) := by
        have := (hprime (f i) hiE).pos
        exact_mod_cast this
      have hU_le : (apStepCap x m Q (f i) : ℝ) ≤
          (f i : ℝ) / ((m : ℝ) * (Q : ℝ) * (L x) ^ 2) := by
        dsimp [apStepCap]
        exact Nat.floor_le (by positivity)
      have hmL2' : (1 : ℝ) ≤ (m : ℝ) * (L x) ^ 2 := hmL2
      have hden_ge : (Q : ℝ) ≤ (m : ℝ) * (Q : ℝ) * (L x) ^ 2 := by
        nlinarith [hQR, hmL2']
      have hQm1_lt : ((Q - 1 : ℕ) : ℝ) < (Q : ℝ) := by
        have : Q - 1 < Q := by omega
        exact_mod_cast this
      have hcoef : ((Q - 1 : ℕ) : ℝ) /
          ((m : ℝ) * (Q : ℝ) * (L x) ^ 2) < 1 := by
        have hstep1 : ((Q - 1 : ℕ) : ℝ) /
            ((m : ℝ) * (Q : ℝ) * (L x) ^ 2) ≤
            ((Q - 1 : ℕ) : ℝ) / (Q : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hQR hden_ge
        have hstep2 : ((Q - 1 : ℕ) : ℝ) / (Q : ℝ) < 1 := by
          rw [div_lt_one hQR]
          exact hQm1_lt
        exact lt_of_le_of_lt hstep1 hstep2
      calc
        ((Q - 1 : ℕ) : ℝ) * (apStepCap x m Q (f i) : ℝ)
            ≤ ((Q - 1 : ℕ) : ℝ) *
                ((f i : ℝ) / ((m : ℝ) * (Q : ℝ) * (L x) ^ 2)) :=
              mul_le_mul_of_nonneg_left hU_le (by positivity)
        _ = (((Q - 1 : ℕ) : ℝ) /
              ((m : ℝ) * (Q : ℝ) * (L x) ^ 2)) * (f i : ℝ) := by ring
        _ < (1 : ℝ) * (f i : ℝ) := mul_lt_mul_of_pos_right hcoef hpR
        _ = (f i : ℝ) := by ring
    have hprefix_idx : ∀ S ⊆ supportOf d,
        Real.exp (x / 3) ≤ ∏ i ∈ S, (f i : ℝ) →
          Real.exp (x / 10) ≤
            ∏ i ∈ S, (apStepCap x m Q (f i) : ℝ) := by
      intro S hS hprod
      have hS_E : S.image f ⊆ E := by
        intro p hp
        rw [Finset.mem_image] at hp
        obtain ⟨i, hi, rfl⟩ := hp
        exact hfE i
      have hprod_img : (∏ p ∈ S.image f, (p : ℝ)) = ∏ i ∈ S, (f i : ℝ) := by
        rw [Finset.prod_image]
        intro a ha b hb hab
        exact hf_inj hab
      have hU_img : (∏ p ∈ S.image f, (apStepCap x m Q p : ℝ)) =
          ∏ i ∈ S, (apStepCap x m Q (f i) : ℝ) := by
        rw [Finset.prod_image]
        intro a ha b hb hab
        exact hf_inj hab
      have hEapp := hprefixE (S.image f) hS_E (by rwa [hprod_img])
      rwa [hU_img] at hEapp
    have hbigfrac_idx : ∀ i ∈ supportOf d, Real.exp (x / 3) ≤ (f i : ℝ) →
        3 * (2 * h * (f i : ℝ) + 1) /
            (apStepCap x m Q (f i) : ℝ) ≤ Real.exp (-(x / 10)) := by
      intro i hi hA
      exact hbigfrac (f i) hA
    have hsmall_prob := small_support_box_bound
      (x := x) (m := m) (Q := Q) (E := E) (f := f) (d := d) (h := h)
      (T := supportOf d) hT hTne hE hQ hf_inj hfE hhpos hd_abs hU_geom
      (fun i => hstep_pos (f i) (hfE i)) hAlower hbigfrac_idx hprefix_idx hspace
    exact hsmall_prob
  -- Integral union-bound contradiction.
  let Dlarge := diffLarge m Q
  let Dsmall := diffSmallNZ m Q
  let Dall : Finset (Fin m → ℤ) := Dlarge ∪ Dsmall
  have hDall_sub : Dall ⊆ diffBox m Q := by
    intro d hd
    rw [Finset.mem_union] at hd
    rcases hd with hd | hd
    · exact (Finset.mem_filter.mp hd).1
    · exact (Finset.mem_filter.mp (Finset.mem_erase.mp hd).2).1
  have hDall_cases : ∀ d ∈ diffBox m Q, d ≠ 0 → d ∈ Dall := by
    intro d hd hne
    rw [Finset.mem_union]
    by_cases hbig : m ≤ 100 * (supportOf d).card
    · left
      exact Finset.mem_filter.mpr ⟨hd, hbig⟩
    · right
      have hsmall : 100 * (supportOf d).card < m := lt_of_not_ge hbig
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hd, hsmall⟩⟩
  have havg_upper : (1 / (Ω.card : ℝ)) *
      (∑ f ∈ Ω, ∑ d ∈ Dall, fraction d f) ≤
      ((Dlarge.card : ℝ) *
        ((4 / (K : ℝ)) * (2 * Celig + (2 * (K : ℝ) + 1) * pTail)) +
       (Dsmall.card : ℝ) * Real.exp (-(x / 10))) := by
    have hswap : (∑ f ∈ Ω, ∑ d ∈ Dall, fraction d f) =
        ∑ d ∈ Dall, ∑ f ∈ Ω, fraction d f := Finset.sum_comm
    have hmbound : (1 / (Ω.card : ℝ)) *
        (∑ f ∈ Ω, ∑ d ∈ Dall, fraction d f) =
        ∑ d ∈ Dall, avg d := by
      rw [hswap, Finset.mul_sum]
    rw [hmbound]
    have hdisj : Disjoint Dlarge Dsmall := by
      rw [Finset.disjoint_left]
      intro d hdL hdS
      have h1 : m ≤ 100 * (supportOf d).card := (Finset.mem_filter.mp hdL).2
      have h2 : 100 * (supportOf d).card < m :=
        (Finset.mem_filter.mp (Finset.mem_erase.mp hdS).2).2
      omega
    have hsplitD : (∑ d ∈ Dall, avg d) =
        (∑ d ∈ Dlarge, avg d) + ∑ d ∈ Dsmall, avg d := by
      dsimp [Dall]
      rw [Finset.sum_union hdisj]
    rw [hsplitD]
    have hlarge_sum : (∑ d ∈ Dlarge, avg d) ≤
        (Dlarge.card : ℝ) *
          ((4 / (K : ℝ)) * (2 * Celig + (2 * (K : ℝ) + 1) * pTail)) := by
      calc
        (∑ d ∈ Dlarge, avg d) ≤ ∑ _d ∈ Dlarge,
            ((4 / (K : ℝ)) * (2 * Celig + (2 * (K : ℝ) + 1) * pTail)) :=
          Finset.sum_le_sum (fun d hd => hlarge_bound d hd)
        _ = (Dlarge.card : ℝ) *
            ((4 / (K : ℝ)) * (2 * Celig + (2 * (K : ℝ) + 1) * pTail)) := by simp
    have hsmall_avg : ∀ d ∈ Dsmall, avg d ≤ Real.exp (-(x / 10)) := by
      intro d hd
      have hfac : ∀ f ∈ Ω, fraction d f ≤ Real.exp (-(x / 10)) :=
        fun f hf => hsmall_fraction d hd f hf
      have hsum : (∑ f ∈ Ω, fraction d f) ≤
          ∑ _f ∈ Ω, Real.exp (-(x / 10)) := Finset.sum_le_sum hfac
      have hsum_rew : (∑ _f ∈ Ω, Real.exp (-(x / 10))) =
          (Ω.card : ℝ) * Real.exp (-(x / 10)) := by simp
      calc
        avg d = (1 / (Ω.card : ℝ)) * (∑ f ∈ Ω, fraction d f) := rfl
        _ ≤ (1 / (Ω.card : ℝ)) * ((Ω.card : ℝ) * Real.exp (-(x / 10))) :=
              mul_le_mul_of_nonneg_left (hsum_rew ▸ hsum) (div_nonneg zero_le_one hΩposR.le)
        _ = Real.exp (-(x / 10)) := by field_simp [hΩposR.ne']
    have hsmall_sum : (∑ d ∈ Dsmall, avg d) ≤
        (Dsmall.card : ℝ) * Real.exp (-(x / 10)) := by
      calc
        (∑ d ∈ Dsmall, avg d) ≤ ∑ _d ∈ Dsmall, Real.exp (-(x / 10)) :=
          Finset.sum_le_sum (fun d hd => hsmall_avg d hd)
        _ = (Dsmall.card : ℝ) * Real.exp (-(x / 10)) := by simp
    linarith
  -- Suppose there is no good pair; then every step choice is covered by a collision.
  by_contra hno_good
  have hcover_all : ∀ f ∈ Ω, ∀ u ∈ wBox x m Q f,
      ∃ d ∈ diffBox m Q, d ≠ 0 ∧ |apDiffSum f d u| ≤ h := by
    intro f hf u hu
    by_contra hnone
    push Not at hnone
    apply hno_good
    have hgood : ∀ d ∈ diffBox m Q, d ≠ 0 → h < |apDiffSum f d u| := by
      intro d hd hne
      exact hnone d hd hne
    exact Exists.intro f (Exists.intro u ⟨hf, hu, hgood⟩)
  have hf_cover : ∀ f ∈ Ω, 1 ≤ ∑ d ∈ Dall, fraction d f := by
    intro f hf
    have hf_mem := mem_injSamples_iff.mp hf
    have hboxposNat : 0 < (wBox x m Q f).card :=
      wBox_card_pos x m Q f (fun i => hstep_pos (f i) (hf_mem.1 i))
    have hboxposR : (0 : ℝ) < (wBox x m Q f).card := by exact_mod_cast hboxposNat
    have hsubset_union : wBox x m Q f ⊆
        Dall.biUnion (fun d => (wBox x m Q f).filter
          fun u => |apDiffSum f d u| ≤ h) := by
      intro u hu
      obtain ⟨d, hdBox, hdne, hcoll⟩ := hcover_all f hf u hu
      have hdD : d ∈ Dall := hDall_cases d hdBox hdne
      exact Finset.mem_biUnion.mpr
        ⟨d, hdD, Finset.mem_filter.mpr ⟨hu, hcoll⟩⟩
    have hcard_le : (wBox x m Q f).card ≤
        ∑ d ∈ Dall, ((wBox x m Q f).filter
          fun u => |apDiffSum f d u| ≤ h).card :=
      (Finset.card_le_card hsubset_union).trans Finset.card_biUnion_le
    have hcard_leR : ((wBox x m Q f).card : ℝ) ≤
        ∑ d ∈ Dall, (((wBox x m Q f).filter
          fun u => |apDiffSum f d u| ≤ h).card : ℝ) := by
      exact_mod_cast hcard_le
    have hdiv := div_le_div_of_nonneg_right hcard_leR hboxposR.le
    have hleft : ((wBox x m Q f).card : ℝ) / ((wBox x m Q f).card : ℝ) = 1 := by
      field_simp [hboxposR.ne']
    have hright : (∑ d ∈ Dall, (((wBox x m Q f).filter
          fun u => |apDiffSum f d u| ≤ h).card : ℝ)) / ((wBox x m Q f).card : ℝ) =
        ∑ d ∈ Dall, fraction d f := by
      rw [Finset.sum_div]
    rw [hleft, hright] at hdiv
    exact hdiv
  have havg_lower : (1 : ℝ) ≤ (1 / (Ω.card : ℝ)) *
      (∑ f ∈ Ω, ∑ d ∈ Dall, fraction d f) := by
    have hsum_ge : (Ω.card : ℝ) ≤ ∑ f ∈ Ω, ∑ d ∈ Dall, fraction d f := by
      calc
        (Ω.card : ℝ) = ∑ _f ∈ Ω, (1 : ℝ) := by simp
        _ ≤ ∑ f ∈ Ω, ∑ d ∈ Dall, fraction d f :=
              Finset.sum_le_sum (fun f hf => hf_cover f hf)
    have := mul_le_mul_of_nonneg_left hsum_ge (div_nonneg zero_le_one hΩposR.le)
    have hrew : (1 / (Ω.card : ℝ)) * (Ω.card : ℝ) = 1 := by
      field_simp [hΩposR.ne']
    rwa [hrew] at this
  have htot : ((Dlarge.card : ℝ) *
        ((4 / (K : ℝ)) * (2 * Celig + (2 * (K : ℝ) + 1) * pTail)) +
      (Dsmall.card : ℝ) * Real.exp (-(x / 10))) < 1 := by
    simpa [Dlarge, Dsmall] using hTotal
  linarith

end

end P312III
