import P312III.Thm4Range
import Mathlib.Data.Nat.Log

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.deprecated false

@[expose] public section

namespace P312III

open Finset

noncomputable section

/-- The real bound `K_l = (2 p_0)^l D_* η` for the numerators. -/
def coeffK (x : ℝ) (p0 l : ℕ) : ℝ :=
  (2 * (p0 : ℝ)) ^ l * Dstar x * eta x

/-- Ceiling bound for the multiplier in dyadic range `r`. -/
def lmultBound (x : ℝ) (p0 l r : ℕ) : ℕ :=
  Nat.ceil (coeffK x p0 l / ((2 ^ r : ℕ) : ℝ))

/-- Lower dyadic endpoint. -/
def qloR (r : ℕ) : ℕ := 2 ^ r

/-- Upper dyadic endpoint. -/
def qhiR (r : ℕ) : ℕ := 2 ^ (r + 1)

/-- Block size `j` for dyadic range `r`. -/
def jR (p0 r : ℕ) : ℕ := Nat.log p0 (8 * (qhiR r) ^ 2) + 1

/-- Right-hand side of the range-counting estimate. -/
def rangeR (x : ℝ) (F : Finset ℕ) (B p0 l f T0 r : ℕ) : ℝ :=
  ((2 * lmultBound x p0 l r + 1 : ℕ) : ℝ) *
    (Nat.choose F.card (jR p0 r) : ℝ) *
    (((F.card : ℝ) * smaxBound B p0) ^ (jR p0 r) /
      (Nat.factorial (jR p0 r) : ℝ)) *
    (((F.card : ℝ) * ravgBound F B p0 (qhiR r) T0) ^ (f - 2 * jR p0 r) /
      (Nat.factorial (f - 2 * jR p0 r) : ℝ))

lemma mem_primRange_of_prim {Qlo Qhi : ℕ} {c : ℤ × ℤ}
    (hpos : 0 < c.1) (hcop : Nat.Coprime c.1.natAbs c.2.natAbs)
    (hlo : Qlo ≤ max c.1.natAbs c.2.natAbs)
    (hhi : max c.1.natAbs c.2.natAbs ≤ Qhi) :
    c ∈ primRange Qlo Qhi := by
  unfold primRange primDirUpTo
  rw [Finset.mem_filter, Finset.mem_filter]
  constructor
  · constructor
    · rw [dirBox, Finset.mem_product]
      constructor
      · rw [Finset.mem_Icc]
        have hle : c.1.natAbs ≤ Qhi := le_trans (le_max_left _ _) hhi
        exact abs_le.mp (by rw [int_abs_eq_natAbs]; exact_mod_cast hle)
      · rw [Finset.mem_Icc]
        have hle : c.2.natAbs ≤ Qhi := le_trans (le_max_right _ _) hhi
        exact abs_le.mp (by rw [int_abs_eq_natAbs]; exact_mod_cast hle)
    · exact ⟨hpos, hcop⟩
  · exact hlo

lemma jR_pow_gt {p0 r : ℕ} (hp0 : 1 < p0) :
    8 * (qhiR r) ^ 2 < p0 ^ jR p0 r := by
  unfold jR
  have h := Nat.lt_pow_succ_log_self hp0 (8 * (qhiR r) ^ 2)
  simpa [Nat.succ_eq_add_one] using h

lemma jR_pow_pred_le {p0 r : ℕ} :
    p0 ^ (jR p0 r - 1) ≤ 8 * (qhiR r) ^ 2 := by
  unfold jR
  have hpos : 8 * (qhiR r) ^ 2 ≠ 0 := by
    have hq : 0 < qhiR r := by unfold qhiR; positivity
    positivity
  have h := Nat.pow_log_le_self p0 hpos
  simpa [Nat.add_sub_cancel] using h

/-- Covering `goodUnions` by dyadic direction ranges and applying the range
counting bound. -/
lemma card_goodUnions_le_sum_ranges {x : ℝ} {F : Finset ℕ} {B p0 l r0 R T0 f : ℕ}
    (hx : 0 < x) (hFp : ∀ p ∈ F, p.Prime) (hFne : F.Nonempty)
    (hFge : ∀ p ∈ F, p0 ≤ p) (hFlt : ∀ p ∈ F, p < 2 * p0)
    (hBlt : B < p0) (hp0_16 : 16 ≤ p0)
    (hfl : f ≤ l) (hpowfront : (2 * p0) ^ (l - f) < p0 ^ f)
    (hcut : 2 * (2 ^ r0) * B ≤ p0)
    (hR : Nat.ceil (coeffK x p0 l) ≤ 2 ^ R)
    (hT1 : 1 ≤ T0) (hT0 : T0 < 2 ^ r0)
    (h2j : ∀ r ∈ Finset.Icc r0 R, 2 * jR p0 r ≤ f) :
    ((goodUnions x F B l).card : ℝ) ≤
      ∑ r ∈ Finset.Icc r0 R, rangeR x F B p0 l f T0 r := by
  classical
  let G : Finset (Finset ℕ) := goodUnions x F B l
  let Knat : ℕ := Nat.ceil (coeffK x p0 l)
  have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
  have hD_nonneg : 0 ≤ Dstar x := by
    unfold Dstar
    exact Real.rpow_nonneg hx0 _
  have hη_nonneg : 0 ≤ eta x := le_of_lt (Real.exp_pos (-x))
  have hK_nonneg : 0 ≤ coeffK x p0 l := by
    unfold coeffK
    apply mul_nonneg
    · apply mul_nonneg (by positivity) hD_nonneg
    · exact hη_nonneg
  have hK_le_Knat : coeffK x p0 l ≤ (Knat : ℝ) := Nat.le_ceil _
  have hG_pow : ∀ U ∈ G, U ∈ F.powersetCard l := by
    intro U hU
    have hU' : U ∈ goodUnions x F B l := by simpa only [G] using hU
    exact (Finset.mem_filter.mp hU').1
  have hUF_of : ∀ U ∈ G, U ⊆ F := fun U hU =>
    (Finset.mem_powersetCard.mp (hG_pow U hU)).1
  have hUcard_of : ∀ U ∈ G, U.card = l := fun U hU =>
    (Finset.mem_powersetCard.mp (hG_pow U hU)).2
  have hpack : ∀ U (hU : U ∈ G), ∃ w : FrontWitness,
      PairOn x U B w.d w.d' ∧ LinIndep w.d w.d' ∧ 0 < w.c.1 ∧
        Nat.Coprime w.c.1.natAbs w.c.2.natAbs ∧ w.ell ≠ 0 ∧
        intRecipNum U w.d = w.ell * w.c.1 ∧
        intRecipNum U w.d' = w.ell * w.c.2 := by
    intro U hU
    have hU' : U ∈ goodUnions x F B l := by simpa only [G] using hU
    have hGood : GoodUnion x F B l U := (Finset.mem_filter.mp hU').2
    rcases exists_direction_prim hGood hFp hFge hBlt with
      ⟨d, d', c, ℓ, hp, hi, ha, hc, hℓ, hk, hk'⟩
    exact ⟨⟨d, d', c, ℓ⟩, hp, hi, ha, hc, hℓ, hk, hk'⟩
  let data : Finset ℕ → FrontWitness := fun U =>
    if hU : U ∈ G then Classical.choose (hpack U hU)
    else ⟨fun _ => 0, fun _ => 0, (0, 0), 0⟩
  have hdata_spec : ∀ U (hU : U ∈ G),
      PairOn x U B (data U).d (data U).d' ∧ LinIndep (data U).d (data U).d' ∧
        0 < (data U).c.1 ∧ Nat.Coprime (data U).c.1.natAbs (data U).c.2.natAbs ∧
        (data U).ell ≠ 0 ∧
        intRecipNum U (data U).d = (data U).ell * (data U).c.1 ∧
        intRecipNum U (data U).d' = (data U).ell * (data U).c.2 := by
    intro U hU
    have hdata_eq : data U = Classical.choose (hpack U hU) := by
      dsimp only [data]
      rw [dif_pos hU]
    rw [hdata_eq]
    exact Classical.choose_spec (hpack U hU)
  let cOf : Finset ℕ → ℤ × ℤ := fun U => (data U).c
  let ellOf : Finset ℕ → ℤ := fun U => (data U).ell
  let qOf : Finset ℕ → ℕ := fun U => max (cOf U).1.natAbs (cOf U).2.natAbs
  let rOf : Finset ℕ → ℕ := fun U => Nat.log 2 (qOf U)
  have hq_ge : ∀ U ∈ G, 2 ^ r0 ≤ qOf U := by
    intro U hU
    have hspec := hdata_spec U hU
    have hpair := hspec.1
    have hind := hspec.2.1
    have hcpos := hspec.2.2.1
    have hcop := hspec.2.2.2.1
    have hell_ne := hspec.2.2.2.2.1
    have hk := hspec.2.2.2.2.2.1
    have hk' := hspec.2.2.2.2.2.2
    by_contra hnotge
    have hqlt : qOf U < 2 ^ r0 := lt_of_not_ge hnotge
    have hpow_pos : 0 < 2 ^ r0 := by positivity
    have hqle : qOf U ≤ 2 ^ r0 - 1 := by omega
    have h2q : 2 * qOf U ≤ 2 * (2 ^ r0 - 1) := by omega
    have hmul : 2 * qOf U * B ≤ 2 * (2 ^ r0 - 1) * B :=
      Nat.mul_le_mul_right B h2q
    have hk_eq : 2 ^ r0 = 2 ^ r0 - 1 + 1 := (Nat.sub_add_cancel hpow_pos).symm
    have hrewrite : 2 * (2 ^ r0 - 1) * B + 2 * B = 2 * (2 ^ r0) * B := by
      calc 2 * (2 ^ r0 - 1) * B + 2 * B = 2 * ((2 ^ r0 - 1) + 1) * B := by ring
        _ = 2 * (2 ^ r0) * B := by rw [← hk_eq]
    have hsmall_nat : 2 * qOf U * B < p0 := by
      by_cases hB0 : B = 0
      · subst B
        have hp0pos : 0 < p0 := by omega
        simpa using hp0pos
      · have hBpos : 0 < B := Nat.pos_of_ne_zero hB0
        have hlt : 2 * (2 ^ r0 - 1) * B < 2 * (2 ^ r0) * B := by
          have hpos2B : 0 < 2 * B := Nat.mul_pos (by norm_num) hBpos
          omega
        exact lt_of_le_of_lt hmul (lt_of_lt_of_le hlt hcut)
    have hsmall : 2 * max (cOf U).1.natAbs (cOf U).2.natAbs * B < p0 := by
      simpa [qOf] using hsmall_nat
    have hUF : U ⊆ F := hUF_of U hU
    have hp0_le : ∀ p ∈ U, p0 ≤ p := fun p hp => hFge p (hUF hp)
    have hUprime : ∀ p ∈ U, p.Prime := fun p hp => hFp p (hUF hp)
    have hcontr := not_linIndep_of_small_direction (x := x) (U := U)
      (B := B) (p0 := p0) (d := (data U).d) (d' := (data U).d')
      (a := (cOf U).1) (a' := (cOf U).2) (ℓ := ellOf U)
      hp0_le hUprime hpair hcpos hk hk' hsmall
    exact hcontr hind
  have hq_le_K : ∀ U ∈ G, qOf U ≤ Knat := by
    intro U hU
    have hspec := hdata_spec U hU
    have hpair := hspec.1
    have hpair' := PairOn_swap hpair
    have hUF := hUF_of U hU
    have hUcard := hUcard_of U hU
    have hkd := abs_intRecipNum_le (x := x) (F := F) (U := U) (B := B)
      (l := l) (p0 := p0) hx hUF hUcard hFp hFlt hpair
    have hkd' := abs_intRecipNum_le (x := x) (F := F) (U := U) (B := B)
      (l := l) (p0 := p0) hx hUF hUcard hFp hFlt hpair'
    have hk_abs : |((intRecipNum U (data U).d : ℤ) : ℝ)| ≤ Knat := by
      refine le_trans ?_ hK_le_Knat
      simpa [coeffK] using hkd
    have hk'_abs : |((intRecipNum U (data U).d' : ℤ) : ℝ)| ≤ Knat := by
      refine le_trans ?_ hK_le_Knat
      simpa [coeffK] using hkd'
    have hk_nat : (intRecipNum U (data U).d).natAbs ≤ Knat := by
      have hcast : (((intRecipNum U (data U).d).natAbs : ℕ) : ℝ) ≤ (Knat : ℝ) := by
        rw [← int_abs_cast_real_eq_natAbs]
        exact hk_abs
      exact_mod_cast hcast
    have hk'_nat : (intRecipNum U (data U).d').natAbs ≤ Knat := by
      have hcast : (((intRecipNum U (data U).d').natAbs : ℕ) : ℝ) ≤ (Knat : ℝ) := by
        rw [← int_abs_cast_real_eq_natAbs]
        exact hk'_abs
      exact_mod_cast hcast
    have hk := hspec.2.2.2.2.2.1
    have hk' := hspec.2.2.2.2.2.2
    have hell_ne := hspec.2.2.2.2.1
    have hdecomp := natAbs_max_decomp (k := intRecipNum U (data U).d)
      (k' := intRecipNum U (data U).d') (a := (cOf U).1) (a' := (cOf U).2)
      (ℓ := ellOf U) hk hk'
    have hell1 : 1 ≤ (ellOf U).natAbs :=
      Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hell_ne)
    have hq_le_max : qOf U ≤ max (intRecipNum U (data U).d).natAbs
        (intRecipNum U (data U).d').natAbs := by
      rw [hdecomp]
      dsimp [qOf]
      calc max (cOf U).1.natAbs (cOf U).2.natAbs
          = 1 * max (cOf U).1.natAbs (cOf U).2.natAbs := by ring
        _ ≤ (ellOf U).natAbs * max (cOf U).1.natAbs (cOf U).2.natAbs :=
            Nat.mul_le_mul_right _ hell1
    exact le_trans hq_le_max (max_le hk_nat hk'_nat)
  have hq_pow_le : ∀ U ∈ G, 2 ^ rOf U ≤ qOf U := by
    intro U hU
    have hq_ne : qOf U ≠ 0 := by
      have hcpos := (hdata_spec U hU).2.2.1
      have hpos : 0 < (cOf U).1.natAbs :=
        Int.natAbs_pos.mpr (ne_of_gt hcpos)
      have hqpos : 0 < qOf U := by
        dsimp [qOf]
        exact lt_of_lt_of_le hpos (le_max_left _ _)
      exact Nat.pos_iff_ne_zero.mp hqpos
    exact Nat.pow_log_le_self 2 hq_ne
  have hq_lt_pow : ∀ U ∈ G, qOf U < 2 ^ (rOf U + 1) := by
    intro U hU
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (qOf U)
    simpa [rOf, Nat.succ_eq_add_one] using h
  have hr_ge : ∀ U ∈ G, r0 ≤ rOf U := by
    intro U hU
    dsimp [rOf]
    exact Nat.le_log_of_pow_le (by norm_num : 1 < 2) (hq_ge U hU)
  have hr_le : ∀ U ∈ G, rOf U ≤ R := by
    intro U hU
    have hqpow : qOf U ≤ 2 ^ R := le_trans (hq_le_K U hU) hR
    have hmono := Nat.log_mono_right (b := 2) hqpow
    have hlogpow : Nat.log 2 (2 ^ R) = R := Nat.log_pow (by norm_num : 1 < 2) R
    simpa [rOf, hlogpow] using hmono
  have hmap_r : Set.MapsTo rOf (G : Set (Finset ℕ))
      ((Finset.Icc r0 R : Finset ℕ) : Set ℕ) := by
    intro U hU
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨hr_ge U hU, hr_le U hU⟩
  have hcardG_nat : G.card = ∑ r ∈ Finset.Icc r0 R, (G.filter fun U => rOf U = r).card :=
    Finset.card_eq_sum_card_fiberwise hmap_r
  have hcardG_R : (G.card : ℝ) =
      ∑ r ∈ Finset.Icc r0 R, ((G.filter fun U => rOf U = r).card : ℝ) := by
    rw [hcardG_nat, Nat.cast_sum]
  rw [hcardG_R]
  apply Finset.sum_le_sum
  intro r hrI
  have hr := Finset.mem_Icc.mp hrI
  let Gr : Finset (Finset ℕ) := G.filter fun U => rOf U = r
  let Qlo : ℕ := qloR r
  let Qhi : ℕ := qhiR r
  let j : ℕ := jR p0 r
  let Lmult : ℕ := lmultBound x p0 l r
  let Ds : Finset (ℤ × ℤ) := primRange Qlo Qhi
  have hGr_pow : ∀ U ∈ Gr, U ∈ F.powersetCard l := by
    intro U hU
    exact hG_pow U (Finset.mem_filter.mp hU).1
  have hassign : ∀ U, U ∈ Gr →
      ∃ d d' : ℕ → ℤ, ∃ c ∈ Ds, ∃ ℓ : ℤ,
        PairOn x U B d d' ∧ LinIndep d d' ∧ |ℓ| ≤ (Lmult : ℤ) ∧
          intRecipNum U d = ℓ * c.1 ∧ intRecipNum U d' = ℓ * c.2 := by
    intro U hUgr
    have hUG : U ∈ G := (Finset.mem_filter.mp hUgr).1
    have hrEq : rOf U = r := (Finset.mem_filter.mp hUgr).2
    have hspec := hdata_spec U hUG
    have hpair := hspec.1
    have hind := hspec.2.1
    have hcpos := hspec.2.2.1
    have hcop := hspec.2.2.2.1
    have hell_ne := hspec.2.2.2.2.1
    have hk := hspec.2.2.2.2.2.1
    have hk' := hspec.2.2.2.2.2.2
    have hpowle := hq_pow_le U hUG
    have hrw : 2 ^ r ≤ qOf U := by rwa [hrEq] at hpowle
    have hqrp : qOf U < 2 ^ (r + 1) := by
      have hlt := hq_lt_pow U hUG
      rwa [hrEq] at hlt
    have hc_mem : cOf U ∈ Ds := by
      apply mem_primRange_of_prim (Qlo := Qlo) (Qhi := Qhi)
      · exact hcpos
      · exact hcop
      · simpa [Qlo, qloR, qOf] using hrw
      · simpa [Qhi, qhiR, qOf] using le_of_lt hqrp
    have hUF : U ⊆ F := hUF_of U hUG
    have hUcard : U.card = l := hUcard_of U hUG
    have hpair' := PairOn_swap hpair
    have hkd := abs_intRecipNum_le (x := x) (F := F) (U := U) (B := B)
      (l := l) (p0 := p0) hx hUF hUcard hFp hFlt hpair
    have hkd' := abs_intRecipNum_le (x := x) (F := F) (U := U) (B := B)
      (l := l) (p0 := p0) hx hUF hUcard hFp hFlt hpair'
    have hk_abs : |((intRecipNum U (data U).d : ℤ) : ℝ)| ≤ coeffK x p0 l := by
      simpa [coeffK] using hkd
    have hk'_abs : |((intRecipNum U (data U).d' : ℤ) : ℝ)| ≤ coeffK x p0 l := by
      simpa [coeffK] using hkd'
    have hQpos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
    have hqlo_nat : 2 ^ r ≤ max (cOf U).1.natAbs (cOf U).2.natAbs := by
      simpa [qOf] using hrw
    have hℓ_real := abs_multiplier_le_Kdiv (k := intRecipNum U (data U).d)
      (k' := intRecipNum U (data U).d') (a := (cOf U).1) (a' := (cOf U).2)
      (ℓ := ellOf U) (K := coeffK x p0 l) (Qlo := 2 ^ r)
      hk_abs hk'_abs hk hk' hQpos hqlo_nat
    have hceil_ge : coeffK x p0 l / ((2 ^ r : ℕ) : ℝ) ≤ (Lmult : ℝ) := by
      dsimp only [Lmult, lmultBound]
      exact Nat.le_ceil _
    have hℓ_real2 : |((ellOf U : ℤ) : ℝ)| ≤ (Lmult : ℝ) := le_trans hℓ_real hceil_ge
    have hℓ_int : |ellOf U| ≤ (Lmult : ℤ) := by
      have hL : ((|ellOf U| : ℤ) : ℝ) = |((ellOf U : ℤ) : ℝ)| := by
        rw [int_abs_eq_natAbs (ellOf U), int_abs_cast_real_eq_natAbs (ellOf U)]
        simp
      have hcast : ((|ellOf U| : ℤ) : ℝ) ≤ (Lmult : ℝ) := by
        rw [hL]
        exact hℓ_real2
      exact_mod_cast hcast
    refine ⟨(data U).d, (data U).d', cOf U, hc_mem, ellOf U, hpair, hind, ?_, hk, hk'⟩
    exact hℓ_int
  have hDs_prim : ∀ c ∈ Ds, 0 < c.1 ∧ Nat.Coprime c.1.natAbs c.2.natAbs := by
    intro c hc
    rcases mem_primRange_props hc with ⟨h1, h2, _, _⟩
    exact ⟨h1, h2⟩
  have hDs_lo : ∀ c ∈ Ds, Qlo ≤ max c.1.natAbs c.2.natAbs := fun c hc =>
    (mem_primRange_props hc).2.2.1
  have hDs_hi : ∀ c ∈ Ds, max c.1.natAbs c.2.natAbs ≤ Qhi := fun c hc =>
    (mem_primRange_props hc).2.2.2
  have hprod_j : 8 * Qhi ^ 2 < p0 ^ j := by
    dsimp only [Qhi, qhiR, j, jR]
    exact jR_pow_gt (by omega : 1 < p0)
  have hT0Q : T0 < Qlo := by
    have hpowle : 2 ^ r0 ≤ 2 ^ r := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hr.1
      exact this
    exact lt_of_lt_of_le hT0 (by simpa [Qlo, qloR] using hpowle)
  have h2jr : 2 * j ≤ f := by
    simpa [j, jR] using h2j r hrI
  have hbound := card_range_goodUnions_le (x := x) (F := F) (B := B) (p0 := p0)
    (Qlo := Qlo) (Qhi := Qhi) (j := j) (f := f) (l := l) (T0 := T0)
    (Lmult := Lmult) (Ds := Ds) Gr hGr_pow hFp hFne hFge hFlt hBlt hp0_16
    hpowfront hfl hDs_prim hDs_lo hDs_hi hprod_j h2jr hT1 hT0Q hassign
  simpa [rangeR, Gr, Qlo, Qhi, j, jR, Lmult, qloR, qhiR] using hbound

end

end P312III
