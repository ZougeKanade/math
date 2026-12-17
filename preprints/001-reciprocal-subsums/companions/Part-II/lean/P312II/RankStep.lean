module

public import P312II.RankIterBase
public import P312II.ShrinkTable

/-! The one-step rank iteration: a level-(i+1) table cannot have rank below Mi1. -/

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option linter.style.haveILetI false
set_option maxHeartbeats 3000000

lemma rank_step
    (x y T0 a0 Mi Mi1 : ℝ) (i N n : ℕ)
    (hN : N = Nat.ceil (10 * L x))
    (hn : n = Nat.ceil (7 * (iterDeg x i : ℝ) * (x / y)))
    (hx : 1 ≤ x) (hL : 2 ≤ L x) (hy : 0 < y) (hylog2 : Real.log 2 < y)
    (ha0 : 20 * L x ≤ a0)
    (hT0 : (Nat.ceil (7 * (x / y)) : ℝ) ≤ T0)
    (hMi : 0 < Mi) (hMi1 : 0 < Mi1)
    (hexp : 2 * L x + y / 2 + 4 * x * (iterDeg x i : ℝ) ≤
      5 * (iterDeg x i : ℝ) * x)
    (hbig : Real.log 2 + 2 * L x + y / 2 + 4 * (iterDeg x i : ℝ) * L x < y)
    (hVnum : 2 + y / 2 + 4 * (iterDeg x i : ℝ) * L x + 2 * L x ≤
      (3 / 5 : ℝ) * y)
    (hbase : ∀ S : TableData, Level x y T0 a0 i S →
      Mi ≤ (Hd S S.P (iterDeg x i) : ℝ))
    (hEa : 40 * (N : ℝ) * (1 + Mi1 / Mi) < a0)
    (hET : 40 * (N : ℝ) * (n : ℝ) * (1 + Mi1 / Mi) < T0) :
    ∀ S : TableData, Level x y T0 a0 (i + 1) S →
      Mi1 ≤ (Hd S S.P (iterDeg x (i + 1)) : ℝ) := by
  classical
  let d : ℕ := iterDeg x i
  let dnext : ℕ := iterDeg x (i + 1)
  let E : ℝ := 40 * (1 + Mi1 / Mi)
  let B : ℕ := 2 * Nat.floor (x ^ 4)
  have hL1 : 1 ≤ L x := by linarith
  have hLpos : 0 < L x := by linarith
  have hxgt : 1 < x := by
    by_contra hle
    replace hle : x ≤ 1 := le_of_not_gt hle
    have hxe : x = 1 := le_antisymm hle hx
    rw [hxe] at hL
    norm_num [L] at hL
  have hypos : 0 < y := hy
  have ha0pos : 0 < a0 := by nlinarith
  have hT0pos : 0 < T0 := by
    have hc := Nat.le_ceil (7 * (x / y))
    have hp : (0 : ℝ) < 7 * (x / y) := by positivity
    linarith
  have hEpos : 0 < E := by dsimp [E]; positivity
  have hEa' : (N : ℝ) * E < a0 := by dsimp [E]; linarith [hEa]
  have hET' : (N : ℝ) * (n : ℝ) * E < T0 := by dsimp [E]; linarith [hET]
  have hNge : (1 : ℝ) ≤ N := by
    have hc : (10 * L x : ℝ) ≤ (N : ℝ) := by
      rw [hN]; exact Nat.le_ceil _
    linarith
  have hd1 : 1 ≤ d := by dsimp [d]; exact iterDeg_pos hLpos i
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have htwoX : (2 : ℝ) < Real.exp y := by
    have h := Real.exp_lt_exp.mpr hylog2
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    exact h
  have hHB : B < 2 ^ N := by
    have hb := hash_bound hx hL1
    rw [← hN] at hb
    have hfl : (Nat.floor (x ^ 4) : ℝ) ≤ x ^ 4 := Nat.floor_le (by positivity)
    have hBreal : (B : ℝ) < (2 : ℝ) ^ N := by
      dsimp [B]
      push_cast
      nlinarith [hb, hfl]
    exact_mod_cast hBreal
  have hBlt : B / 2 ^ N < 1 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ N)]
    simpa using hHB
  intro S hS1
  have hpowle : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (i + 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_succ i)
  have hS_i : Level x y T0 a0 i S := by
    refine ⟨hS1.1, le_trans ?_ hS1.2.1, le_trans ?_ hS1.2.2⟩
    · simpa [mul_comm] using mul_le_mul_of_nonneg_right hpowle hT0pos.le
    · simpa [mul_comm] using mul_le_mul_of_nonneg_right hpowle ha0pos.le
  have hbaseS := hbase S hS_i
  by_contra hcon
  have hlt : (Hd S S.P dnext : ℝ) < Mi1 := lt_of_not_ge hcon
  have hspreadS : ∀ p ∈ S.P, ∀ q ∈ S.Q, ∀ q' ∈ S.Q,
      (S.v p q - S.v p q').natAbs ≤ B := by
    intro p hp q hq q' hq'
    have hvp := (TableData.admissible_entry hS1.1 hp hq).2
    have hvp' := (TableData.admissible_entry hS1.1 hp hq').2
    have htri : (S.v p q - S.v p q').natAbs ≤
        (S.v p q).natAbs + (S.v p q').natAbs := by
      simpa [sub_eq_add_neg] using Int.natAbs_add_le (S.v p q) (-S.v p q')
    dsimp [B]
    omega
  have hiter : ∀ j ≤ N, ∃ Sj : TableData,
      Level x y T0 a0 i Sj ∧
      (S.P.card : ℝ) ≤ (Sj.P.card : ℝ) + (j : ℝ) * (n : ℝ) * E ∧
      tableA S ≤ tableA Sj + (j : ℝ) * E ∧
      Hd Sj Sj.P dnext ≤ Hd S S.P dnext ∧
      (∀ p ∈ Sj.P, ∀ q ∈ Sj.Q, ∀ q' ∈ Sj.Q,
        (Sj.v p q - Sj.v p q').natAbs ≤ B / 2 ^ j) := by
    intro j
    induction j with
    | zero =>
        intro hjN
        refine ⟨S, hS_i, ?_, ?_, le_rfl, ?_⟩
        · simp
        · simp
        · intro p hp q hq q' hq'
          simpa using hspreadS p hp q hq q' hq'
    | succ j ih =>
        intro hjN
        have hjle : j ≤ N := Nat.le_of_succ_le hjN
        obtain ⟨Sj, hLevj, hcardj, hAj, hDj, hspj⟩ := ih hjle
        let rj : ℕ := Hd Sj Sj.P d
        let hj : ℕ := Hd Sj Sj.P dnext
        have hbasej := hbase Sj hLevj
        have hrj_ge : Mi ≤ (rj : ℝ) := by simpa [rj, d] using hbasej
        have hrj_pos : (0 : ℝ) < (rj : ℝ) := lt_of_lt_of_le hMi hrj_ge
        have hrj0 : 0 < rj := by exact_mod_cast hrj_pos
        have hDjle : (Hd Sj Sj.P dnext : ℝ) ≤ (Hd S S.P dnext : ℝ) := by
          exact_mod_cast hDj
        have hDltj : (hj : ℝ) < Mi1 := by
          change (Hd Sj Sj.P dnext : ℝ) < Mi1
          exact lt_of_le_of_lt hDjle hlt
        have hratio_le : (hj : ℝ) / (rj : ℝ) ≤ Mi1 / Mi := by
          rw [div_le_div_iff₀ hrj_pos hMi]
          exact mul_le_mul hDltj.le hrj_ge hMi.le hMi1.le
        have hshr_leE : (shrinkE rj hj : ℝ) ≤ E := by
          have h1 := shrinkE_le_real rj hj hrj0
          dsimp [E]
          nlinarith [h1, hratio_le]
        have hshr_lt_a0 : (shrinkE rj hj : ℝ) < a0 := by
          have hle : (shrinkE rj hj : ℝ) ≤ E := hshr_leE
          have hEle : E ≤ (N : ℝ) * E := by
            simpa using mul_le_mul_of_nonneg_right hNge hEpos.le
          linarith
        have hgap : (n : ℝ) * (shrinkE rj hj : ℝ) < (Sj.P.card : ℝ) := by
          have hE_le_N : E ≤ (N : ℝ) * E := by
            simpa using mul_le_mul_of_nonneg_right hNge hEpos.le
          have hmul1 : (n : ℝ) * (shrinkE rj hj : ℝ) ≤ (n : ℝ) * E :=
            mul_le_mul_of_nonneg_left hshr_leE (by positivity)
          have hmul2 : (n : ℝ) * E ≤ (N : ℝ) * (n : ℝ) * E := by
            have := mul_le_mul_of_nonneg_right hE_le_N (by positivity : (0 : ℝ) ≤ (n : ℝ))
            nlinarith
          have hT0le : T0 ≤ (2 : ℝ) ^ i * T0 :=
            le_mul_of_one_le_left hT0pos.le (one_le_two_pow i)
          have hcardT0 : T0 ≤ (Sj.P.card : ℝ) :=
            le_trans hT0le hLevj.2.1
          linarith [hET']
        have hrestrict : ∀ I ⊆ Sj.P, (n : ℝ) ≤ (I.card : ℝ) →
            Hd Sj Sj.P d < 2 * Hd Sj I d := by
          intro I hI hIcard
          have h7 : 7 * (d : ℝ) * (x / y) ≤ (n : ℝ) := by
            rw [hn]
            exact Nat.le_ceil _
          have hR := Hd_restrict_gt_half_of Sj hLevj.1 hx hy d hd1 hI
            (le_trans h7 hIcard) hexp hbig hVnum
          exact_mod_cast hR
        have h4r : 4 ≤ rj := by
          have h4 := level_Hd_one_ge_four Sj hLevj hxgt hy hL ha0 hT0
          have hle := Hd_one_le Sj Sj.P hd1
          have hleR : (Hd Sj Sj.P 1 : ℝ) ≤ (Hd Sj Sj.P d : ℝ) := by exact_mod_cast hle
          have : (4 : ℝ) ≤ (rj : ℝ) := le_trans h4 hleR
          exact_mod_cast this
        have hodd : ∀ p ∈ Sj.P, p ≠ 2 := by
          intro p hp hp2
          have hcol := TableData.admissible_col hLevj.1 hp
          rw [hp2] at hcol
          exact (lt_irrefl (Real.exp y)) (lt_of_le_of_lt hcol htwoX)
        obtain ⟨hu, hM, hMu, hDdeg⟩ := shrink_params hx hL1 d hd1
        have hu' : 4 * (x ^ 2) ^ 2 < (2 : ℝ) ^ N := by
          simpa [hN] using hu
        have hDdeg' : d + 2 * (Nat.ceil (100 * (d : ℝ) * L x) + N) ≤ dnext := by
          simpa [hN, d, dnext] using hDdeg
        have hMuN := hMu
        rw [← hN] at hMuN
        have hMu' : (0 : ℕ) < 2 * (Nat.ceil (100 * (d : ℝ) * L x) + N) := by
          exact_mod_cast hMuN
        obtain ⟨T', hAdm', hsub, hcardloss, hAloss, hmonoD, hspread'⟩ :=
          exists_shrink Sj hLevj.1 hx hL1 hd1 h4r hu' hM hMu' hDdeg'
            hrestrict hspj hgap hodd
        have hLev' : Level x y T0 a0 i T' := by
          have hcardlossR : (Sj.P.card : ℝ) ≤
              (T'.P.card : ℝ) + (n : ℝ) * (shrinkE rj hj : ℝ) := by
            exact_mod_cast hcardloss
          have hAlossR : tableA Sj - tableA T' ≤ (shrinkE rj hj : ℝ) := hAloss
          have hmul1 : (n : ℝ) * (shrinkE rj hj : ℝ) ≤ (n : ℝ) * E :=
            mul_le_mul_of_nonneg_left hshr_leE (by positivity)
          have hmul2 : (n : ℝ) * E ≤ (N : ℝ) * (n : ℝ) * E := by
            have hEleN : E ≤ (N : ℝ) * E := by
              simpa using mul_le_mul_of_nonneg_right hNge hEpos.le
            have := mul_le_mul_of_nonneg_left hEleN (by positivity : (0 : ℝ) ≤ (n : ℝ))
            nlinarith
          have hcoeffN : (j : ℝ) * (n : ℝ) * E + (n : ℝ) * E ≤ (N : ℝ) * (n : ℝ) * E := by
            have hjs : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hjN
            calc (j : ℝ) * (n : ℝ) * E + (n : ℝ) * E = ((j : ℝ) + 1) * ((n : ℝ) * E) := by ring
              _ ≤ (N : ℝ) * ((n : ℝ) * E) :=
                  mul_le_mul_of_nonneg_right hjs (by positivity)
              _ = (N : ℝ) * (n : ℝ) * E := by ring
          have hcardT' : (2 : ℝ) ^ i * T0 ≤ (T'.P.card : ℝ) := by
            have h1 : (S.P.card : ℝ) ≤ (T'.P.card : ℝ) + (j : ℝ) * (n : ℝ) * E +
                (n : ℝ) * (shrinkE rj hj : ℝ) := by linarith [hcardj, hcardlossR]
            have hpowge : (2 : ℝ) ^ i * T0 ≤ (2 : ℝ) ^ (i + 1) * T0 - T0 := by
              rw [pow_succ]
              nlinarith [one_le_two_pow i, hT0pos]
            linarith [hS1.2.1, h1, hmul1, hcoeffN, hET']
          refine ⟨hAdm', hcardT', ?_⟩
          · have h1 : tableA S ≤ tableA T' + (j : ℝ) * E + (shrinkE rj hj : ℝ) := by
              linarith [hAj, hAlossR]
            have hje : (j : ℝ) * E + (shrinkE rj hj : ℝ) ≤ (N : ℝ) * E := by
              have hjs : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hjN
              nlinarith [hshr_leE, hjs, hEpos]
            have hpowge2 : (2 : ℝ) ^ i * a0 ≤ (2 : ℝ) ^ (i + 1) * a0 - a0 := by
              rw [pow_succ]
              nlinarith [one_le_two_pow i, ha0pos]
            linarith [hS1.2.2, h1, hje, hEa', hpowge2]
        have hcardj' : (S.P.card : ℝ) ≤ (T'.P.card : ℝ) +
            ((j + 1 : ℕ) : ℝ) * (n : ℝ) * E := by
          have hcardlossR : (Sj.P.card : ℝ) ≤
              (T'.P.card : ℝ) + (n : ℝ) * (shrinkE rj hj : ℝ) := by
            exact_mod_cast hcardloss
          have hmul : (n : ℝ) * (shrinkE rj hj : ℝ) ≤ (n : ℝ) * E :=
            mul_le_mul_of_nonneg_left hshr_leE (by positivity)
          have hcast : ((j + 1 : ℕ) : ℝ) * (n : ℝ) * E =
              (j : ℝ) * (n : ℝ) * E + (n : ℝ) * E := by
            push_cast
            ring
          rw [hcast]
          linarith [hcardj, hcardlossR, hmul]
        have hAj' : tableA S ≤ tableA T' + ((j + 1 : ℕ) : ℝ) * E := by
          have hcast : ((j + 1 : ℕ) : ℝ) * E = (j : ℝ) * E + E := by
            push_cast
            ring
          rw [hcast]
          linarith [hAj, hAloss, hshr_leE]
        have hdnext1 : 1 ≤ dnext := by
          dsimp [dnext]; exact iterDeg_pos hLpos (i + 1)
        have hD' : Hd T' T'.P dnext ≤ Hd S S.P dnext :=
          le_trans (hmonoD dnext hdnext1) hDj
        have hsp' : ∀ p ∈ T'.P, ∀ q ∈ T'.Q, ∀ q' ∈ T'.Q,
            (T'.v p q - T'.v p q').natAbs ≤ B / 2 ^ (j + 1) := by
          intro p hp q hq q' hq'
          have h := hspread' p hp q hq q' hq'
          calc (T'.v p q - T'.v p q').natAbs ≤ (B / 2 ^ j) / 2 := h
            _ = B / 2 ^ (j + 1) := by
              rw [Nat.div_div_eq_div_mul, pow_succ]
        exact ⟨T', hLev', hcardj', hAj', hD', hsp'⟩
  obtain ⟨SN, hLevN, hcardN, hAN, hDN, hspN⟩ := hiter N le_rfl
  have hpow := one_le_two_pow i
  have hT0le : T0 ≤ (2 : ℝ) ^ i * T0 :=
    le_mul_of_one_le_left hT0pos.le hpow
  have ha0le : a0 ≤ (2 : ℝ) ^ i * a0 :=
    le_mul_of_one_le_left ha0pos.le hpow
  have hT0_le_card : T0 ≤ (SN.P.card : ℝ) := le_trans hT0le hLevN.2.1
  have ha0_le_tab : a0 ≤ tableA SN := le_trans ha0le hLevN.2.2
  have hQgt : 1 < SN.Q.card := by
    by_contra hqle
    replace hqle : SN.Q.card ≤ 1 := le_of_not_gt hqle
    have hqpos : 0 < SN.Q.card := Finset.card_pos.mpr hLevN.1.2.1
    have hqeq : SN.Q.card = 1 := by omega
    have hzero : tableA SN = 0 := by
      simp [tableA, hqeq]
    linarith
  have hspread_zero : ∀ p ∈ SN.P, ∀ q ∈ SN.Q, ∀ q' ∈ SN.Q,
      SN.v p q = SN.v p q' := by
    intro p hp q hq q' hq'
    have h := hspN p hp q hq q' hq'
    have hz : (SN.v p q - SN.v p q').natAbs = 0 := by omega
    have hsub := Int.natAbs_eq_zero.mp hz
    exact sub_eq_zero.mp hsub
  have h7g : 7 * (x / y) ≤ (SN.P.card : ℝ) := by
    have hc := Nat.le_ceil (7 * (x / y))
    linarith
  exact card_lt_of_constant_columns SN hLevN.1 hx hy hQgt hspread_zero h7g

end
end P312II
