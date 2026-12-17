import P312III.Thm4TwoExt
import P312III.Thm4Sample
import P312III.Thm4Class2
import P312III.Thm4High

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.deprecated false

@[expose] public section

namespace P312III

open Finset Filter

noncomputable section

lemma floor_ge_half_of_two_le {y : ℝ} (hy : 2 ≤ y) : y / 2 ≤ (Nat.floor y : ℝ) := by
  have hlt : y < (Nat.floor y : ℝ) + 1 := Nat.lt_floor_add_one y
  have hle : (Nat.floor y : ℝ) ≤ y := Nat.floor_le (by linarith)
  linarith

lemma exactShortSets_prob_bound {x C1 : ℝ} {F : Finset ℕ} {p0 l : ℕ}
    (hs : AnalyticSmall x)
    (hFp : ∀ p ∈ F, p.Prime) (hFne : F.Nonempty)
    (hp0F : p0 ∈ F) (hmin : ∀ p ∈ F, p0 ≤ p)
    (hFlt : ∀ p ∈ F, p < 2 * p0)
    (hp0dom : x ^ (2 - delta) ≤ (p0 : ℝ))
    (hMlo : (1 + (1 - delta)) * L x - 4 * Real.log (L x) ≤ Real.log (F.card : ℝ))
    (hMhi : Real.log (F.card : ℝ) ≤ (1 + (1 - delta)) * L x)
    (hγhi : gammaOf x p0 ≤ 2.34)
    (hl1 : 1 ≤ l)
    (hl_beta : (l : ℝ) ≤ beta * (nSample x p0 : ℝ)) :
    ((exactShortSets x F (Bbox x p0) l).card : ℝ) /
        (Nat.choose F.card l : ℝ) ≤ Real.exp (-(1 / 100000000 : ℝ) * x) := by
  classical
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hLbig := hs.hL_big
  have hL1 := hs.L_ge_one
  have hx1 := hs.x_ge_one
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγlo := gamma_lower hs hp0dom
  have hγgt1 : (1 : ℝ) < gammaOf x p0 := by
    have hdlt : delta < 1 := by unfold delta; norm_num
    linarith
  have hγm1pos : 0 < gammaOf x p0 - 1 := by linarith
  have hγm1le : gammaOf x p0 - 1 ≤ 1.34 := by linarith
  have hxL_big : (250000000 : ℝ) ≤ x / L x := by
    have hq := hs.x_ge_L_sq_div
    have h1 : L x / 4 ≤ x / L x := by
      rw [le_div_iff₀ hLpos]; nlinarith [hq]
    linarith
  have hLleX : L x ≤ x / 1000000 := by
    have hq := hs.x_ge_L_sq_div
    have h1 : L x * 1000000 ≤ (L x) ^ 2 / 4 := by nlinarith [hLbig]
    nlinarith [hq]
  -- lower bound for F.card
  have hF_ge_exp : x ^ (2 - delta) / (L x) ^ 4 ≤ (F.card : ℝ) := by
    have hRpos : 0 < (1 + (1 - delta)) * L x - 4 * Real.log (L x) := by
      have hlogL := hs.logL_le
      have hd1 : (0 : ℝ) ≤ 1 - delta := by have := delta_pos; unfold delta; norm_num
      have h1 : L x ≤ (1 + (1 - delta)) * L x := by
        have hnn : 0 ≤ (1 - delta) * L x := mul_nonneg hd1 (le_of_lt hLpos)
        have hrew : (1 + (1 - delta)) * L x = L x + (1 - delta) * L x := by ring
        rw [hrew]; linarith
      have h2 : 4 * Real.log (L x) ≤ 4 * (L x / 1000000000) := by linarith
      have h3 : 4 * (L x / 1000000000) ≤ L x / 2 := by linarith
      linarith
    have hlogpos : 0 < Real.log (F.card : ℝ) := lt_of_lt_of_le hRpos hMlo
    have hFpos : (0 : ℝ) < (F.card : ℝ) := by
      by_contra hnot
      have hle0 : (F.card : ℝ) ≤ 0 := le_of_not_gt hnot
      have hnn : 0 ≤ (F.card : ℝ) := Nat.cast_nonneg _
      have h0 : (F.card : ℝ) = 0 := le_antisymm hle0 hnn
      rw [h0] at hlogpos; simp at hlogpos
    have hFge := Real.exp_le_exp.mpr hMlo
    rw [Real.exp_log hFpos] at hFge
    have hexp_eq : Real.exp ((1 + (1 - delta)) * L x - 4 * Real.log (L x)) =
        x ^ (2 - delta) / (L x) ^ 4 := by
      have hE : (1 + (1 - delta)) * L x = (2 - delta) * L x := by ring
      have h4 : (4 : ℝ) * Real.log (L x) = (4 : ℕ) * Real.log (L x) := by push_cast; ring
      rw [hE, Real.exp_sub, h4, Real.exp_nat_mul, Real.exp_log hLpos,
        ← log_rpow_x_eq hx0, Real.exp_log (Real.rpow_pos_of_pos hx0 _)]
    rwa [hexp_eq] at hFge
  have hlogterms := x_rpow_ge_log_terms hs
  have hFbig : 4 * x / L x + 2 ≤ (F.card : ℝ) := by
    have hL4pos : (0 : ℝ) < (L x) ^ 4 := by positivity
    have hXge : 4 * x / L x + 2 ≤ x ^ (2 - delta) / (L x) ^ 4 := by
      rw [le_div_iff₀ hL4pos]
      have heq : (4 * x / L x + 2) * (L x) ^ 4 = 4 * x * (L x) ^ 3 + 2 * (L x) ^ 4 := by
        field_simp [ne_of_gt hLpos]
      rw [heq]
      have h1 := hlogterms.1; have h2 := hlogterms.2; linarith
    exact le_trans hXge hF_ge_exp
  -- definitions
  set n : ℕ := nSample x p0
  set j0 : ℕ := Nat.floor (sigma61 * (n : ℝ) / 2)
  have hns_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hsig_pos : 0 < sigma61 := by unfold sigma61; norm_num
  have hns_le : (n : ℝ) ≤ 2 * x / L x := by
    dsimp [n]; exact nSample_le_two hs hp0dom hγhi
  have hn_ge : (125000000 : ℝ) ≤ (n : ℝ) := by
    have hnlow := nSample_lower hs hp0dom
    have h1 : x / ((gammaOf x p0 - 1) * L x) = (x / L x) / (gammaOf x p0 - 1) := by
      field_simp [ne_of_gt hLpos, ne_of_gt hγm1pos]
    have h2 : (x / L x) / 2 ≤ (x / L x) / (gammaOf x p0 - 1) :=
      div_le_div_of_nonneg_left (by positivity) hγm1pos (by linarith [hγm1le])
    have h3 : (125000000 : ℝ) ≤ (x / L x) / 2 := by linarith [hxL_big]
    have hnlow' : x / ((gammaOf x p0 - 1) * L x) ≤ (n : ℝ) := by dsimp [n]; exact hnlow
    linarith
  have hy_ge2 : 2 ≤ sigma61 * (n : ℝ) / 2 := by
    have hsig : sigma61 = 1 / 1000000 := rfl
    rw [hsig]; nlinarith [hn_ge]
  have hj0_le : (j0 : ℝ) ≤ sigma61 * (n : ℝ) / 2 := by
    dsimp [j0]; exact Nat.floor_le (by positivity)
  have hj0_ge : sigma61 * (n : ℝ) / 4 ≤ (j0 : ℝ) := by
    have h := floor_ge_half_of_two_le hy_ge2
    linarith
  have hj0_gt_real_one : (1 : ℝ) ≤ (j0 : ℝ) := by
    have hsig : sigma61 = 1 / 1000000 := rfl
    rw [hsig] at hj0_ge
    nlinarith [hj0_ge, hn_ge]
  have hj0_ge1 : 1 ≤ j0 := by exact_mod_cast hj0_gt_real_one
  have hsmall : ((j0 + 1 : ℝ) * (2 : ℝ) ^ (4 * l)) ≤
      Real.exp ((marginEta / 2) * x) := by
    have hj_le : (j0 : ℝ) + 1 ≤ 4 * (n : ℝ) := by
      have h1 : (j0 : ℝ) + 1 ≤ sigma61 * (n : ℝ) := by
        have hsig : sigma61 = 1 / 1000000 := rfl
        have : (1 : ℝ) ≤ sigma61 * (n : ℝ) / 2 := by rw [hsig]; nlinarith [hn_ge]
        nlinarith [hj0_le]
      have h2 : sigma61 * (n : ℝ) ≤ 4 * (n : ℝ) := by
        have hsig : sigma61 = 1 / 1000000 := rfl
        rw [hsig]; nlinarith [hns_nn]
      linarith
    have hl_le_n : (l : ℝ) ≤ (n : ℝ) := by
      have hb : beta ≤ 1 := by unfold beta; norm_num
      have := mul_le_mul_of_nonneg_right hb hns_nn
      dsimp [n] at hl_beta
      linarith
    have hsum_le : (j0 : ℝ) + 1 + 4 * (l : ℝ) ≤ (marginEta / 2) * x := by
      have h1 : (j0 : ℝ) + 1 + 4 * (l : ℝ) ≤ 4 * (n : ℝ) + 4 * (n : ℝ) := by linarith
      have h2 : 4 * (n : ℝ) + 4 * (n : ℝ) = 8 * (n : ℝ) := by ring
      have h3 : 8 * (n : ℝ) ≤ 8 * (2 * x / L x) :=
        mul_le_mul_of_nonneg_left hns_le (by norm_num)
      have h4 : 8 * (2 * x / L x) ≤ (marginEta / 2) * x := by
        have hcoef : (16 : ℝ) / L x ≤ marginEta / 2 := by
          unfold marginEta
          rw [div_le_iff₀ hLpos]; nlinarith [hLbig]
        have hm := mul_le_mul_of_nonneg_right hcoef (le_of_lt hx0)
        have heq1 : (16 / L x) * x = 8 * (2 * x / L x) := by
          field_simp [ne_of_gt hLpos]; ring
        have heq2 : (marginEta / 2) * x = (marginEta / 2) * x := rfl
        linarith
      linarith
    have hpow_log : (2 : ℝ) ^ (4 * l) ≤ Real.exp (4 * (l : ℝ)) := by
      have hpow_eq : (2 : ℝ) ^ (4 * l) = Real.exp (((4 * l : ℕ) : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [hpow_eq]
      apply Real.exp_le_exp.mpr
      push_cast
      have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
      nlinarith [hlog2le, hl0]
    have hj_exp : (j0 : ℝ) + 1 ≤ Real.exp ((j0 : ℝ) + 1) := by
      have := Real.add_one_le_exp ((j0 : ℝ) + 1)
      linarith
    have hprod : (j0 : ℝ) + 1 ≤ Real.exp ((j0 : ℝ) + 1) := hj_exp
    have hmul1 := mul_le_mul hprod hpow_log (by positivity) (le_of_lt (Real.exp_pos _))
    have hadd : Real.exp ((j0 : ℝ) + 1) * Real.exp (4 * (l : ℝ)) =
        Real.exp ((j0 : ℝ) + 1 + 4 * (l : ℝ)) := by rw [← Real.exp_add]
    have hfinal := le_trans hmul1 (le_of_eq hadd)
    exact le_trans hfinal (Real.exp_le_exp.mpr hsum_le)
  -- no small l
  by_cases hcase : l < j0
  · have hempty : exactShortSets x F (Bbox x p0) l = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro U hU
      rcases mem_exactShortSets.mp hU with ⟨hUF, hUcard, d, hzero, hne, hb, hsum⟩
      have hUne : U.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hU0
        rw [hU0] at hUcard
        simp at hUcard
        omega
      have hUprime : ∀ p ∈ U, p.Prime := fun p hp => hFp p (hUF hp)
      -- Bbox is strictly smaller than every p in U
      have hBlt : ∀ p ∈ U, |d p| < (p : ℤ) := by
        intro p hp
        have hpF : p ∈ F := hUF hp
        have hpp : p.Prime := hFp p hpF
        have hpge16 : 16 ≤ p := le_trans (p0_ge_16 hs hp0dom) (hmin p hpF)
        have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
        have hboundR : |(d p : ℝ)| ≤ (Bbox x p0 : ℝ) := by
          have := hb p hp
          exact_mod_cast this
        have hBbound : (Bbox x p0 : ℝ) < (p : ℝ) := by
          have hDle : Dstar x ≤ x := by
            unfold Dstar
            have h := Real.rpow_le_rpow_of_exponent_le hx1 (show (1/1000000:ℝ)≤1 by norm_num)
            simpa using h
          have hH0 := H_le_aux hx0 hLpos (2 * p0)
          have hH : (H x (2 * p0) : ℝ) ≤ (2 * (p0 : ℝ)) / (3 * x * L x) := by
            simpa using hH0
          have hHnn : (0 : ℝ) ≤ (H x (2 * p0) : ℝ) := Nat.cast_nonneg _
          have hDnn : 0 ≤ Dstar x := Real.rpow_nonneg (le_of_lt hx0) _
          have hprodD : Dstar x * (H x (2 * p0) : ℝ) ≤
              x * ((2 * (p0 : ℝ)) / (3 * x * L x)) :=
            mul_le_mul hDle hH hHnn (le_of_lt hx0)
          have hsimp : x * ((2 * (p0 : ℝ)) / (3 * x * L x)) = 2 * (p0 : ℝ) / (3 * L x) := by
            field_simp [ne_of_gt hx0, ne_of_gt hLpos]
          have hceil : (Bbox x p0 : ℝ) < Dstar x * (H x (2 * p0) : ℝ) + 1 := by
            unfold Bbox
            exact Nat.ceil_lt_add_one (by positivity)
          have hp0R : (0 : ℝ) < (p0 : ℝ) := by
            have : 0 < p0 := by exact_mod_cast (lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hp0dom)
            exact_mod_cast this
          have hLge : (3 : ℝ) ≤ L x := by linarith
          have h1 : 2 * (p0 : ℝ) / (3 * L x) ≤ (p0 : ℝ) / 2 := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * L x)]
            nlinarith [hp0R, hLbig]
          have hp0ge16R : (16 : ℝ) ≤ (p0 : ℝ) := by exact_mod_cast p0_ge_16 hs hp0dom
          have hpge : (p0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmin p hpF
          linarith
        have hreal : |(d p : ℝ)| < (p : ℝ) := lt_of_le_of_lt hboundR hBbound
        have hcast : ((|d p| : ℤ) : ℝ) < (p : ℝ) := by
          simpa [Int.cast_abs] using hreal
        exact_mod_cast hcast
      have hdnz : ∃ p ∈ U, d p ≠ 0 := by
        rcases hUne with ⟨p, hp⟩
        exact ⟨p, hp, hne p hp⟩
      have hintne := intRecipNum_ne_zero hUprime hdnz hBlt
      let Q : ℝ := ∏ q ∈ U, (q : ℝ)
      have hQpos : 0 < Q := by
        dsimp [Q]
        apply Finset.prod_pos
        intro q hq
        have hpp := hUprime q hq
        exact_mod_cast hpp.pos
      have hint_cast := intRecipNum_cast_real (U := U) (d := d) hUprime
      have hprod_eq : (intRecipNum U d : ℝ) = Q * recipSumInt U d := by
        have h := hint_cast
        rw [Nat.cast_prod] at h
        simpa [Q] using h
      have hint_abs_ge : (1 : ℝ) ≤ |(intRecipNum U d : ℝ)| := by
        have hzpos : 0 < |intRecipNum U d| := abs_pos.mpr hintne
        have habs := int_abs_eq_natAbs (intRecipNum U d)
        have hz1 : (1 : ℤ) ≤ |intRecipNum U d| := by
          rw [habs] at hzpos ⊢
          omega
        have hzR : (1 : ℝ) ≤ ((|intRecipNum U d| : ℤ) : ℝ) := by exact_mod_cast hz1
        have hcast : ((|intRecipNum U d| : ℤ) : ℝ) = |(intRecipNum U d : ℝ)| := Int.cast_abs
        linarith [hzR, hcast]
      have hlow_abs : 1 / Q ≤ |recipSumInt U d| := by
        have habs : |(intRecipNum U d : ℝ)| = Q * |recipSumInt U d| := by
          rw [hprod_eq, abs_mul, abs_of_pos hQpos]
        have h1 : 1 ≤ Q * |recipSumInt U d| := by linarith [hint_abs_ge, habs]
        rw [div_le_iff₀ hQpos]
        nlinarith [h1]
      -- Q upper bound
      have hQle : Q ≤ (2 * (p0 : ℝ)) ^ l := by
        have hprod_le : Q ≤ ∏ q ∈ U, (2 * (p0 : ℝ)) := by
          dsimp [Q]
          apply Finset.prod_le_prod₀
          · intro q hq
            have hpp := hUprime q hq
            exact_mod_cast (Nat.zero_le q)
          · intro q hq
            have := hFlt q (hUF hq)
            exact_mod_cast le_of_lt this
        have h2 : (∏ q ∈ U, (2 * (p0 : ℝ))) = (2 * (p0 : ℝ)) ^ U.card := by
          rw [Finset.prod_const]
        rw [h2, hUcard] at hprod_le
        exact hprod_le
      have hp0posR : (0 : ℝ) < (p0 : ℝ) := by
        have : 0 < p0 := by exact_mod_cast (lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hp0dom)
        exact_mod_cast this
      have hlog_upper : Real.log Q ≤ (l : ℝ) * Real.log (2 * (p0 : ℝ)) := by
        have h := Real.log_le_log hQpos hQle
        have hlogpow : Real.log ((2 * (p0 : ℝ)) ^ l) = (l : ℝ) * Real.log (2 * (p0 : ℝ)) := by
          rw [Real.log_pow]
        rwa [hlogpow] at h
      have hlog2p0_le : Real.log (2 * (p0 : ℝ)) ≤ 2.35 * L x := by
        have hlogp0 : gammaOf x p0 * L x = Real.log (p0 : ℝ) := by
          unfold gammaOf; field_simp [ne_of_gt hLpos]
        have h1 : Real.log (2 * (p0 : ℝ)) = Real.log 2 + gammaOf x p0 * L x := by
          rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (ne_of_gt hp0posR), hlogp0]
        have h2 : Real.log 2 ≤ L x := by
          have : (1:ℝ) ≤ L x := hL1
          linarith [hlog2le]
        have h3 : gammaOf x p0 * L x ≤ 2.34 * L x := by
          apply mul_le_mul_of_nonneg_right hγhi (le_of_lt hLpos)
        linarith
      have hl_lt : (l : ℝ) * Real.log (2 * (p0 : ℝ)) + L x / 1000000 ≤ 3.35e-6 * x := by
        have hl_lt_j0 : (l : ℝ) < j0 := by exact_mod_cast hcase
        have hsig : sigma61 = 1 / 1000000 := rfl
        have hl_le : (l : ℝ) ≤ (1 / 1000000) * x / L x := by
          have h1 : (l : ℝ) ≤ sigma61 * (n : ℝ) / 2 := by linarith
          rw [hsig] at h1
          have h2 : (n : ℝ) ≤ 2 * x / L x := hns_le
          have h3 : (1 / 1000000) * (n : ℝ) / 2 ≤ (1 / 1000000) * x / L x := by
            have h2' : (1 / 1000000 : ℝ) * (n : ℝ) ≤ (1 / 1000000) * (2 * x / L x) :=
              mul_le_mul_of_nonneg_left h2 (by norm_num)
            have h3a : (1 / 1000000 : ℝ) * (2 * x / L x) / 2 = (1 / 1000000) * x / L x := by
              field_simp [ne_of_gt hLpos]
            linarith
          exact le_trans h1 h3
        have hlogpos : 0 ≤ Real.log (2 * (p0 : ℝ)) := by
          apply Real.log_nonneg
          have hpp0 := hFp p0 hp0F
          have hp0ge2 : (2 : ℝ) ≤ (p0 : ℝ) := by exact_mod_cast hpp0.two_le
          linarith
        have hprod_le : (l : ℝ) * Real.log (2 * (p0 : ℝ)) ≤
            ((1 / 1000000) * x / L x) * (2.35 * L x) :=
          mul_le_mul hl_le hlog2p0_le hlogpos (by positivity)
        have hprod_eq : ((1 / 1000000 : ℝ) * x / L x) * (2.35 * L x) = 2.35e-6 * x := by
          field_simp [ne_of_gt hLpos]
          norm_num
        have hLterm : L x / 1000000 ≤ 1e-6 * x := by
          have hLx : L x ≤ x := hs.x_ge_L
          nlinarith
        nlinarith [hprod_le, hprod_eq, hLterm]
      have hlogDstar : Real.log (Dstar x) = (1 / 1000000 : ℝ) * L x := by
        unfold Dstar
        rw [Real.log_rpow hx0]
        rfl
      have hDeta_eq : Dstar x * eta x = Real.exp (Real.log (Dstar x) - x) := by
        unfold eta
        have hDpos : (0 : ℝ) < Dstar x := by
          unfold Dstar; exact Real.rpow_pos_of_pos hx0 _
        rw [Real.exp_sub, Real.exp_log hDpos, Real.exp_neg, div_eq_mul_inv]
      have hlower : Real.exp (-((l : ℝ) * Real.log (2 * (p0 : ℝ)))) ≤ |recipSumInt U d| := by
        have h1 : Real.exp (-(Real.log Q)) ≤ |recipSumInt U d| := by
          have h := Real.exp_le_exp.mpr (show -(Real.log Q) ≤ Real.log (1 / Q) by rw [one_div, Real.log_inv])
          rw [Real.exp_log (by positivity : (0:ℝ)<1/Q)] at h
          exact le_trans h hlow_abs
        have h2 : -((l : ℝ) * Real.log (2 * (p0 : ℝ))) ≤ -(Real.log Q) := by
          linarith [hlog_upper]
        exact le_trans (Real.exp_le_exp.mpr h2) h1
      have hupper_exp : Dstar x * eta x < Real.exp (-((l : ℝ) * Real.log (2 * (p0 : ℝ)))) := by
        rw [hDeta_eq, hlogDstar]
        apply Real.exp_lt_exp.mpr
        have hsum := hl_lt
        have hLterm : 0 ≤ L x / 1000000 := by positivity
        -- we need L/1e6 - x < -l log(2p0)
        nlinarith [hl_lt]
      have hcontr : |recipSumInt U d| < |recipSumInt U d| := by
        exact lt_of_le_of_lt hsum (lt_of_lt_of_le hupper_exp hlower)
      exact (lt_irrefl _ hcontr).elim
    have hzero : ((exactShortSets x F (Bbox x p0) l).card : ℝ) = 0 := by
      rw [hempty]; simp
    rw [hzero]
    have hp : (0 : ℝ) ≤ (Nat.choose F.card l : ℝ) := Nat.cast_nonneg _
    have hdiv : (0 : ℝ) / (Nat.choose F.card l : ℝ) = 0 := zero_div _
    rw [hdiv]
    exact le_of_lt (Real.exp_pos _)
  · -- main case j0 ≤ l
    have hjle : j0 ≤ l := le_of_not_gt hcase
    -- choose positivity and l+j0≤F.card
    have hl_le_n : (l : ℝ) ≤ (n : ℝ) := by
      have hb : beta ≤ 1 := by unfold beta; norm_num
      have := mul_le_mul_of_nonneg_right hb hns_nn
      dsimp [n] at hl_beta
      linarith
    have hj0_le_n : (j0 : ℝ) ≤ (n : ℝ) := by
      have hsig : sigma61 = 1 / 1000000 := rfl
      rw [hsig] at hj0_le
      nlinarith [hj0_le, hns_nn]
    have hlN : l + j0 ≤ F.card := by
      have hsum : ((l + j0 : ℕ) : ℝ) ≤ 2 * x / L x := by
        push_cast
        have hsig : sigma61 = 1 / 1000000 := rfl
        have hcoef : beta + sigma61 / 2 ≤ 1 := by
          unfold beta; rw [hsig]; norm_num
        have hsum_n : (l : ℝ) + (j0 : ℝ) ≤ (n : ℝ) := by
          have h := add_le_add hl_beta hj0_le
          have h2 : beta * (n : ℝ) + sigma61 * (n : ℝ) / 2 =
              (beta + sigma61 / 2) * (n : ℝ) := by ring
          have hmul := mul_le_mul_of_nonneg_right hcoef hns_nn
          linarith [h, h2, hmul]
        linarith [hns_le]
      have hFge : 2 * x / L x ≤ (F.card : ℝ) := by
        have hxLnn : 0 ≤ 2 * x / L x := by positivity
        have h4 : 2 * x / L x ≤ 4 * x / L x + 2 := by
          have heq : 4 * x / L x = 2 * (2 * x / L x) := by
            field_simp [ne_of_gt hLpos]; ring
          linarith
        linarith [hFbig]
      have : ((l + j0 : ℕ) : ℝ) ≤ (F.card : ℝ) := le_trans hsum hFge
      exact_mod_cast this
    have hchooseNl_pos : (0 : ℝ) < (Nat.choose F.card l : ℝ) := by
      apply Nat.cast_pos.mpr; apply Nat.choose_pos
      have h1 : (l : ℝ) ≤ (F.card : ℝ) := by
        have hle_cast : (l : ℝ) ≤ ((l + j0 : ℕ) : ℝ) := by
          push_cast
          exact le_add_of_nonneg_right (Nat.cast_nonneg j0)
        exact le_trans hle_cast (by exact_mod_cast hlN)
      exact_mod_cast h1
    have hBnn : (0 : ℤ) ≤ (Bbox x p0 : ℤ) := by
      have hBge : (1 : ℝ) ≤ (Bbox x p0 : ℝ) := Bbox_ge_one hs hp0dom
      have hBpos : (0 : ℝ) < (Bbox x p0 : ℝ) := lt_of_lt_of_le zero_lt_one hBge
      have hBnat : 0 < Bbox x p0 := by exact_mod_cast hBpos
      exact_mod_cast (le_of_lt hBnat : (0 : ℕ) ≤ Bbox x p0)
    -- good union bounds on Icc
    have hgood : ∀ u ∈ Finset.Icc l (l + j0),
        ((goodUnions x F (Bbox x p0) u).card : ℝ) ≤
          (Nat.choose F.card u : ℝ) * Real.exp (- marginEta * x) := by
      intro u huI
      have hu := Finset.mem_Icc.mp huI
      have hu1 : 1 ≤ u := le_trans hl1 hu.1
      have hl_u : (l : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.1
      have hu_j : (u : ℝ) ≤ (l : ℝ) + (j0 : ℝ) := by
        have := hu.2; exact_mod_cast this
      have hu_n : (u : ℝ) ≤ (beta + sigma61) * (n : ℝ) := by
        have hsig : sigma61 = 1 / 1000000 := rfl
        have h1 : (j0 : ℝ) ≤ sigma61 * (n : ℝ) / 2 := hj0_le
        have h2 : (beta + sigma61) * (n : ℝ) = beta * (n : ℝ) + sigma61 * (n : ℝ) := by ring
        nlinarith [hl_beta, h1]
      have hMl := half_card_of_l (F := F) (p0 := p0) (l := u) hs hp0dom hγhi hMlo hu_n
      exact goodUnions_card_le (x := x) (F := F) (p0 := p0) (l := u)
        hs hFp hFne hp0F hmin hFlt hp0dom hMlo hMhi hγhi hu1 hu_n hMl
    have hcore := twoExt_core (x := x) (F := F) (B := Bbox x p0) (l := l) (j := j0)
      hBnn hj0_ge1 hjle hlN hsmall hgood
    -- lower bound on log of the binomial coefficient
    have hn_ge2 : x / (2 * L x) ≤ (n : ℝ) := by
      have hnlow := nSample_lower hs hp0dom
      have h1 : x / ((gammaOf x p0 - 1) * L x) = (x / L x) / (gammaOf x p0 - 1) := by
        field_simp [ne_of_gt hLpos, ne_of_gt hγm1pos]
      have h2 : (x / L x) / 2 ≤ (x / L x) / (gammaOf x p0 - 1) :=
        div_le_div_of_nonneg_left (by positivity) hγm1pos (by linarith [hγm1le])
      have h3 : x / (2 * L x) = (x / L x) / 2 := by
        field_simp [ne_of_gt hLpos]
      have hnlow' : x / ((gammaOf x p0 - 1) * L x) ≤ (n : ℝ) := by dsimp [n]; exact hnlow
      linarith
    have hj0_lb : (1 / 8000000 : ℝ) * x / L x ≤ (j0 : ℝ) := by
      have hsig : sigma61 = 1 / 1000000 := rfl
      rw [hsig] at hj0_ge
      have h1 : (1 / 8000000 : ℝ) * x / L x = (1 / 4000000) * (x / (2 * L x)) := by
        field_simp [ne_of_gt hLpos]; ring
      have h2 : (1 / 4000000 : ℝ) * (x / (2 * L x)) ≤ (1 / 4000000) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hn_ge2 (by norm_num)
      nlinarith [hj0_ge, h2, h1]
    have hl_le_F : l ≤ F.card := by
      have : l ≤ l + j0 := Nat.le_add_right l j0
      omega
    have hbase_pos : (0 : ℝ) < (F.card - l + 1 : ℕ) := by
      have : 0 < F.card - l + 1 := by omega
      exact_mod_cast this
    have hbase_ge : x ^ (2 - delta) / (4 * (L x) ^ 4) ≤
        ((F.card - l + 1 : ℕ) : ℝ) := by
      have hcast : ((F.card - l + 1 : ℕ) : ℝ) = (F.card : ℝ) - (l : ℝ) + 1 := by
        rw [show F.card - l + 1 = (F.card - l) + 1 by omega]
        push_cast
        rw [Nat.cast_sub hl_le_F]
      rw [hcast]
      have hl_le_2xL : (l : ℝ) ≤ 2 * x / L x := le_trans hl_le_n hns_le
      have hXstep : 2 * x / L x ≤ x ^ (2 - delta) / (4 * (L x) ^ 4) := by
        have hL4pos : (0 : ℝ) < (L x) ^ 4 := by positivity
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (L x) ^ 4)]
        have heq : (2 * x / L x) * (4 * (L x) ^ 4) = 8 * x * (L x) ^ 3 := by
          field_simp [ne_of_gt hLpos]; ring
        rw [heq]
        exact hlogterms.1
      have hAnn : (0 : ℝ) ≤ x ^ (2 - delta) / (4 * (L x) ^ 4) :=
        div_nonneg (le_of_lt (Real.rpow_pos_of_pos hx0 _)) (by positivity)
      have h4A : x ^ (2 - delta) / (L x) ^ 4 =
          4 * (x ^ (2 - delta) / (4 * (L x) ^ 4)) := by
        field_simp [ne_of_gt hLpos]
      linarith [hF_ge_exp, hl_le_2xL, hXstep, hAnn, h4A]
    have hlogbase_ge : (3 / 2 : ℝ) * L x ≤ Real.log ((F.card - l + 1 : ℕ) : ℝ) := by
      have hlow_pos : (0 : ℝ) < x ^ (2 - delta) / (4 * (L x) ^ 4) := by
        apply div_pos (Real.rpow_pos_of_pos hx0 _)
        positivity
      have hlog_le := Real.log_le_log hlow_pos hbase_ge
      have hlogratio : Real.log (x ^ (2 - delta) / (4 * (L x) ^ 4)) =
          (2 - delta) * L x - Real.log 4 - 4 * Real.log (L x) := by
        have hden_pos : (0 : ℝ) < 4 * (L x) ^ 4 := by positivity
        rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hx0 _)) (ne_of_gt hden_pos)]
        rw [log_rpow_x_eq hx0]
        rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (ne_of_gt (by positivity : (0 : ℝ) < (L x) ^ 4))]
        rw [Real.log_pow]
        push_cast
        ring
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
        push_cast
        linarith [hlog2le]
      have hlogL := hs.logL_le
      have hd : delta ≤ 1 / 2 := by unfold delta; norm_num
      rw [hlogratio] at hlog_le
      have hgap : Real.log 4 + 4 * Real.log (L x) ≤ (1 / 2 - delta) * L x := by
        have h1 : Real.log 4 + 4 * Real.log (L x) ≤ 2 + 4 * (L x / 1000000000) := by
          linarith [hlog4, hlogL]
        have h2 : 2 + 4 * (L x / 1000000000) ≤ (1 / 2 - delta) * L x := by
          unfold delta
          nlinarith [hLbig]
        linarith
      linarith [hlog_le, hgap]
    have hj0_posR : (0 : ℝ) < (j0 : ℝ) := by exact_mod_cast hj0_ge1
    have hlogj0_le : Real.log (j0 : ℝ) ≤ L x := by
      have hjx : (j0 : ℝ) ≤ x := by
        have h1 : (j0 : ℝ) ≤ (n : ℝ) := hj0_le_n
        have h2 : (n : ℝ) ≤ 2 * x / L x := hns_le
        have h3 : 2 * x / L x ≤ x := by
          rw [div_le_iff₀ hLpos]
          nlinarith [hLbig, le_of_lt hx0]
        linarith
      have h := Real.log_le_log hj0_posR hjx
      rwa [show Real.log x = L x from rfl] at h
    have hlogbase_pos : (0 : ℝ) < Real.log ((F.card - l + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < (3 / 2 : ℝ) * L x := by linarith
      linarith
    have hratio_pos : (0 : ℝ) < ((F.card - l + 1 : ℕ) : ℝ) / (j0 : ℝ) := by positivity
    have hlog_ratio : Real.log (((F.card - l + 1 : ℕ) : ℝ) / (j0 : ℝ)) =
        Real.log ((F.card - l + 1 : ℕ) : ℝ) - Real.log (j0 : ℝ) :=
      Real.log_div (ne_of_gt hbase_pos) (ne_of_gt hj0_posR)
    have hlog_ratio_ge : (1 / 2 : ℝ) * L x ≤
        Real.log (((F.card - l + 1 : ℕ) : ℝ) / (j0 : ℝ)) := by
      rw [hlog_ratio]
      linarith [hlogbase_ge, hlogj0_le]
    have hN'_ge : j0 ≤ F.card - l + j0 := by omega
    have hchoose_lower := log_choose_lower (N := F.card - l + j0) (k := j0)
      hj0_ge1 hN'_ge
    have hbase_eq : F.card - l + j0 + 1 - j0 = F.card - l + 1 := by omega
    rw [hbase_eq] at hchoose_lower
    have hleft_eq : (j0 : ℝ) * Real.log ((F.card - l + 1 : ℕ) : ℝ) -
          (j0 : ℝ) * Real.log (j0 : ℝ) =
        (j0 : ℝ) * Real.log (((F.card - l + 1 : ℕ) : ℝ) / (j0 : ℝ)) := by
      rw [hlog_ratio]; ring
    have hleft_ge : (j0 : ℝ) * ((1 / 2 : ℝ) * L x) ≤
        (j0 : ℝ) * Real.log ((F.card - l + 1 : ℕ) : ℝ) -
          (j0 : ℝ) * Real.log (j0 : ℝ) := by
      rw [hleft_eq]
      exact mul_le_mul_of_nonneg_left hlog_ratio_ge (le_of_lt hj0_posR)
    have hmid_lb : (1 / 16000000 : ℝ) * x ≤ (j0 : ℝ) * ((1 / 2 : ℝ) * L x) := by
      have hpos : 0 ≤ (1 / 2 : ℝ) * L x := by positivity
      have := mul_le_mul_of_nonneg_right hj0_lb hpos
      have heq : ((1 / 8000000 : ℝ) * x / L x) * ((1 / 2 : ℝ) * L x) =
          (1 / 16000000 : ℝ) * x := by
        field_simp [ne_of_gt hLpos]; ring
      linarith [this, heq]
    have hconst_lb : (2 / 100000000 : ℝ) * x + Real.log 2 ≤
        (1 / 16000000 : ℝ) * x := by
      have hxbig := hs.x_ge_billion
      linarith [hlog2le]
    have hJlog_lb : (2 / 100000000 : ℝ) * x + Real.log 2 ≤
        Real.log (Nat.choose (F.card - l + j0) j0 : ℝ) := by
      linarith [hchoose_lower, hleft_ge, hmid_lb, hconst_lb]
    have hJpos : (0 : ℝ) < (Nat.choose (F.card - l + j0) j0 : ℝ) := by
      apply Nat.cast_pos.mpr
      apply Nat.choose_pos
      omega
    have hhalf_eq : (1 / 2 : ℝ) = Real.exp (- Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), inv_eq_one_div]
    have hterm1 : Real.exp (- (marginEta / 2) * x) ≤
        (1 / 2 : ℝ) * Real.exp (- (2 / 100000000 : ℝ) * x) := by
      rw [hhalf_eq, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hm : (marginEta / 2 : ℝ) = 1 / 200000 := by unfold marginEta; norm_num
      have hxbig := hs.x_ge_billion
      nlinarith [hlog2le, hxbig, hm, hx0]
    have hexpJ : 1 / (Nat.choose (F.card - l + j0) j0 : ℝ) =
        Real.exp (- Real.log (Nat.choose (F.card - l + j0) j0 : ℝ)) := by
      rw [one_div, Real.exp_neg, Real.exp_log hJpos]
    have hterm2 : 1 / (Nat.choose (F.card - l + j0) j0 : ℝ) ≤
        (1 / 2 : ℝ) * Real.exp (- (2 / 100000000 : ℝ) * x) := by
      rw [hexpJ, hhalf_eq, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [hJlog_lb]
    have hRHS_le : Real.exp (- (marginEta / 2) * x) +
          1 / (Nat.choose (F.card - l + j0) j0 : ℝ) ≤
        Real.exp (- (2 / 100000000 : ℝ) * x) := by
      have hA : (1 / 2 : ℝ) * Real.exp (- (2 / 100000000 : ℝ) * x) +
          (1 / 2 : ℝ) * Real.exp (- (2 / 100000000 : ℝ) * x) =
          Real.exp (- (2 / 100000000 : ℝ) * x) := by ring
      linarith [hterm1, hterm2, hA]
    have hpi_sq : (((exactShortSets x F (Bbox x p0) l).card : ℝ) /
        (Nat.choose F.card l : ℝ)) ^ 2 ≤
        (Real.exp (- (1 / 100000000 : ℝ) * x)) ^ 2 := by
      have hpexp : (Real.exp (- (1 / 100000000 : ℝ) * x)) ^ 2 =
          Real.exp (- (2 / 100000000 : ℝ) * x) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [hpexp, div_pow]
      exact le_trans hcore hRHS_le
    have hnonneg : (0 : ℝ) ≤ ((exactShortSets x F (Bbox x p0) l).card : ℝ) /
        (Nat.choose F.card l : ℝ) := by positivity
    have hsqrt := Real.sqrt_le_sqrt hpi_sq
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hnonneg,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (le_of_lt (Real.exp_pos _))] at hsqrt
    exact hsqrt

end

end P312III
