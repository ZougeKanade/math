import P312III.Thm4Analytic7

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

lemma range_log_bound
    {x : ℝ} {F : Finset ℕ} {p0 l r : ℕ} {y C z : ℝ}
    (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ))
    (hγlo : 2 - delta ≤ gammaOf x p0)
    (hγhi : gammaOf x p0 ≤ 2.34)
    (hFne : F.Nonempty)
    (hMlo : (1 + (1 - delta)) * L x - 4 * Real.log (L x) ≤ Real.log (F.card : ℝ))
    (hMhi : Real.log (F.card : ℝ) ≤ (1 + (1 - delta)) * L x)
    (hl1 : 1 ≤ l)
    (hlx : (l : ℝ) ≤ x)
    (hfl : frontSize x l ≤ l)
    (hMl : (l : ℝ) + 1 ≤ (F.card : ℝ) / 2)
    (hjM : jR p0 r ≤ F.card)
    (hjf : 2 * jR p0 r ≤ frontSize x l)
    (hr1 : 1 ≤ r)
    (hy_def : y = (l : ℝ) * gammaOf x p0 * L x / x)
    (hC_def : C = (frontSize x l : ℝ) * gammaOf x p0 * L x / x)
    (hz_def : z = (r : ℝ) * Real.log 2 / x)
    (hz2 : z ≤ max 0 (y - 1) + 1 / 1000000)
    (hz20 : z ≤ 3 / 20)
    (hy0 : 99 / 100 ≤ y)
    (hy1 : y ≤ (beta + 2 * sigma61) * gammaOf x p0 / (gammaOf x p0 - 1))
    (hC4 : 1 / 10000 ≤ C - 4 * z)
    (hCge : y / 2 ≤ C)
    (hlogQ : Real.log (2 * (qhiR r : ℝ) * (Tzero x : ℝ) + 1) ≤ x) :
    Real.log (rangeR x F (Bbox x p0) p0 l (frontSize x l) (Tzero x) r) -
      Real.log (Nat.choose F.card l : ℝ) ≤
      mainExp y (gammaOf x p0) z * x + (errBudget / 2) * x := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hL1 := hs.L_ge_one
  have hLbig := hs.hL_big
  have hx1 := hs.x_ge_one
  have hlogLnn : 0 ≤ Real.log (L x) := Real.log_nonneg hL1
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hp0pos : (0 : ℝ) < (p0 : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hp0
  have hp0gt1 : (1 : ℝ) < (p0 : ℝ) := by
    have hle : x ≤ x ^ (2 - delta) := by
      have h := Real.rpow_le_rpow_of_exponent_le hx1
        (show (1 : ℝ) ≤ 2 - delta by unfold delta; norm_num)
      simpa using h
    have hx := hs.hx_big
    linarith
  have hp0gt1nat : 1 < p0 := by exact_mod_cast hp0gt1
  have hp0natpos : 0 < p0 := by omega
  have hlogp0 : Real.log (p0 : ℝ) = gammaOf x p0 * L x := by
    unfold gammaOf; field_simp [ne_of_gt hLpos]
  have hlogp0pos : 0 < Real.log (p0 : ℝ) := Real.log_pos hp0gt1
  have hγpos : 0 < gammaOf x p0 := by
    unfold gammaOf; exact div_pos hlogp0pos hLpos
  have hγ1 : 1 ≤ gammaOf x p0 := by
    have h := hγlo; unfold delta at h; norm_num at h; linarith
  have hγLpos : 0 < gammaOf x p0 * L x := mul_pos hγpos hLpos
  have hBge := Bbox_ge_one hs hp0
  have hBpos : (0 : ℝ) < (Bbox x p0 : ℝ) := lt_of_lt_of_le zero_lt_one hBge
  have hBnatpos : 0 < Bbox x p0 := by exact_mod_cast hBpos
  have hMpos : (0 : ℝ) < (F.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hFne
  have hxL_le : x / L x ≤ (1 / 1000000000 : ℝ) * x := by
    calc x / L x = x * (1 / L x) := by ring
      _ ≤ x * (1 / 1000000000) :=
          mul_le_mul_of_nonneg_left (inv_L_le hs) (le_of_lt hx0)
      _ = (1 / 1000000000 : ℝ) * x := by ring
  have hL_le_x : L x ≤ (4 / 1000000000 : ℝ) * x := by
    have h := L_div_x_le hs
    have hm := mul_le_mul_of_nonneg_right h (le_of_lt hx0)
    have heq : (L x / x) * x = L x := by field_simp [ne_of_gt hx0]
    rwa [heq] at hm
  have hrapid := log_rangeR_eq (x := x) (F := F) (B := Bbox x p0) (p0 := p0)
    (l := l) (f := frontSize x l) (T0 := Tzero x) (r := r)
    hFne hBnatpos hp0gt1nat hjM
  -- multiplier
  have hz2' : (r : ℝ) * Real.log 2 / x ≤
      max 0 ((l : ℝ) * gammaOf x p0 * L x / x - 1) + 1 / 1000000 := by
    have h := hz2
    rw [hy_def, hz_def] at h
    exact h
  have hlogmult := log_multBound_le (x := x) (p0 := p0) (l := l) (r := r)
    hs hp0 hlx hr1 hz2'
  rw [← hy_def, ← hz_def] at hlogmult
  -- combinatorial block
  have hj1 : 1 ≤ jR p0 r := by
    unfold jR; exact Nat.succ_le_succ (Nat.zero_le _)
  have hjpos : (0 : ℝ) < (jR p0 r : ℝ) := by exact_mod_cast (show 0 < jR p0 r by omega)
  have hcomb := comb_block_bound (M := F.card) (j := jR p0 r)
    (B := Bbox x p0) (p0 := p0) hj1 hjM hBnatpos hp0natpos
  have hjb := jR_bounds (r := r) hs hp0 hγlo
  have ha0_eq : 2 * (r : ℝ) * Real.log 2 / (gammaOf x p0 * L x) =
      2 * z * x / (gammaOf x p0 * L x) := by
    rw [hz_def]; field_simp [ne_of_gt hx0]
  have ha0_le : 2 * z * x / (gammaOf x p0 * L x) ≤ (jR p0 r : ℝ) := by
    simpa [ha0_eq] using hjb.1
  have hja : (jR p0 r : ℝ) ≤ 2 * z * x / (gammaOf x p0 * L x) + 2 := by
    simpa [ha0_eq] using hjb.2
  have hjlogM : 2 * (jR p0 r : ℝ) * Real.log (F.card : ℝ) ≤
      4 * z * (1 + (1 - delta)) * x / (gammaOf x p0) +
        4 * (1 + (1 - delta)) * L x := by
    have hA0 : 0 ≤ 1 + (1 - delta) := by unfold delta; norm_num
    have hL0 : 0 ≤ L x := le_of_lt hLpos
    have hjnonneg : 0 ≤ (jR p0 r : ℝ) := le_of_lt hjpos
    have h1 : (jR p0 r : ℝ) * Real.log (F.card : ℝ) ≤
        (jR p0 r : ℝ) * ((1 + (1 - delta)) * L x) :=
      mul_le_mul_of_nonneg_left hMhi hjnonneg
    have h2 : (jR p0 r : ℝ) * ((1 + (1 - delta)) * L x) ≤
        (2 * z * x / (gammaOf x p0 * L x) + 2) * ((1 + (1 - delta)) * L x) :=
      mul_le_mul_of_nonneg_right hja (mul_nonneg hA0 hL0)
    have h3 : (2 * z * x / (gammaOf x p0 * L x) + 2) * ((1 + (1 - delta)) * L x) =
        2 * z * (1 + (1 - delta)) * x / (gammaOf x p0) +
          2 * (1 + (1 - delta)) * L x := by
      field_simp [ne_of_gt hγLpos]
    have hle12 : (jR p0 r : ℝ) * Real.log (F.card : ℝ) ≤
        2 * z * (1 + (1 - delta)) * x / (gammaOf x p0) +
          2 * (1 + (1 - delta)) * L x := by
      calc (jR p0 r : ℝ) * Real.log (F.card : ℝ)
          ≤ (jR p0 r : ℝ) * ((1 + (1 - delta)) * L x) := h1
        _ ≤ (2 * z * x / (gammaOf x p0 * L x) + 2) * ((1 + (1 - delta)) * L x) := h2
        _ = 2 * z * (1 + (1 - delta)) * x / (gammaOf x p0) +
            2 * (1 + (1 - delta)) * L x := h3
    have hmul2 := mul_le_mul_of_nonneg_left hle12 (by norm_num : (0 : ℝ) ≤ 2)
    have hLHS : 2 * ((jR p0 r : ℝ) * Real.log (F.card : ℝ)) =
        2 * (jR p0 r : ℝ) * Real.log (F.card : ℝ) := by ring
    have hRHS2 : 2 * (2 * z * (1 + (1 - delta)) * x / (gammaOf x p0) +
          2 * (1 + (1 - delta)) * L x) =
        4 * z * (1 + (1 - delta)) * x / (gammaOf x p0) +
          4 * (1 + (1 - delta)) * L x := by ring
    linarith [hmul2, hLHS, hRHS2]
  have hlogsmax := log_smax_upper hs hp0 hγhi
  have hsExp_nn : 0 ≤ sExp (gammaOf x p0) := by
    have hpos1 : 0 ≤ 3 * gammaOf x p0 - 4 + 4 * epsStar := by
      have h := hγlo; unfold delta at h; unfold epsStar; linarith
    exact le_trans hpos1 (le_max_left _ _)
  have hdeltaLpos := deltaL_pos hs
  have hbr_nn : 0 ≤ sExp (gammaOf x p0) * L x + 3 * deltaL x := by
    have : 0 ≤ sExp (gammaOf x p0) * L x := mul_nonneg hsExp_nn (le_of_lt hLpos)
    linarith
  have hjsmax : (jR p0 r : ℝ) * Real.log (smaxBound (Bbox x p0) p0) ≤
      2 * z * x * sExp (gammaOf x p0) / (gammaOf x p0) +
        2 * sExp (gammaOf x p0) * L x +
        3 * deltaL x * (2 * z * x / (gammaOf x p0 * L x)) + 6 * deltaL x := by
    have h1 : (jR p0 r : ℝ) * Real.log (smaxBound (Bbox x p0) p0) ≤
        (jR p0 r : ℝ) * (sExp (gammaOf x p0) * L x + 3 * deltaL x) :=
      mul_le_mul_of_nonneg_left hlogsmax (le_of_lt hjpos)
    have h2 : (jR p0 r : ℝ) * (sExp (gammaOf x p0) * L x + 3 * deltaL x) ≤
        (2 * z * x / (gammaOf x p0 * L x) + 2) *
          (sExp (gammaOf x p0) * L x + 3 * deltaL x) :=
      mul_le_mul_of_nonneg_right hja hbr_nn
    have h3 : (2 * z * x / (gammaOf x p0 * L x) + 2) *
          (sExp (gammaOf x p0) * L x + 3 * deltaL x) =
        2 * z * x * sExp (gammaOf x p0) / (gammaOf x p0) +
          2 * sExp (gammaOf x p0) * L x +
          3 * deltaL x * (2 * z * x / (gammaOf x p0 * L x)) + 6 * deltaL x := by
      field_simp [ne_of_gt hγLpos]; ring
    linarith [h1, h2, h3]
  have hjlog := neg_two_jlogj_bound hs hp0 hγlo hγhi hr1 hz_def hz20
  have hlogravg := log_ravg_upper hs hp0 hγhi hFne hMlo hlogQ
  have hravgpos : 0 < ravgBound F (Bbox x p0) p0 (qhiR r) (Tzero x) :=
    ravgBound_pos hFne hp0gt1nat hBnatpos
  have hfront_eq : (frontSize x l : ℝ) = C * x / (gammaOf x p0 * L x) := by
    rw [hC_def]
    field_simp [ne_of_gt hx0, ne_of_gt hγLpos]
  have hn_cast : ((frontSize x l - 2 * jR p0 r : ℕ) : ℝ) =
      (frontSize x l : ℝ) - 2 * (jR p0 r : ℝ) := by
    rw [Nat.cast_sub hjf]; push_cast; ring
  have hn_up : ((frontSize x l - 2 * jR p0 r : ℕ) : ℝ) ≤
      (C - 4 * z) * x / (gammaOf x p0 * L x) := by
    rw [hn_cast, hfront_eq]
    have hle : 2 * (2 * z * x / (gammaOf x p0 * L x)) ≤ 2 * (jR p0 r : ℝ) := by
      linarith [ha0_le]
    have heq : C * x / (gammaOf x p0 * L x) -
        2 * (2 * z * x / (gammaOf x p0 * L x)) =
        (C - 4 * z) * x / (gammaOf x p0 * L x) := by ring
    linarith [hle, heq]
  have hn_lo : (C - 4 * z) * x / (gammaOf x p0 * L x) - 4 ≤
      ((frontSize x l - 2 * jR p0 r : ℕ) : ℝ) := by
    rw [hn_cast, hfront_eq]
    have hle : 2 * (jR p0 r : ℝ) ≤
        2 * (2 * z * x / (gammaOf x p0 * L x)) + 4 := by linarith [hja]
    have heq : C * x / (gammaOf x p0 * L x) -
        (2 * (2 * z * x / (gammaOf x p0 * L x)) + 4) =
        (C - 4 * z) * x / (gammaOf x p0 * L x) - 4 := by ring
    linarith [hle, heq]
  have hX_ge : (100000 : ℝ) ≤ x / (gammaOf x p0 * L x) := by
    rw [le_div_iff₀ hγLpos]
    have hγL_le : gammaOf x p0 * L x ≤ 2.34 * L x :=
      mul_le_mul_of_nonneg_right hγhi (le_of_lt hLpos)
    have hmul : (100000 : ℝ) * (gammaOf x p0 * L x) ≤ 100000 * (2.34 * L x) :=
      mul_le_mul_of_nonneg_left hγL_le (by norm_num)
    have hquad : 100000 * (2.34 * L x) ≤ (L x) ^ 2 / 4 := by
      have hfac : 0 ≤ L x / 4 - 234000 := by linarith [hLbig]
      have hm := mul_nonneg (le_of_lt hLpos) hfac
      nlinarith [hm]
    have hxq := hs.x_ge_L_sq_div
    linarith
  have hn_ge : (1 / 20000 : ℝ) * (x / (gammaOf x p0 * L x)) ≤
      ((frontSize x l - 2 * jR p0 r : ℕ) : ℝ) := by
    have hXnn : 0 ≤ x / (gammaOf x p0 * L x) := by positivity
    have hC4X : (1 / 10000 : ℝ) * (x / (gammaOf x p0 * L x)) ≤
        (C - 4 * z) * (x / (gammaOf x p0 * L x)) :=
      mul_le_mul_of_nonneg_right hC4 hXnn
    have hrewrite : (C - 4 * z) * (x / (gammaOf x p0 * L x)) =
        (C - 4 * z) * x / (gammaOf x p0 * L x) := by ring
    have hsmall : (1 / 20000 : ℝ) * (x / (gammaOf x p0 * L x)) + 4 ≤
        (1 / 10000 : ℝ) * (x / (gammaOf x p0 * L x)) := by
      have h5 : (5 : ℝ) ≤ (1 / 20000 : ℝ) * (x / (gammaOf x p0 * L x)) := by
        have hm := mul_le_mul_of_nonneg_left hX_ge (by norm_num : (0 : ℝ) ≤ 1 / 20000)
        norm_num at hm ⊢
        linarith
      have hdiff : (1 / 10000 : ℝ) * (x / (gammaOf x p0 * L x)) -
          (1 / 20000 : ℝ) * (x / (gammaOf x p0 * L x)) =
          (1 / 20000 : ℝ) * (x / (gammaOf x p0 * L x)) := by ring
      linarith
    linarith [hn_lo, hC4X, hrewrite, hsmall]
  have hargpos : (0 : ℝ) < (1 / 20000 : ℝ) * x / (gammaOf x p0 * L x) := by
    have hnX : 0 < x / (gammaOf x p0 * L x) := by positivity
    have hEq : (1 / 20000 : ℝ) * x / (gammaOf x p0 * L x) =
        (1 / 20000) * (x / (gammaOf x p0 * L x)) := by ring
    rw [hEq]; positivity
  have harg_le_n : (1 / 20000 : ℝ) * x / (gammaOf x p0 * L x) ≤
      ((frontSize x l - 2 * jR p0 r : ℕ) : ℝ) := by
    have hEq : (1 / 20000 : ℝ) * x / (gammaOf x p0 * L x) =
        (1 / 20000) * (x / (gammaOf x p0 * L x)) := by ring
    rw [hEq]; exact hn_ge
  have hlog_arg_eq : Real.log ((1 / 20000 : ℝ) * x / (gammaOf x p0 * L x)) =
      Real.log (1 / 20000) + L x - Real.log (gammaOf x p0) - Real.log (L x) := by
    have hnumpos : (0 : ℝ) < (1 / 20000 : ℝ) * x := by positivity
    rw [Real.log_div (ne_of_gt hnumpos) (ne_of_gt hγLpos)]
    rw [Real.log_mul (by norm_num : (1 / 20000 : ℝ) ≠ 0) (ne_of_gt hx0)]
    rw [show Real.log x = L x from rfl]
    rw [Real.log_mul (ne_of_gt hγpos) (ne_of_gt hLpos)]
    ring
  have hlog20000 : Real.log 20000 ≤ 15 := by
    have hle : (20000 : ℝ) ≤ (2 : ℝ) ^ 15 := by norm_num
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 20000) hle
    rw [Real.log_pow] at h
    push_cast at h
    nlinarith [hlog2le]
  have hloginv : Real.log (1 / 20000 : ℝ) = - Real.log 20000 := by
    rw [one_div, Real.log_inv]
  have hlogγ2 : Real.log (gammaOf x p0) ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos hγpos
    linarith [hγhi]
  have hlogarg_low : L x - Real.log (L x) - 20 ≤
      Real.log ((1 / 20000 : ℝ) * x / (gammaOf x p0 * L x)) := by
    rw [hlog_arg_eq, hloginv]; linarith
  have hlogn : L x - Real.log (L x) - 20 ≤
      Real.log ((frontSize x l - 2 * jR p0 r : ℕ) : ℝ) := by
    have hlogmono := Real.log_le_log hargpos harg_le_n
    linarith
  have hlogMravg :
      Real.log ((F.card : ℝ) * ravgBound F (Bbox x p0) p0 (qhiR r) (Tzero x)) =
        Real.log (F.card : ℝ) +
          Real.log (ravgBound F (Bbox x p0) p0 (qhiR r) (Tzero x)) := by
    rw [Real.log_mul (ne_of_gt hMpos) (ne_of_gt hravgpos)]
  have hfac_n := (log_factorial_bounds (frontSize x l - 2 * jR p0 r)).1
  have hnn_nonneg : (0 : ℝ) ≤ ((frontSize x l - 2 * jR p0 r : ℕ) : ℝ) := Nat.cast_nonneg _
  have hphase0 := ravg_phase_bound (x := x) (n := frontSize x l - 2 * jR p0 r)
    (logM := Real.log (F.card : ℝ))
    (logR := Real.log (ravgBound F (Bbox x p0) p0 (qhiR r) (Tzero x)))
    (γ := gammaOf x p0) hs hγpos hγlo hMhi hlogravg hnn_nonneg hlogn hfac_n
  have hphase : ((frontSize x l - 2 * jR p0 r : ℕ) : ℝ) *
        Real.log ((F.card : ℝ) * ravgBound F (Bbox x p0) p0 (qhiR r) (Tzero x)) -
        Real.log (Nat.factorial (frontSize x l - 2 * jR p0 r) : ℝ) ≤
      ((frontSize x l - 2 * jR p0 r : ℕ) : ℝ) *
        ((gammaOf x p0 - 1 + (1 - delta) / 2 + epsStar) * L x +
          101 * Real.log (L x) + 51) := by
    rw [hlogMravg]
    exact hphase0
  have hbr_nonneg : 0 ≤ (gammaOf x p0 - 1 + (1 - delta) / 2 + epsStar) * L x +
      101 * Real.log (L x) + 51 := by
    have hlead : 0 ≤ gammaOf x p0 - 1 + (1 - delta) / 2 + epsStar := by
      unfold delta at hγlo
      unfold delta epsStar
      linarith
    have := mul_nonneg hlead (le_of_lt hLpos)
    linarith
  have hravg_block :
      ((frontSize x l - 2 * jR p0 r : ℕ) : ℝ) *
          Real.log ((F.card : ℝ) * ravgBound F (Bbox x p0) p0 (qhiR r) (Tzero x)) -
        Real.log (Nat.factorial (frontSize x l - 2 * jR p0 r) : ℝ) ≤
      (C - 4 * z) * (gammaOf x p0 - 1 + (1 - delta) / 2 + epsStar) * x /
          (gammaOf x p0) +
        ((C - 4 * z) * x / (gammaOf x p0 * L x)) * (101 * Real.log (L x) + 51) := by
    have hstep := le_trans hphase (mul_le_mul_of_nonneg_right hn_up hbr_nonneg)
    have hexp : ((C - 4 * z) * x / (gammaOf x p0 * L x)) *
          ((gammaOf x p0 - 1 + (1 - delta) / 2 + epsStar) * L x +
            101 * Real.log (L x) + 51) =
        (C - 4 * z) * (gammaOf x p0 - 1 + (1 - delta) / 2 + epsStar) * x /
            (gammaOf x p0) +
          ((C - 4 * z) * x / (gammaOf x p0 * L x)) * (101 * Real.log (L x) + 51) := by
      field_simp [ne_of_gt hγLpos]; ring
    rw [hexp] at hstep
    exact hstep
  have hchoose := log_choose_lower_refined (x := x) (M := F.card) (l := l) hs hMlo hl1 hMl hlx
  have hlL_eq : (l : ℝ) * L x = y * x / (gammaOf x p0) := by
    rw [hy_def]; field_simp [ne_of_gt hx0, ne_of_gt hγpos]
  have hden_inst : - Real.log (Nat.choose F.card l : ℝ) ≤
      - ((1 - delta) * y * x / (gammaOf x p0)) +
        (l : ℝ) * (4 * Real.log (L x) + Real.log 2) := by
    have hexp : -(l : ℝ) * ((1 - delta) * L x - 4 * Real.log (L x) - Real.log 2) =
        - ((1 - delta) * y * x / (gammaOf x p0)) +
          (l : ℝ) * (4 * Real.log (L x) + Real.log 2) := by
      calc -(l : ℝ) * ((1 - delta) * L x - 4 * Real.log (L x) - Real.log 2)
          = - ((1 - delta) * ((l : ℝ) * L x)) +
              (l : ℝ) * (4 * Real.log (L x) + Real.log 2) := by ring
        _ = - ((1 - delta) * (y * x / (gammaOf x p0))) +
              (l : ℝ) * (4 * Real.log (L x) + Real.log 2) := by rw [hlL_eq]
        _ = - ((1 - delta) * y * x / (gammaOf x p0)) +
              (l : ℝ) * (4 * Real.log (L x) + Real.log 2) := by ring
    linarith [hchoose, hexp]
  have hcomb_inst :
      Real.log (Nat.choose F.card (jR p0 r) : ℝ) +
        (jR p0 r : ℝ) * Real.log ((F.card : ℝ) * smaxBound (Bbox x p0) p0) -
        Real.log (Nat.factorial (jR p0 r) : ℝ) ≤
      4 * z * (1 + (1 - delta)) * x / (gammaOf x p0) +
        4 * (1 + (1 - delta)) * L x +
        (2 * z * x * sExp (gammaOf x p0) / (gammaOf x p0) +
          2 * sExp (gammaOf x p0) * L x +
          3 * deltaL x * (2 * z * x / (gammaOf x p0 * L x)) + 6 * deltaL x) +
        (- ((4 * z * x) / (gammaOf x p0)) + (errBudget / 10) * x) +
        2 * (jR p0 r : ℝ) := by
    linarith [hcomb, hjlogM, hjsmax, hjlog]
  have htotal : Real.log (rangeR x F (Bbox x p0) p0 l (frontSize x l) (Tzero x) r) -
      Real.log (Nat.choose F.card l : ℝ) ≤
      (max 0 (y - 1) - z) * x + 4 * z * (1 + (1 - delta)) * x / (gammaOf x p0) +
        2 * z * x * sExp (gammaOf x p0) / (gammaOf x p0) -
        4 * z * x / (gammaOf x p0) +
        (C - 4 * z) * (gammaOf x p0 - 1 + (1 - delta) / 2 + epsStar) * x /
          (gammaOf x p0) -
        (1 - delta) * y * x / (gammaOf x p0) +
        ((l : ℝ) * Real.log 2 + epsStar * L x + Real.log 5 +
          (1 / 1000000 : ℝ) * x) +
        (4 * (1 + (1 - delta)) * L x) +
        (2 * sExp (gammaOf x p0) * L x +
          3 * deltaL x * (2 * z * x / (gammaOf x p0 * L x)) + 6 * deltaL x) +
        (((C - 4 * z) * x / (gammaOf x p0 * L x)) * (101 * Real.log (L x) + 51)) +
        ((l : ℝ) * (4 * Real.log (L x) + Real.log 2)) +
        2 * (jR p0 r : ℝ) + (errBudget / 10) * x := by
    have hR_expand : Real.log (rangeR x F (Bbox x p0) p0 l (frontSize x l) (Tzero x) r) -
        Real.log (Nat.choose F.card l : ℝ) =
        Real.log ((2 * lmultBound x p0 l r + 1 : ℕ) : ℝ) +
          (Real.log (Nat.choose F.card (jR p0 r) : ℝ) +
            (jR p0 r : ℝ) * Real.log ((F.card : ℝ) * smaxBound (Bbox x p0) p0) -
            Real.log (Nat.factorial (jR p0 r) : ℝ)) +
          (((frontSize x l - 2 * jR p0 r : ℕ) : ℝ) *
            Real.log ((F.card : ℝ) * ravgBound F (Bbox x p0) p0 (qhiR r) (Tzero x)) -
            Real.log (Nat.factorial (frontSize x l - 2 * jR p0 r) : ℝ)) -
          Real.log (Nat.choose F.card l : ℝ) := by
      rw [hrapid]; ring
    calc Real.log (rangeR x F (Bbox x p0) p0 l (frontSize x l) (Tzero x) r) -
          Real.log (Nat.choose F.card l : ℝ)
        = _ := hR_expand
      _ ≤ _ := by linarith [hlogmult, hcomb_inst, hravg_block, hden_inst]
  -- aux bounds
  have hcombine := main_combine_identity (y := y) (C := C) (z := z)
    (γ := gammaOf x p0) (x := x) hγpos hγlo hγhi
  have hy_le2 : y ≤ 2 := y_le_two_of_hyp hγlo hγhi hγpos hy1
  have hz_nonneg : 0 ≤ z := by
    rw [hz_def]
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
    positivity
  have hC_le_y : C ≤ y := by
    rw [hC_def, hy_def]
    have hle : (frontSize x l : ℝ) ≤ (l : ℝ) := by exact_mod_cast hfl
    have hcoef : 0 ≤ gammaOf x p0 * L x / x := by positivity
    calc (frontSize x l : ℝ) * gammaOf x p0 * L x / x
        = (frontSize x l : ℝ) * (gammaOf x p0 * L x / x) := by ring
      _ ≤ (l : ℝ) * (gammaOf x p0 * L x / x) := mul_le_mul_of_nonneg_right hle hcoef
      _ = (l : ℝ) * gammaOf x p0 * L x / x := by ring
  have hl_eq_y : (l : ℝ) = y * x / (gammaOf x p0 * L x) := by
    rw [hy_def]; field_simp [ne_of_gt hx0, ne_of_gt hγLpos]
  have hl_le : (l : ℝ) ≤ 2 * x / L x := by
    rw [hl_eq_y]
    have hden_ge : L x ≤ gammaOf x p0 * L x := by
      calc L x = 1 * L x := by ring
        _ ≤ gammaOf x p0 * L x := mul_le_mul_of_nonneg_right hγ1 (le_of_lt hLpos)
    have hyx_le : y * x ≤ 2 * x := mul_le_mul_of_nonneg_right hy_le2 (le_of_lt hx0)
    calc y * x / (gammaOf x p0 * L x) ≤ 2 * x / (gammaOf x p0 * L x) :=
          div_le_div_of_nonneg_right hyx_le (by positivity)
      _ ≤ 2 * x / L x :=
          div_le_div_of_nonneg_left (by positivity) hLpos hden_ge
  have hextra_eps := extra_eps_bound hx0 hγpos hγlo hγhi hy0 hy1 hz_nonneg hz20
  have hextra_deltaC := extra_deltaC_bound (x := x) (l := l) (γ := gammaOf x p0)
    (y := y) (C := C) hs hγpos hγlo hγhi hl1 hfl hy_def hC_def hy0 hy1 hCge
  have hEmult := Emult_bound (x := x) (l := l) hs hl1 hl_le
  have hEcomb := Ecomb_bound hs
  have hEsmax := Esmax_bound (x := x) (z := z) (γ := gammaOf x p0) hs
    hγpos hγ1 hγlo hγhi hz_nonneg hz20
  have hCz_le : C - 4 * z ≤ 2 := by
    have : C - 4 * z ≤ C := by linarith [hz_nonneg]
    linarith [hC_le_y, hy_le2]
  have hEr := Eravg_bound (x := x) (C := C) (z := z) (γ := gammaOf x p0) hs
    hγpos hγ1 hC4 hCz_le
  have hEden := Eden_bound (x := x) (l := l) hs hl_le
  have hE2j := E2j_bound (x := x) (z := z) (γ := gammaOf x p0)
    (j := (jR p0 r : ℝ)) hs hγpos hγ1 hz_nonneg hz20 hja
  have hmain_bound : Real.log (rangeR x F (Bbox x p0) p0 l (frontSize x l) (Tzero x) r) -
      Real.log (Nat.choose F.card l : ℝ) ≤
      mainExp y (gammaOf x p0) z * x +
        ((errBudget / 8) * x + (errBudget / 200) * x + (errBudget / 50) * x +
          (errBudget / 20) * x + (errBudget / 100) * x + (errBudget / 100) * x +
          (errBudget / 10) * x + (errBudget / 10) * x + (errBudget / 100) * x) := by
    have hMainEq : (max 0 (y - 1) - z) * x +
        4 * z * (1 + (1 - delta)) * x / (gammaOf x p0) +
        2 * z * x * sExp (gammaOf x p0) / (gammaOf x p0) -
        4 * z * x / (gammaOf x p0) +
        (C - 4 * z) * (gammaOf x p0 - 1 + (1 - delta) / 2 + epsStar) * x /
          (gammaOf x p0) -
        (1 - delta) * y * x / (gammaOf x p0) =
        (max 0 (y - 1) - z) * x + 4 * z * (1 + (1 - delta)) * x / (gammaOf x p0) +
          (C - 4 * z) * (gammaOf x p0 - 1 + (1 - delta) / 2 + epsStar) * x /
            (gammaOf x p0) + 2 * z * x * sExp (gammaOf x p0) / (gammaOf x p0) -
          4 * z * x / (gammaOf x p0) - (1 - delta) * y * x / (gammaOf x p0) := by ring
    have htot' := htotal
    rw [hMainEq, hcombine] at htot'
    linarith [htot', hEmult, hEcomb, hEsmax, hEr, hEden, hE2j,
      hextra_eps, hextra_deltaC]
  have hsum_rat : (errBudget / 8 : ℝ) + errBudget / 200 + errBudget / 50 +
      errBudget / 20 + errBudget / 100 + errBudget / 100 + errBudget / 10 +
      errBudget / 10 + errBudget / 100 ≤ errBudget / 2 := by
    unfold errBudget; norm_num
  have hsum_mul := mul_le_mul_of_nonneg_right hsum_rat (le_of_lt hx0)
  linarith [hmain_bound, hsum_mul]

end

end P312III
