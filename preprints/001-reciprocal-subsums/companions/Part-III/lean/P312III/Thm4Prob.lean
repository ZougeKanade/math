import P312III.Thm4Setup7
import P312III.Thm4Analytic8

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

lemma card_ge_ten_x_div_L {x : ℝ} {F : Finset ℕ} (hs : AnalyticSmall x)
    (hMlo : (1 + (1 - delta)) * L x - 4 * Real.log (L x) ≤ Real.log (F.card : ℝ)) :
    10 * (x / L x) ≤ (F.card : ℝ) := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hLbig := hs.hL_big
  have hxLpos : 0 < x / L x := by positivity
  have hdl : delta ≤ 1 / 2 := by unfold delta; norm_num
  have hlogLsmall : Real.log (L x) ≤ L x / 1000 := by
    have h := hs.logL_le; linarith
  have hFcardpos : (0 : ℝ) < (F.card : ℝ) := by
    by_contra hnot
    have hle0 : (F.card : ℝ) ≤ 0 := le_of_not_gt hnot
    have hnonneg : (0 : ℝ) ≤ (F.card : ℝ) := Nat.cast_nonneg _
    have h0R : (F.card : ℝ) = 0 := le_antisymm hle0 hnonneg
    have h0nat : F.card = 0 := by exact_mod_cast h0R
    have hlogM : Real.log (F.card : ℝ) = 0 := by
      rw [show (F.card : ℝ) = 0 by rw [h0nat]; norm_num]
      simp
    have hlogLnn : 0 ≤ Real.log (L x) := Real.log_nonneg (by linarith [hLbig])
    have hhalf : L x / 2 ≤ (1 + (1 - delta)) * L x := by nlinarith
    have hlog4 : 4 * Real.log (L x) ≤ 4 * (L x / 1000) := by linarith
    have hlog4le : 4 * (L x / 1000) ≤ L x / 2 := by linarith
    have hpos : 0 < (1 + (1 - delta)) * L x - 4 * Real.log (L x) := by linarith
    linarith
  have hlog10 : Real.log (10 : ℝ) ≤ 4 := by
    have h10 : (10 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 10) h10
    rw [Real.log_pow] at h
    have hlog2le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    push_cast at h
    linarith
  have hlogLnn : 0 ≤ Real.log (L x) := Real.log_nonneg (by linarith [hLbig])
  have htlog : Real.log (10 * (x / L x)) =
      Real.log 10 + L x - Real.log (L x) := by
    rw [Real.log_mul (by norm_num : (10 : ℝ) ≠ 0) (ne_of_gt hxLpos)]
    rw [Real.log_div (ne_of_gt hx0) (ne_of_gt hLpos)]
    have hlogx : Real.log x = L x := rfl
    rw [hlogx]
    ring
  have hlow : Real.log 10 + L x - Real.log (L x) ≤
      (1 + (1 - delta)) * L x - 4 * Real.log (L x) := by
    have hhalf : L x / 2 ≤ (1 - delta) * L x := by nlinarith
    have h3log : 3 * Real.log (L x) ≤ 3 * (L x / 1000) := by linarith
    have hLin : 3 * (L x / 1000) + 4 ≤ L x / 2 := by linarith
    have hrearr : L x - Real.log (L x) + Real.log 10 ≤
        (1 + (1 - delta)) * L x - 4 * Real.log (L x) := by linarith
    linarith
  have hlogta : Real.log (10 * (x / L x)) ≤ Real.log (F.card : ℝ) := by
    rw [htlog]
    linarith
  have htapos : 0 < 10 * (x / L x) := by positivity
  have hle := (Real.log_le_log_iff htapos hFcardpos).mp hlogta
  exact hle

lemma goodUnions_prob_bound {x : ℝ} {F : Finset ℕ} {p0 l : ℕ}
    (hs : AnalyticSmall x)
    (hFp : ∀ p ∈ F, p.Prime) (hFne : F.Nonempty)
    (hp0mem : p0 ∈ F) (hFmin : ∀ p ∈ F, p0 ≤ p)
    (hFlt : ∀ p ∈ F, p < 2 * p0)
    (hp0dom : x ^ (2 - delta) ≤ (p0 : ℝ))
    (hMlo : (1 + (1 - delta)) * L x - 4 * Real.log (L x) ≤ Real.log (F.card : ℝ))
    (hMhi : Real.log (F.card : ℝ) ≤ (1 + (1 - delta)) * L x)
    (hγhi : gammaOf x p0 ≤ 2.34)
    (hl1 : 1 ≤ l)
    (hl_n : (l : ℝ) ≤ (beta + sigma61) * (nSample x p0 : ℝ))
    (hMl : (l : ℝ) + 1 ≤ (F.card : ℝ) / 2) :
    ((goodUnions x F (Bbox x p0) l).card : ℝ) / (Nat.choose F.card l : ℝ) ≤
      Real.exp (- marginEta * x) := by
  classical
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hLbig := hs.hL_big
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog2ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    linarith
  have hγlo : 2 - delta ≤ gammaOf x p0 := gamma_lower hs hp0dom
  have hγpos : 0 < gammaOf x p0 := by
    have h := hγlo; unfold delta at h; norm_num at h; linarith
  have hγ1 : 1 ≤ gammaOf x p0 := by
    have h := hγlo; unfold delta at h; norm_num at h; linarith
  have hγLpos : 0 < gammaOf x p0 * L x := mul_pos hγpos hLpos
  set B : ℕ := Bbox x p0
  have hBge := Bbox_ge_one hs hp0dom
  have hBpos : (0 : ℝ) < (B : ℝ) := by
    dsimp [B]; exact lt_of_lt_of_le zero_lt_one hBge
  have hBnatpos : 0 < B := by exact_mod_cast hBpos
  have hBlt : B < p0 := by dsimp [B]; exact Bbox_lt_p0 hs hp0dom
  have h2Blt := two_Bbox_lt_p0 hs hp0dom
  have h2B : 2 * B ≤ p0 - 1 := by omega
  have hp0_16 : 16 ≤ p0 := p0_ge_16 hs hp0dom
  have hp0ge2 : 2 ≤ p0 := by omega
  have hp0pos : 0 < p0 := by omega
  have hp0_1 : 1 < p0 := by omega
  have hfl : frontSize x l ≤ l := frontSize_le_l (by linarith) hl1
  have hlx : (l : ℝ) ≤ x := by
    have hl2 := sample_l_le hs hp0dom hγhi hl_n
    have hratio : (2 / L x) ≤ 1 := by
      rw [div_le_one hLpos]; linarith
    have h2x : 2 * x / L x = (2 / L x) * x := by field_simp [ne_of_gt hLpos]
    have hxL_le : 2 * x / L x ≤ x := by
      rw [h2x]
      have := mul_le_mul_of_nonneg_right hratio (le_of_lt hx0)
      nlinarith [this]
    linarith [hl2, hxL_le]
  have hpowfront : (2 * p0) ^ (l - frontSize x l) < p0 ^ frontSize x l :=
    frontSize_pow_gt hs hp0dom hl1
  have hcut : 2 * 2 ^ (rStart p0 B) * B ≤ p0 :=
    rStart_pow_le hBnatpos hp0ge2 h2B
  have hT0lt : Tzero x < 2 ^ (rStart p0 B) := by
    have h := Tzero_lt_pow_rStart (B := Bbox x p0) hs hp0dom
      (by simpa [B] using hBnatpos) (by simpa [B] using h2B)
    simpa [B] using h
  have hT1 : 1 ≤ Tzero x := Tzero_ge_one x hs.x_ge_one
  set r0 : ℕ := rStart p0 B
  set R : ℕ := rEnd x p0 l
  have hMge : 10 * (x / L x) ≤ (F.card : ℝ) := card_ge_ten_x_div_L hs hMlo
  have hMpos : (0 : ℝ) < (F.card : ℝ) := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 * (x / L x)) hMge
  have hMge1 : 1 ≤ F.card := by
    have hpost : 0 < F.card := by exact_mod_cast hMpos
    omega
  have choose_pos : (0 : ℝ) < (Nat.choose F.card l : ℝ) := by
    apply Nat.cast_pos.mpr
    apply Nat.choose_pos
    have hle : (l : ℝ) ≤ (F.card : ℝ) := by nlinarith [hMl]
    exact_mod_cast hle
  by_cases hnonempty : r0 ≤ R
  · have hR4 : 4 ≤ R := by
      have h1 : 4 ≤ rStart p0 B := by dsimp [B]; exact rStart_ge_four hs hp0dom
      exact le_trans h1 hnonempty
    have hR4' : 4 ≤ rEnd x p0 l := by simpa [R] using hR4
    have hYmax_le : (beta + 2 * sigma61) * (2 + 2 * delta) ≤ 3 / 2 := by
      unfold beta sigma61 delta; norm_num
    have hyb_all : (l : ℝ) * gammaOf x p0 * L x / x ≤
        (beta + 2 * sigma61) * (2 + 2 * delta) :=
      sample_y_le_max hs hp0dom hγlo hγhi hl_n
    have hy_le15 : (l : ℝ) * gammaOf x p0 * L x / x ≤ 3 / 2 :=
      le_trans hyb_all hYmax_le
    have hMK : ∀ r, r ≤ R → jR p0 r ≤ F.card := by
      intro r' hr'R
      have hr'R' : r' ≤ rEnd x p0 l := by simpa [R] using hr'R
      have hjb := jR_bounds (r := r') hs hp0dom hγlo
      have hz' := z_le_kappa (r := r') hs hp0dom hγhi hl_n hR4' hr'R'
      have hz'_le1 : (r' : ℝ) * Real.log 2 / x ≤ 1 := by linarith
      have hr'zx : ((r' : ℝ) * Real.log 2 / x) * x = (r' : ℝ) * Real.log 2 := by
        field_simp [ne_of_gt hx0]
      have hja' : (jR p0 r' : ℝ) ≤
          2 * ((r' : ℝ) * Real.log 2 / x) * x / (gammaOf x p0 * L x) + 2 := by
        have h := hjb.2
        have heq : 2 * (r' : ℝ) * Real.log 2 / (gammaOf x p0 * L x) =
            2 * ((r' : ℝ) * Real.log 2 / x) * x / (gammaOf x p0 * L x) := by
          have hxne : x ≠ 0 := ne_of_gt hx0
          have hdne : gammaOf x p0 * L x ≠ 0 := ne_of_gt hγLpos
          field_simp [hxne, hdne]
        have h' := h
        rw [heq] at h'
        exact h'
      have hnum_le : 2 * ((r' : ℝ) * Real.log 2 / x) * x ≤ 2 * x := by
        have h := mul_le_mul_of_nonneg_right hz'_le1 (le_of_lt hx0)
        have hr'zx2 : ((r' : ℝ) * Real.log 2 / x) * x = (r' : ℝ) * Real.log 2 := hr'zx
        nlinarith [h]
      have hdiv_le : 2 * ((r' : ℝ) * Real.log 2 / x) * x / (gammaOf x p0 * L x) ≤
          2 * x / (gammaOf x p0 * L x) :=
        div_le_div_of_nonneg_right hnum_le (le_of_lt hγLpos)
      have hxL_ge2 : (2 : ℝ) ≤ x / L x := by
        have hqx : L x / 4 ≤ x / L x := by
          rw [le_div_iff₀ hLpos]; nlinarith [hs.x_ge_L_sq_div]
        linarith [hqx, hLbig]
      have hden_ge : L x ≤ gammaOf x p0 * L x := by
        calc L x = 1 * L x := by ring
          _ ≤ gammaOf x p0 * L x := mul_le_mul_of_nonneg_right hγ1 (le_of_lt hLpos)
      have hdiv2 : 2 * x / (gammaOf x p0 * L x) ≤ 2 * x / L x :=
        div_le_div_of_nonneg_left (by positivity) hLpos hden_ge
      have h2xL_eq : 2 * x / L x = 2 * (x / L x) := by field_simp [ne_of_gt hLpos]
      have hj_le : (jR p0 r' : ℝ) ≤ 2 * x / L x + 2 := by linarith [hja', hdiv_le, hdiv2]
      have hbound : 2 * x / L x + 2 ≤ 10 * (x / L x) := by
        rw [h2xL_eq]; linarith [hxL_ge2]
      have hj_le_M : (jR p0 r' : ℝ) ≤ (F.card : ℝ) := by linarith [hj_le, hbound, hMge]
      exact_mod_cast hj_le_M
    have hIcc_bound : ∀ r ∈ Finset.Icc r0 R,
        Real.log (rangeR x F B p0 l (frontSize x l) (Tzero x) r) -
          Real.log (Nat.choose F.card l : ℝ) ≤
        -(3 * marginEta) * x := by
      intro r hrI
      have hr := Finset.mem_Icc.mp hrI
      have hr0 : rStart p0 (Bbox x p0) ≤ r := by
        have h1 : rStart p0 B ≤ r := hr.1
        simpa [B] using h1
      have hrR : r ≤ rEnd x p0 l := by simpa [R] using hr.2
      have hr1 : 1 ≤ r := by
        have h1 : 4 ≤ rStart p0 B := by dsimp [B]; exact rStart_ge_four hs hp0dom
        omega
      let y : ℝ := (l : ℝ) * gammaOf x p0 * L x / x
      let C : ℝ := (frontSize x l : ℝ) * gammaOf x p0 * L x / x
      let z : ℝ := (r : ℝ) * Real.log 2 / x
      have hy0 : 99 / 100 ≤ y := by
        dsimp [y]
        have hr0R : rStart p0 (Bbox x p0) ≤ rEnd x p0 l := le_trans hr0 hrR
        exact sample_y_ge hs hp0dom hγlo hγhi hl_n hr0R
      have hy1 : y ≤ (beta + 2 * sigma61) * gammaOf x p0 / (gammaOf x p0 - 1) := by
        dsimp [y]
        exact sample_y_upper hs hp0dom hγhi hl_n
      have hzk_raw := z_le_kappa (r := r) hs hp0dom hγhi hl_n hR4' hrR
      have hzk : z ≤ y - 1 + 1 / 100000000 := by dsimp [z, y]; exact hzk_raw
      have hz2 : z ≤ max 0 (y - 1) + 1 / 1000000 := by
        have hmaxle : y - 1 ≤ max 0 (y - 1) := le_max_right _ _
        linarith
      have hz20_raw := z_le_3_20 (r := r) hs hp0dom hγlo hγhi hl_n hR4' hrR
      have hz20 : z ≤ 3 / 20 := by dsimp [z]; exact hz20_raw
      have hz_nonneg : 0 ≤ z := by
        dsimp [z]
        apply div_nonneg
        · exact mul_nonneg (Nat.cast_nonneg r) (le_of_lt hlog2pos)
        · exact le_of_lt hx0
      have hCge : y / 2 ≤ C := by
        have hfront := frontSize_ge_half hLpos hl1
        have hfac_nonneg : 0 ≤ gammaOf x p0 * L x / x := by
          apply div_nonneg (mul_nonneg (le_of_lt hγpos) (le_of_lt hLpos)) (le_of_lt hx0)
        have hmul := mul_le_mul_of_nonneg_right hfront hfac_nonneg
        have heq1 : ((l : ℝ) / 2) * (gammaOf x p0 * L x / x) = y / 2 := by
          dsimp [y]; field_simp [ne_of_gt hx0]
        have heq2 : (frontSize x l : ℝ) * (gammaOf x p0 * L x / x) = C := by
          dsimp [C]; field_simp [ne_of_gt hx0]
        rwa [heq1, heq2] at hmul
      have hyb_y : y ≤ (beta + 2 * sigma61) * (2 + 2 * delta) := by dsimp [y]; exact hyb_all
      have hC4_raw := C_sub_4z_ge_real hy0 hzk hyb_y hCge
      have hC4 : 1 / 10000 ≤ C - 4 * z := hC4_raw
      have hlogQ := log_Q_bound hs hp0dom hγlo hγhi hl_n hR4' hrR
      have hlogbound := range_log_bound
        (x := x) (F := F) (p0 := p0) (l := l) (r := r)
        (y := y) (C := C) (z := z)
        hs hp0dom hγlo hγhi hFne hMlo hMhi hl1 hlx hfl hMl
        (hMK r hr.2) (two_jR_le_front hs hp0dom hγlo hγhi hl1 hl_n hr0 hrR)
        hr1 rfl rfl rfl hz2 hz20 hy0 hy1 hC4 hCge hlogQ
      have hnum := mainExp_le_neg hγlo hγhi hy0 hy1 hz_nonneg hz20 hz2
      have hmul := mul_le_mul_of_nonneg_right hnum (le_of_lt hx0)
      have hEq : (-(7 / 2 : ℝ) * marginEta) * x + (errBudget / 2) * x =
          -(3 * marginEta) * x := by
        have : (-(7 / 2 : ℝ) * marginEta) + errBudget / 2 = -(3 * marginEta) := by
          unfold marginEta errBudget; norm_num
        calc (-(7 / 2 : ℝ) * marginEta) * x + (errBudget / 2) * x
            = ((-(7 / 2 : ℝ) * marginEta) + errBudget / 2) * x := by ring
          _ = -(3 * marginEta) * x := by rw [this]
      linarith [hlogbound, hmul, hEq]
    have hterm_prob : ∀ r ∈ Finset.Icc r0 R,
        rangeR x F B p0 l (frontSize x l) (Tzero x) r ≤
          Real.exp (-(3 * marginEta) * x) * (Nat.choose F.card l : ℝ) := by
      intro r hrI
      have hr := Finset.mem_Icc.mp hrI
      have hrange_pos : 0 < rangeR x F B p0 l (frontSize x l) (Tzero x) r := by
        unfold rangeR
        have h1 : (0 : ℝ) < ((2 * lmultBound x p0 l r + 1 : ℕ) : ℝ) := by positivity
        have hchoosej : (0 : ℝ) < (Nat.choose F.card (jR p0 r) : ℝ) := by
          apply Nat.cast_pos.mpr
          apply Nat.choose_pos
          exact hMK r hr.2
        have hsmaxpos : 0 < smaxBound B p0 := smaxBound_pos hBnatpos hp0pos
        have hravgpos : 0 < ravgBound F B p0 (qhiR r) (Tzero x) :=
          ravgBound_pos hFne hp0_1 hBnatpos
        have hpow1 : 0 < ((F.card : ℝ) * smaxBound B p0) ^ (jR p0 r) :=
          pow_pos (mul_pos hMpos hsmaxpos) _
        have hfac1 : (0 : ℝ) < (Nat.factorial (jR p0 r) : ℝ) := by
          exact_mod_cast Nat.factorial_pos _
        have hfrac1 : 0 < ((F.card : ℝ) * smaxBound B p0) ^ (jR p0 r) /
            (Nat.factorial (jR p0 r) : ℝ) := div_pos hpow1 hfac1
        have hpow2 : 0 < ((F.card : ℝ) * ravgBound F B p0 (qhiR r) (Tzero x)) ^
            (frontSize x l - 2 * jR p0 r) :=
          pow_pos (mul_pos hMpos hravgpos) _
        have hfac2 : (0 : ℝ) <
            (Nat.factorial (frontSize x l - 2 * jR p0 r) : ℝ) := by
          exact_mod_cast Nat.factorial_pos _
        have hfrac2 : 0 < ((F.card : ℝ) * ravgBound F B p0 (qhiR r) (Tzero x)) ^
            (frontSize x l - 2 * jR p0 r) /
            (Nat.factorial (frontSize x l - 2 * jR p0 r) : ℝ) := div_pos hpow2 hfac2
        exact mul_pos (mul_pos (mul_pos h1 hchoosej) hfrac1) hfrac2
      have hlogr := hIcc_bound r hrI
      have hratio_eq : rangeR x F B p0 l (frontSize x l) (Tzero x) r /
          (Nat.choose F.card l : ℝ) =
          Real.exp (Real.log (rangeR x F B p0 l (frontSize x l) (Tzero x) r) -
            Real.log (Nat.choose F.card l : ℝ)) := by
        rw [Real.exp_sub, Real.exp_log hrange_pos, Real.exp_log choose_pos]
      have hratio_le : rangeR x F B p0 l (frontSize x l) (Tzero x) r /
          (Nat.choose F.card l : ℝ) ≤ Real.exp (-(3 * marginEta) * x) := by
        rw [hratio_eq]
        exact Real.exp_le_exp.mpr hlogr
      calc rangeR x F B p0 l (frontSize x l) (Tzero x) r
          = (rangeR x F B p0 l (frontSize x l) (Tzero x) r /
              (Nat.choose F.card l : ℝ)) * (Nat.choose F.card l : ℝ) := by
            field_simp [ne_of_gt choose_pos]
        _ ≤ Real.exp (-(3 * marginEta) * x) * (Nat.choose F.card l : ℝ) :=
            mul_le_mul_of_nonneg_right hratio_le (le_of_lt choose_pos)
    have h2j : ∀ r ∈ Finset.Icc r0 R, 2 * jR p0 r ≤ frontSize x l := by
      intro r hrI
      have hr := Finset.mem_Icc.mp hrI
      have hr0' : rStart p0 (Bbox x p0) ≤ r := by simpa [B] using hr.1
      have hrR' : r ≤ rEnd x p0 l := by simpa [R] using hr.2
      exact two_jR_le_front hs hp0dom hγlo hγhi hl1 hl_n hr0' hrR'
    have hRpow : Nat.ceil (coeffK x p0 l) ≤ 2 ^ R := by
      dsimp [R]; exact rEnd_pow
    have hcard_le := card_goodUnions_le_sum_ranges
      (x := x) (F := F) (B := B) (p0 := p0) (l := l) (r0 := r0) (R := R)
      (T0 := Tzero x) (f := frontSize x l)
      hx0 hFp hFne hFmin hFlt hBlt hp0_16 hfl hpowfront hcut hRpow hT1 hT0lt h2j
    have hsum_le : (∑ r ∈ Finset.Icc r0 R,
        rangeR x F B p0 l (frontSize x l) (Tzero x) r) ≤
        ((Finset.Icc r0 R).card : ℝ) *
          (Real.exp (-(3 * marginEta) * x) * (Nat.choose F.card l : ℝ)) := by
      calc (∑ r ∈ Finset.Icc r0 R,
            rangeR x F B p0 l (frontSize x l) (Tzero x) r)
          ≤ ∑ r ∈ Finset.Icc r0 R,
              Real.exp (-(3 * marginEta) * x) * (Nat.choose F.card l : ℝ) :=
            Finset.sum_le_sum hterm_prob
        _ = ((Finset.Icc r0 R).card : ℝ) *
              (Real.exp (-(3 * marginEta) * x) * (Nat.choose F.card l : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hgu_le : ((goodUnions x F B l).card : ℝ) ≤
        ((Finset.Icc r0 R).card : ℝ) *
          (Real.exp (-(3 * marginEta) * x) * (Nat.choose F.card l : ℝ)) :=
      le_trans hcard_le hsum_le
    have hdiv_le : ((goodUnions x F B l).card : ℝ) / (Nat.choose F.card l : ℝ) ≤
        ((Finset.Icc r0 R).card : ℝ) * Real.exp (-(3 * marginEta) * x) := by
      calc ((goodUnions x F B l).card : ℝ) / (Nat.choose F.card l : ℝ)
          ≤ (((Finset.Icc r0 R).card : ℝ) *
              (Real.exp (-(3 * marginEta) * x) * (Nat.choose F.card l : ℝ))) /
              (Nat.choose F.card l : ℝ) :=
            div_le_div_of_nonneg_right hgu_le (le_of_lt choose_pos)
        _ = ((Finset.Icc r0 R).card : ℝ) * Real.exp (-(3 * marginEta) * x) := by
            field_simp [ne_of_gt choose_pos]
    -- R upper bound
    have hR_le : (R : ℝ) ≤ 3 * x := by
      have hK := rEnd_bounds hs hp0dom hR4'
      have h2R := hK.2
      have hlogK_le_x : Real.log (coeffK x p0 l) ≤ x := by
        have hlogKrec := coeffK_log_eq (x := x) (p0 := p0) (l := l) hs hp0dom
        have hl_le := sample_l_le hs hp0dom hγhi hl_n
        have hllog2_le : (l : ℝ) * Real.log 2 ≤ x / 4 := by
          have h1 : (l : ℝ) * Real.log 2 ≤ (l : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hlog2le (by positivity)
          have hden : (8 : ℝ) ≤ L x := by linarith [hLbig]
          have h2 : (l : ℝ) ≤ 2 * x / L x := hl_le
          have h3 : 2 * x / L x ≤ (1 / 4 : ℝ) * x := by
            have hratio : 2 / L x ≤ 1 / 4 := by
              rw [div_le_iff₀ hLpos]; linarith
            calc 2 * x / L x = (2 / L x) * x := by field_simp [ne_of_gt hLpos]
              _ ≤ (1 / 4 : ℝ) * x := mul_le_mul_of_nonneg_right hratio (le_of_lt hx0)
          linarith
        have hL_le_x : L x ≤ (4 / 1000000000 : ℝ) * x := by
          have h := L_div_x_le hs
          have hm := mul_le_mul_of_nonneg_right h (le_of_lt hx0)
          have heq : (L x / x) * x = L x := by field_simp [ne_of_gt hx0]
          rwa [heq] at hm
        have hepsL_le : epsStar * L x ≤ x / 4 := by
          have heps : epsStar ≤ 1 := by unfold epsStar; norm_num
          have h1 : epsStar * L x ≤ L x := by
            have := mul_le_mul_of_nonneg_right heps (le_of_lt hLpos)
            linarith
          have hcoef : (4 / 1000000000 : ℝ) ≤ 1 / 4 := by norm_num
          have hq := mul_le_mul_of_nonneg_right hcoef (le_of_lt hx0)
          have hquarter : L x ≤ (1 / 4 : ℝ) * x := le_trans hL_le_x hq
          linarith [h1, hquarter]
        rw [hlogKrec]
        have hyx : (l : ℝ) * gammaOf x p0 * L x ≤ (3 / 2) * x := by
          have h := mul_le_mul_of_nonneg_right hy_le15 (le_of_lt hx0)
          have h2 : ((l : ℝ) * gammaOf x p0 * L x / x) * x =
              (l : ℝ) * gammaOf x p0 * L x := by field_simp [ne_of_gt hx0]
          rw [h2] at h
          linarith
        nlinarith [hyx, hllog2_le, hepsL_le]
      have hlog2R_eq : (R : ℝ) * Real.log 2 = Real.log ((2 ^ R : ℕ) : ℝ) := by
        have hcast : ((2 ^ R : ℕ) : ℝ) = (2 : ℝ) ^ R := by push_cast; rfl
        rw [hcast, Real.log_pow]
      have hRlog_le : Real.log ((2 ^ R : ℕ) : ℝ) ≤
          Real.log (4 * coeffK x p0 l) := by
        have hpos2R : (0 : ℝ) < ((2 ^ R : ℕ) : ℝ) := by positivity
        exact Real.log_le_log hpos2R h2R
      have hKpos := coeffK_pos (x := x) (p0 := p0) (l := l) hs hp0dom
      have hlog4K : Real.log (4 * coeffK x p0 l) =
          Real.log 4 + Real.log (coeffK x p0 l) := by
        rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (ne_of_gt hKpos)]
      have hlog4le : Real.log (4 : ℝ) ≤ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
        push_cast; nlinarith [hlog2le]
      have hbound_log : (R : ℝ) * Real.log 2 ≤ x + 2 := by
        rw [hlog2R_eq]
        linarith [hRlog_le, hlog4K, hlog4le, hlogK_le_x]
      have hRge0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
      have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := hlog2ge
      have hR_half : (R : ℝ) / 2 ≤ (R : ℝ) * Real.log 2 := by
        nlinarith [hRge0, hhalf]
      have hxge := hs.x_ge_billion
      nlinarith [hR_half, hbound_log, hxge]
    have hR_card_le : ((Finset.Icc r0 R).card : ℝ) ≤ 3 * x + 1 := by
      have hnat : (Finset.Icc r0 R).card ≤ R + 1 := by
        rw [Nat.card_Icc]
        exact Nat.sub_le _ _
      have hcast : ((Finset.Icc r0 R).card : ℝ) ≤ (R : ℝ) + 1 := by exact_mod_cast hnat
      linarith [hcast, hR_le]
    -- exponential growth
    have hexp_growth : 3 * x + 1 ≤ Real.exp (2 * marginEta * x) := by
      have hxge := hs.x_ge_billion
      have hx1 : (1 : ℝ) ≤ x := by linarith
      set t : ℝ := 2 * marginEta * x
      have ht_eq : t = (1 / 50000 : ℝ) * x := by
        dsimp [t]; unfold marginEta; norm_num
      have htpos : 0 < t := by rw [ht_eq]; positivity
      have h1 : (1 : ℝ) + t / 3 ≤ Real.exp (t / 3) := by
        have := Real.add_one_le_exp (t / 3)
        linarith
      have h2 : (1 + t / 3) ^ 3 ≤ (Real.exp (t / 3)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
      have h3 : (Real.exp (t / 3)) ^ 3 = Real.exp t := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      have hcoef_le : 3 * x + 1 ≤ (t / 3) ^ 3 := by
        have hx3 : (1000000000000000000 : ℝ) * x ≤ x ^ 3 := by
          have hx2 : (1000000000000000000 : ℝ) ≤ x ^ 2 := by
            have h1 : (1000000000 : ℝ) * 1000000000 ≤ x * x :=
              mul_le_mul hxge hxge (by norm_num) (le_of_lt hx0)
            norm_num at h1
            linarith
          have h1 : (1000000000000000000 : ℝ) * x ≤ x ^ 2 * x :=
            mul_le_mul_of_nonneg_right hx2 (le_of_lt hx0)
          have h2 : x ^ 2 * x = x ^ 3 := by ring
          linarith
        have hcoefnum : (4 : ℝ) ≤ (1 / 3375000000000000 : ℝ) * 1000000000000000000 := by
          norm_num
        have hcoef : (4 : ℝ) * x ≤
            (1 / 3375000000000000 : ℝ) * ((1000000000000000000 : ℝ) * x) := by
          have h := mul_le_mul_of_nonneg_right hcoefnum (le_of_lt hx0)
          calc (4 : ℝ) * x ≤ ((1 / 3375000000000000 : ℝ) * 1000000000000000000) * x := h
            _ = (1 / 3375000000000000 : ℝ) * ((1000000000000000000 : ℝ) * x) := by ring
        have hT3 : (t / 3) ^ 3 = (1 / 3375000000000000 : ℝ) * x ^ 3 := by
          rw [ht_eq]
          norm_num
          ring
        have h45 : (1 / 3375000000000000 : ℝ) * ((1000000000000000000 : ℝ) * x) ≤
            (1 / 3375000000000000 : ℝ) * x ^ 3 :=
          mul_le_mul_of_nonneg_left hx3 (by norm_num)
        have hcoef4 : (4 : ℝ) * x ≤ (1 / 3375000000000000 : ℝ) * x ^ 3 := le_trans hcoef h45
        have h4x : 3 * x + 1 ≤ 4 * x := by linarith
        rw [hT3]
        linarith [hcoef4, h4x]
      have h4 : (t / 3) ^ 3 ≤ (1 + t / 3) ^ 3 := by
        apply pow_le_pow_left₀ (by positivity)
        linarith
      have hexp_le : Real.exp t ≤ (Real.exp (t / 3)) ^ 3 := by linarith [h3]
      linarith [hcoef_le, h4, h2, h3]
    have hfactor_le : ((Finset.Icc r0 R).card : ℝ) ≤ Real.exp (2 * marginEta * x) :=
      le_trans hR_card_le hexp_growth
    have hexp_pos : (0 : ℝ) ≤ Real.exp (-(3 * marginEta) * x) := le_of_lt (Real.exp_pos _)
    have hprod_le : ((Finset.Icc r0 R).card : ℝ) * Real.exp (-(3 * marginEta) * x) ≤
        Real.exp (- marginEta * x) := by
      have h1 := mul_le_mul_of_nonneg_right hfactor_le hexp_pos
      have heq_exp : Real.exp (2 * marginEta * x) * Real.exp (-(3 * marginEta) * x) =
          Real.exp (- marginEta * x) := by
        rw [← Real.exp_add]
        congr 1
        ring
      linarith
    calc ((goodUnions x F B l).card : ℝ) / (Nat.choose F.card l : ℝ)
        ≤ ((Finset.Icc r0 R).card : ℝ) * Real.exp (-(3 * marginEta) * x) := hdiv_le
      _ ≤ Real.exp (- marginEta * x) := hprod_le
  · have hlt : R < r0 := lt_of_not_ge hnonempty
    have hIcc_empty : Finset.Icc r0 R = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      rw [Finset.mem_Icc] at hz
      omega
    have h2j : ∀ r ∈ Finset.Icc r0 R, 2 * jR p0 r ≤ frontSize x l := by
      intro r hr
      rw [hIcc_empty] at hr
      simp at hr
    have hRpow : Nat.ceil (coeffK x p0 l) ≤ 2 ^ R := by
      dsimp [R]; exact rEnd_pow
    have hcard_le := card_goodUnions_le_sum_ranges
      (x := x) (F := F) (B := B) (p0 := p0) (l := l) (r0 := r0) (R := R)
      (T0 := Tzero x) (f := frontSize x l)
      hx0 hFp hFne hFmin hFlt hBlt hp0_16 hfl hpowfront hcut hRpow hT1 hT0lt h2j
    rw [hIcc_empty] at hcard_le
    simp at hcard_le
    have hcard0 : (goodUnions x F B l).card = 0 := by
      rw [hcard_le]
      simp
    rw [hcard0]
    simp only [Nat.cast_zero, zero_div]
    exact le_of_lt (Real.exp_pos _)

end

end P312III
