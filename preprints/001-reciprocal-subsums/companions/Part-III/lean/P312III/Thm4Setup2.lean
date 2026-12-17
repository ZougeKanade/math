import P312III.Thm4Setup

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

open Finset Filter

noncomputable section

lemma nSample_le_two {x : ℝ} {p0 : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ)) (hγhi : gammaOf x p0 ≤ 2.34) :
    (nSample x p0 : ℝ) ≤ 2 * x / L x := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hL1 := hs.L_ge_one
  have hLbig := hs.hL_big
  have hγlo := gamma_lower hs hp0
  have hup := nSample_upper hs hp0 hγhi
  have hh_ge : (99 / 100 : ℝ) ≤ gammaOf x p0 - 1 := by
    have h := hγlo; unfold delta at h; norm_num at h; linarith
  have hhpos : 0 < gammaOf x p0 - 1 := by linarith
  have hinv_le : 1 / (gammaOf x p0 - 1) ≤ 100 / 99 := by
    rw [div_le_iff₀ hhpos]
    linarith [hh_ge]
  have hlogL := hs.logL_le
  have hfac_le : 1 + 4 * (Real.log (L x) + 3) / L x ≤ 3 / 2 := by
    have h1 : 4 * (Real.log (L x) + 3) / L x ≤ 1 / 2 := by
      rw [div_le_iff₀ hLpos]
      have h3 : 3 ≤ 3 * L x / 1000000000 := by
        have : (1 : ℝ) ≤ L x / 1000000000 := by linarith
        nlinarith
      have hlog : Real.log (L x) ≤ L x / 1000000000 := hlogL
      nlinarith [hlog, h3]
    linarith
  have hstep1 : (nSample x p0 : ℝ) ≤
      x / ((gammaOf x p0 - 1) * L x) * (3 / 2) + 8 := by
    have hprod := mul_le_mul_of_nonneg_left hfac_le
      (by positivity : (0 : ℝ) ≤ x / ((gammaOf x p0 - 1) * L x))
    calc (nSample x p0 : ℝ)
        ≤ x / ((gammaOf x p0 - 1) * L x) *
            (1 + 4 * (Real.log (L x) + 3) / L x) + 8 := hup
      _ ≤ x / ((gammaOf x p0 - 1) * L x) * (3 / 2) + 8 := by linarith
  have hstep2 : x / ((gammaOf x p0 - 1) * L x) ≤ (100 / 99) * (x / L x) := by
    have heq : x / ((gammaOf x p0 - 1) * L x) =
        (1 / (gammaOf x p0 - 1)) * (x / L x) := by
      field_simp [ne_of_gt hhpos, ne_of_gt hLpos]
    rw [heq]
    exact mul_le_mul_of_nonneg_right hinv_le (by positivity)
  have hstep2b : x / ((gammaOf x p0 - 1) * L x) * (3 / 2) ≤
      (50 / 33 : ℝ) * (x / L x) := by
    have h := mul_le_mul_of_nonneg_right hstep2 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have heq : ((100 / 99 : ℝ) * (x / L x)) * (3 / 2) =
        (50 / 33 : ℝ) * (x / L x) := by ring
    linarith
  have hn_le : (nSample x p0 : ℝ) ≤ (50 / 33 : ℝ) * (x / L x) + 8 := by
    linarith [hstep1, hstep2b]
  have hqx : L x / 4 ≤ x / L x := by
    rw [le_div_iff₀ hLpos]
    nlinarith [hs.x_ge_L_sq_div]
  have hxL_big : (8 : ℝ) ≤ (16 / 33 : ℝ) * (x / L x) := by
    have h1 : (16 / 33 : ℝ) * (L x / 4) ≤ (16 / 33) * (x / L x) :=
      mul_le_mul_of_nonneg_left hqx (by norm_num)
    have h2 : (8 : ℝ) ≤ (16 / 33 : ℝ) * (L x / 4) := by
      have := hs.hL_big
      nlinarith
    linarith
  have hfin : (50 / 33 : ℝ) * (x / L x) + 8 ≤ 2 * (x / L x) := by
    nlinarith [hxL_big]
  have hfin' : (50 / 33 : ℝ) * (x / L x) + 8 ≤ 2 * x / L x := by
    calc (50 / 33 : ℝ) * (x / L x) + 8 ≤ 2 * (x / L x) := hfin
      _ = 2 * x / L x := by ring
  linarith

lemma sample_l_le {x : ℝ} {p0 l : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ)) (hγhi : gammaOf x p0 ≤ 2.34)
    (hl_n : (l : ℝ) ≤ (beta + sigma61) * (nSample x p0 : ℝ)) :
    (l : ℝ) ≤ 2 * x / L x := by
  have hn := nSample_le_two hs hp0 hγhi
  have hβ : beta + sigma61 ≤ 1 := by unfold beta sigma61; norm_num
  have hn_nonneg : (0 : ℝ) ≤ (nSample x p0 : ℝ) := by positivity
  have hmul := mul_le_mul hβ hn hn_nonneg (by norm_num : (0 : ℝ) ≤ 1)
  linarith

lemma sample_y_upper {x : ℝ} {p0 l : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ)) (hγhi : gammaOf x p0 ≤ 2.34)
    (hl_n : (l : ℝ) ≤ (beta + sigma61) * (nSample x p0 : ℝ)) :
    (l : ℝ) * gammaOf x p0 * L x / x ≤
      (beta + 2 * sigma61) * gammaOf x p0 / (gammaOf x p0 - 1) := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hLbig := hs.hL_big
  have hγlo := gamma_lower hs hp0
  have hγpos : 0 < gammaOf x p0 := by
    have hp0gt1 : 1 < p0 := by
      have h16 := p0_ge_16 hs hp0; omega
    unfold gammaOf
    exact div_pos (Real.log_pos (by exact_mod_cast hp0gt1)) hLpos
  have hh_ge : (99 / 100 : ℝ) ≤ gammaOf x p0 - 1 := by
    have h := hγlo; unfold delta at h; norm_num at h; linarith
  have hhpos : 0 < gammaOf x p0 - 1 := by linarith
  have hnup := nSample_upper hs hp0 hγhi
  have hβpos : 0 ≤ beta + sigma61 := by unfold beta sigma61; norm_num
  have hγLpos : 0 < gammaOf x p0 * L x := mul_pos hγpos hLpos
  have hnstep : (nSample x p0 : ℝ) * gammaOf x p0 * L x / x ≤
      gammaOf x p0 / (gammaOf x p0 - 1) *
          (1 + 4 * (Real.log (L x) + 3) / L x) + 8 * gammaOf x p0 * L x / x := by
    have h1 := mul_le_mul_of_nonneg_right hnup (by positivity : (0 : ℝ) ≤ gammaOf x p0 * L x / x)
    have hEq : x / ((gammaOf x p0 - 1) * L x) * (gammaOf x p0 * L x / x) =
        gammaOf x p0 / (gammaOf x p0 - 1) := by
      field_simp [ne_of_gt hhpos, ne_of_gt hLpos]
    have hleft : (nSample x p0 : ℝ) * gammaOf x p0 * L x / x =
        (nSample x p0 : ℝ) * (gammaOf x p0 * L x / x) := by ring
    have hexpand : (x / ((gammaOf x p0 - 1) * L x) *
          (1 + 4 * (Real.log (L x) + 3) / L x) + 8) *
          (gammaOf x p0 * L x / x) =
        (x / ((gammaOf x p0 - 1) * L x) * (gammaOf x p0 * L x / x)) *
          (1 + 4 * (Real.log (L x) + 3) / L x) + 8 * (gammaOf x p0 * L x / x) := by ring
    have hEq3 : 8 * (gammaOf x p0 * L x / x) =
        8 * gammaOf x p0 * L x / x := by ring
    calc (nSample x p0 : ℝ) * gammaOf x p0 * L x / x
        = (nSample x p0 : ℝ) * (gammaOf x p0 * L x / x) := hleft
      _ ≤ (x / ((gammaOf x p0 - 1) * L x) *
            (1 + 4 * (Real.log (L x) + 3) / L x) + 8) *
            (gammaOf x p0 * L x / x) := h1
      _ = (x / ((gammaOf x p0 - 1) * L x) * (gammaOf x p0 * L x / x)) *
            (1 + 4 * (Real.log (L x) + 3) / L x) + 8 * (gammaOf x p0 * L x / x) := hexpand
      _ = gammaOf x p0 / (gammaOf x p0 - 1) *
            (1 + 4 * (Real.log (L x) + 3) / L x) + 8 * gammaOf x p0 * L x / x := by
          rw [hEq, hEq3]
  have hlmult : (l : ℝ) * gammaOf x p0 * L x / x ≤
      (beta + sigma61) * ((nSample x p0 : ℝ) * gammaOf x p0 * L x / x) := by
    have h := mul_le_mul_of_nonneg_right hl_n (by positivity : (0 : ℝ) ≤ gammaOf x p0 * L x / x)
    have hEqn : (nSample x p0 : ℝ) * (gammaOf x p0 * L x / x) =
        (nSample x p0 : ℝ) * gammaOf x p0 * L x / x := by ring
    have hEql : (l : ℝ) * (gammaOf x p0 * L x / x) =
        (l : ℝ) * gammaOf x p0 * L x / x := by ring
    calc (l : ℝ) * gammaOf x p0 * L x / x
        = (l : ℝ) * (gammaOf x p0 * L x / x) := hEql.symm
      _ ≤ ((beta + sigma61) * (nSample x p0 : ℝ)) * (gammaOf x p0 * L x / x) := h
      _ = (beta + sigma61) * ((nSample x p0 : ℝ) * (gammaOf x p0 * L x / x)) := by ring
      _ = (beta + sigma61) * ((nSample x p0 : ℝ) * gammaOf x p0 * L x / x) := by rw [hEqn]
  have hcomb : (l : ℝ) * gammaOf x p0 * L x / x ≤
      (beta + sigma61) * (gammaOf x p0 / (gammaOf x p0 - 1) *
          (1 + 4 * (Real.log (L x) + 3) / L x) + 8 * gammaOf x p0 * L x / x) :=
    le_trans hlmult (mul_le_mul_of_nonneg_left hnstep hβpos)
  have hL_le_x : L x ≤ (4 / 1000000000 : ℝ) * x := by
    have h := L_div_x_le hs
    have hm := mul_le_mul_of_nonneg_right h (le_of_lt hx0)
    have heq : (L x / x) * x = L x := by field_simp [ne_of_gt hx0]
    rwa [heq] at hm
  have hA : 4 * (Real.log (L x) + 3) / L x ≤ 1 / 50000000 := by
    rw [div_le_iff₀ hLpos]
    have h3 : 3 ≤ 3 * L x / 1000000000 := by
      have : (1 : ℝ) ≤ L x / 1000000000 := by linarith
      nlinarith
    have hlog : Real.log (L x) ≤ L x / 1000000000 := hs.logL_le
    have hL := hLpos
    nlinarith [hlog, h3, hL]
  have hB : 8 * (gammaOf x p0 - 1) * L x / x ≤ 1 / 10000000 := by
    have hhle : gammaOf x p0 - 1 ≤ 2.34 := by linarith [hγhi]
    rw [div_le_iff₀ hx0]
    have hmul : (gammaOf x p0 - 1) * L x ≤ 2.34 * ((4 / 1000000000 : ℝ) * x) := by
      calc (gammaOf x p0 - 1) * L x ≤ 2.34 * L x :=
            mul_le_mul_of_nonneg_right hhle (le_of_lt hLpos)
        _ ≤ 2.34 * ((4 / 1000000000 : ℝ) * x) :=
            mul_le_mul_of_nonneg_left hL_le_x (by norm_num)
    nlinarith [hmul, hx0]
  have hβle : beta + sigma61 ≤ 1 := by unfold beta sigma61; norm_num
  have hβA : (beta + sigma61) * (4 * (Real.log (L x) + 3) / L x) ≤ 1 / 50000000 := by
    have h1 := mul_le_mul_of_nonneg_left hA hβpos
    have h2 : (beta + sigma61) * (1 / 50000000) ≤ 1 / 50000000 := by
      have := mul_le_mul_of_nonneg_right hβle (by norm_num : (0 : ℝ) ≤ 1 / 50000000)
      linarith
    linarith
  have hβB : (beta + sigma61) * (8 * (gammaOf x p0 - 1) * L x / x) ≤ 1 / 10000000 := by
    have hnn : 0 ≤ 8 * (gammaOf x p0 - 1) * L x / x := by
      have : 0 ≤ gammaOf x p0 - 1 := le_of_lt hhpos
      positivity
    have h1 := mul_le_mul_of_nonneg_right hβle hnn
    have h2 := mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have hcorr : (beta + sigma61) * (4 * (Real.log (L x) + 3) / L x) +
      (beta + sigma61) * (8 * (gammaOf x p0 - 1) * L x / x) ≤ 3 / 10000000 := by
    linarith [hβA, hβB]
  have hrewrite : (beta + sigma61) *
      (gammaOf x p0 / (gammaOf x p0 - 1) *
          (1 + 4 * (Real.log (L x) + 3) / L x) + 8 * gammaOf x p0 * L x / x) =
      (beta + sigma61) * (gammaOf x p0 / (gammaOf x p0 - 1)) +
        gammaOf x p0 / (gammaOf x p0 - 1) *
          ((beta + sigma61) * (4 * (Real.log (L x) + 3) / L x) +
            (beta + sigma61) * (8 * (gammaOf x p0 - 1) * L x / x)) := by
    field_simp [ne_of_gt hhpos, ne_of_gt hx0]
    ring
  have hratio_pos : 0 ≤ gammaOf x p0 / (gammaOf x p0 - 1) := by positivity
  have hratio_le3 : gammaOf x p0 / (gammaOf x p0 - 1) ≤ 3 := by
    rw [div_le_iff₀ hhpos]
    linarith
  have hratio_ge1 : 1 ≤ gammaOf x p0 / (gammaOf x p0 - 1) := by
    have : gammaOf x p0 - 1 ≤ gammaOf x p0 := by linarith
    exact (one_le_div hhpos).mpr this
  have hmain : (beta + sigma61) * (gammaOf x p0 / (gammaOf x p0 - 1) *
          (1 + 4 * (Real.log (L x) + 3) / L x) + 8 * gammaOf x p0 * L x / x) ≤
      (beta + 2 * sigma61) * gammaOf x p0 / (gammaOf x p0 - 1) := by
    have h1 : (beta + sigma61) * (gammaOf x p0 / (gammaOf x p0 - 1)) +
          gammaOf x p0 / (gammaOf x p0 - 1) *
            ((beta + sigma61) * (4 * (Real.log (L x) + 3) / L x) +
              (beta + sigma61) * (8 * (gammaOf x p0 - 1) * L x / x)) ≤
        (beta + sigma61) * (gammaOf x p0 / (gammaOf x p0 - 1)) +
          (gammaOf x p0 / (gammaOf x p0 - 1)) * (3 / 10000000) := by
      have := mul_le_mul_of_nonneg_left hcorr hratio_pos
      linarith
    have h2 : (gammaOf x p0 / (gammaOf x p0 - 1)) * (3 / 10000000) ≤ sigma61 := by
      have h := mul_le_mul hratio_le3 (by norm_num : (3 / 10000000 : ℝ) ≤ 1 / 1000000)
        (by norm_num) (by norm_num : (0 : ℝ) ≤ 3)
      unfold sigma61
      linarith
    have h3 : sigma61 ≤ sigma61 * (gammaOf x p0 / (gammaOf x p0 - 1)) := by
      calc sigma61 = sigma61 * 1 := by ring
        _ ≤ sigma61 * (gammaOf x p0 / (gammaOf x p0 - 1)) :=
            mul_le_mul_of_nonneg_left hratio_ge1 (by unfold sigma61; positivity)
    have h4 : (beta + 2 * sigma61) * gammaOf x p0 / (gammaOf x p0 - 1) =
        (beta + sigma61) * (gammaOf x p0 / (gammaOf x p0 - 1)) +
          sigma61 * (gammaOf x p0 / (gammaOf x p0 - 1)) := by ring
    rw [hrewrite, h4]
    linarith
  linarith

end

end P312III
