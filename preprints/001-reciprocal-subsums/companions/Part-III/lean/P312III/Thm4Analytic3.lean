import P312III.Thm4Analytic2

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

def Aparam : ℝ := 1 - delta

def Bmid (y g : ℝ) : ℝ :=
  max 0 (y - 1) + (g - 1 - (3 / 2) * Aparam) * (y / 2) / g

def coefZ (g : ℝ) : ℝ :=
  -1 + 2 * Aparam / g + 2 * max (g - 2) 0 / g

def mainExp (y g z : ℝ) : ℝ := Bmid y g + z * coefZ g

/-- The polynomial-like value of `Bmid` at `y = (β+2σ) g/(g-1)`. -/
def P0g (g : ℝ) : ℝ :=
  (beta + 2 * sigma61) * (3 / 2 + (1 / 4 + 3 / 4 * delta) / (g - 1)) - 1

lemma delta_lt : delta < 1 / 10000 := by unfold delta; norm_num
lemma Aparam_pos : 0 < Aparam := by unfold Aparam delta; norm_num
lemma Aparam_le_one : Aparam ≤ 1 := by unfold Aparam delta; norm_num
lemma Aparam_ge : 99999 / 100000 ≤ Aparam := by unfold Aparam delta; norm_num

lemma Bmid_at_Y_eq_P0g {g : ℝ} (hgpos : 0 < g) (hg1pos : 0 < g - 1)
    (hY1 : 1 ≤ (beta + 2 * sigma61) * g / (g - 1)) :
    Bmid ((beta + 2 * sigma61) * g / (g - 1)) g = P0g g := by
  unfold Bmid P0g Aparam
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ (beta + 2 * sigma61) * g / (g - 1) - 1)]
  have hg1ne : g - 1 ≠ 0 := ne_of_gt hg1pos
  have hgne : g ≠ 0 := ne_of_gt hgpos
  field_simp [hg1ne, hgne]
  ring

lemma coefZ_le_15 {g : ℝ} (hg0 : 2 - delta ≤ g) (hg1 : g ≤ 2.34) :
    coefZ g ≤ 3 / 20 := by
  have hgpos : 0 < g := by linarith [delta_pos, delta_lt]
  have hA : Aparam ≤ 1 := Aparam_le_one
  unfold coefZ
  by_cases h2 : g ≤ 2
  · have hmax : max (g - 2) 0 = 0 := max_eq_right (by linarith)
    rw [hmax]
    have hzero : 2 * 0 / g = 0 := by ring
    rw [hzero]
    have hdiv : 2 * Aparam / g ≤ 2 / (2 - delta) := by
      rw [div_le_div_iff₀ hgpos (by linarith [delta_pos, delta_lt])]
      have hA2 : 2 * Aparam ≤ 2 := by nlinarith [hA]
      have hg0' : 2 - delta ≤ g := hg0
      nlinarith [hA2, hg0, delta_pos, delta_lt]
    have h2d : 2 / (2 - delta) ≤ 23 / 20 := by
      rw [div_le_div_iff₀ (by linarith [delta_pos, delta_lt]) (by norm_num : (0 : ℝ) < 20)]
      nlinarith [delta_pos, delta_lt]
    linarith
  · have h2gt : 2 < g := lt_of_not_ge h2
    have hmax : max (g - 2) 0 = g - 2 := max_eq_left (by linarith)
    rw [hmax]
    have heq : -1 + 2 * Aparam / g + 2 * (g - 2) / g = 1 - (2 + 2 * delta) / g := by
      unfold Aparam
      field_simp [ne_of_gt hgpos]
      ring
    rw [heq]
    have hdiv : (2 + 2 * delta) / 2.34 ≤ (2 + 2 * delta) / g := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2.34) hgpos]
      nlinarith [hg1, delta_pos, delta_lt]
    have hrat : 1 - (2 + 2 * delta) / 2.34 ≤ 3 / 20 := by
      have hge : (17 / 20 : ℝ) ≤ (2 + 2 * delta) / 2.34 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2.34)]
        unfold delta
        norm_num
      linarith
    linarith

/-- `coefZ` is at most `1/10` on the sub-range `g ≥ 2.1` and `g ≤ 2.2`. -/
lemma coefZ_le_tenth_of_le {g : ℝ} (hg0 : 21 / 10 ≤ g) (hg1 : g ≤ 22 / 10) :
    coefZ g ≤ 1 / 10 := by
  have hgpos : 0 < g := by linarith
  have h2 : 2 ≤ g := by linarith
  unfold coefZ
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ g - 2)]
  have heq : -1 + 2 * Aparam / g + 2 * (g - 2) / g = 1 - (2 + 2 * delta) / g := by
    unfold Aparam
    field_simp [ne_of_gt hgpos]
    ring
  rw [heq]
  have hdiv : (2 + 2 * delta) / (22 / 10) ≤ (2 + 2 * delta) / g := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 22 / 10) hgpos]
    nlinarith [hg1, delta_pos, delta_lt]
  have hrat : 1 - (2 + 2 * delta) / (22 / 10) ≤ 1 / 10 := by
    have hge : (9 / 10 : ℝ) ≤ (2 + 2 * delta) / (22 / 10) := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 22 / 10)]
      unfold delta
      norm_num
    linarith
  linarith

lemma coefZ_pos_imp {g : ℝ} (hg0 : 2 - delta ≤ g) (hg1 : g ≤ 2.34)
    (hpos : 0 < coefZ g) : 2 + 2 * delta < g := by
  by_contra hnot
  have hle : g ≤ 2 + 2 * delta := le_of_not_gt hnot
  have hgpos : 0 < g := by linarith [delta_pos, delta_lt]
  have hA := Aparam_ge
  unfold coefZ at hpos
  by_cases h2 : g ≤ 2
  · have hmax : max (g - 2) 0 = 0 := max_eq_right (by linarith)
    have hval : -1 + 2 * Aparam / g + 2 * 0 / g = -1 + 2 * Aparam / g := by ring
    rw [hmax, hval] at hpos
    have h2Ag : 2 * Aparam ≤ g := by unfold Aparam; linarith [hg0, delta_pos]
    have hle1 : 2 * Aparam / g ≤ 1 := by
      rw [div_le_one hgpos]; exact h2Ag
    linarith
  · have h2gt : 2 < g := lt_of_not_ge h2
    have hmax : max (g - 2) 0 = g - 2 := max_eq_left (by linarith)
    rw [hmax] at hpos
    have heq : -1 + 2 * Aparam / g + 2 * (g - 2) / g = (g - (2 + 2 * delta)) / g := by
      unfold Aparam
      field_simp [ne_of_gt hgpos]
      ring
    rw [heq] at hpos
    have hnum : 0 < g - (2 + 2 * delta) := by
      exact (div_pos_iff_of_pos_right hgpos).mp hpos
    linarith

lemma P0g_le_of_inv {g r : ℝ} (hinv : 1 / (g - 1) ≤ r) :
    P0g g ≤ (beta + 2 * sigma61) *
      (3 / 2 + (1 / 4 + 3 / 4 * delta) * r) - 1 := by
  have hBpos : 0 ≤ beta + 2 * sigma61 := by unfold beta sigma61; norm_num
  have hcpos : 0 ≤ 1 / 4 + 3 / 4 * delta := by unfold delta; norm_num
  unfold P0g
  have hdiv : (1 / 4 + 3 / 4 * delta) / (g - 1) =
      (1 / 4 + 3 / 4 * delta) * (1 / (g - 1)) := by ring
  rw [hdiv]
  have hmul := mul_le_mul_of_nonneg_left hinv hcpos
  have hadd : 3 / 2 + (1 / 4 + 3 / 4 * delta) * (1 / (g - 1)) ≤
      3 / 2 + (1 / 4 + 3 / 4 * delta) * r := by linarith
  have hmul2 := mul_le_mul_of_nonneg_left hadd hBpos
  linarith

lemma inv_g_sub_one_le_1_2delta {g : ℝ} (hg0 : 2 - delta ≤ g) :
    1 / (g - 1) ≤ 1 + 2 * delta := by
  have hg1pos : 0 < g - 1 := by linarith [delta_lt, delta_pos]
  rw [div_le_iff₀ hg1pos]
  have hprod : (1 + 2 * delta) * (1 - delta) ≤ (1 + 2 * delta) * (g - 1) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith [delta_pos])
    linarith
  have hval : 1 ≤ (1 + 2 * delta) * (1 - delta) := by
    nlinarith [delta_pos, delta_lt]
  linarith

lemma P0g_le_const_start {g : ℝ} (hg0 : 2 - delta ≤ g) (hg1 : g ≤ 2.34) :
    P0g g ≤ - (7 / 2 : ℝ) * marginEta := by
  have hinv := inv_g_sub_one_le_1_2delta hg0
  have h1 := P0g_le_of_inv hinv
  have hconst : (beta + 2 * sigma61) *
      (3 / 2 + (1 / 4 + 3 / 4 * delta) * (1 + 2 * delta)) - 1 ≤
      - (7 / 2 : ℝ) * marginEta := by
    unfold beta sigma61 delta marginEta
    norm_num
  linarith

lemma P0g_le_const_21 {g : ℝ} (hg : 21 / 10 ≤ g) :
    P0g g ≤ - (1 / 100 : ℝ) := by
  have hg1pos : 0 < g - 1 := by linarith
  have hinv : 1 / (g - 1) ≤ 1 / ((21 / 10 : ℝ) - 1) := by
    rw [one_div_le_one_div hg1pos (by norm_num)]
    linarith
  have h1 := P0g_le_of_inv hinv
  have hconst : (beta + 2 * sigma61) *
      (3 / 2 + (1 / 4 + 3 / 4 * delta) * (1 / ((21 / 10 : ℝ) - 1))) - 1 ≤
      - (1 / 100 : ℝ) := by
    unfold beta sigma61 delta
    norm_num
  linarith

lemma P0g_le_const_22 {g : ℝ} (hg : 22 / 10 ≤ g) :
    P0g g ≤ - (2 / 100 : ℝ) := by
  have hg1pos : 0 < g - 1 := by linarith
  have hinv : 1 / (g - 1) ≤ 1 / ((22 / 10 : ℝ) - 1) := by
    rw [one_div_le_one_div hg1pos (by norm_num)]
    linarith
  have h1 := P0g_le_of_inv hinv
  have hconst : (beta + 2 * sigma61) *
      (3 / 2 + (1 / 4 + 3 / 4 * delta) * (1 / ((22 / 10 : ℝ) - 1))) - 1 ≤
      - (2 / 100 : ℝ) := by
    unfold beta sigma61 delta
    norm_num
  linarith

lemma Ymax_le_2B {g : ℝ} (hg : 2 ≤ g) :
    (beta + 2 * sigma61) * g / (g - 1) ≤ 2 * (beta + 2 * sigma61) := by
  have hg1pos : 0 < g - 1 := by linarith
  have hBpos : 0 ≤ beta + 2 * sigma61 := by unfold beta sigma61; norm_num
  rw [div_le_iff₀ hg1pos]
  have hle : g ≤ 2 * (g - 1) := by linarith
  have := mul_le_mul_of_nonneg_left hle hBpos
  linarith

lemma Ymax_le_at_21 {g : ℝ} (hg : 21 / 10 ≤ g) :
    (beta + 2 * sigma61) * g / (g - 1) ≤
      (beta + 2 * sigma61) * (21 / 10) / ((21 / 10 : ℝ) - 1) := by
  have hg1pos : 0 < g - 1 := by linarith
  have h2pos : (0 : ℝ) < (21 / 10 : ℝ) - 1 := by norm_num
  have hBpos : 0 < beta + 2 * sigma61 := by unfold beta sigma61; norm_num
  rw [div_le_div_iff₀ hg1pos h2pos]
  have hcross : g * ((21 / 10 : ℝ) - 1) ≤ (21 / 10 : ℝ) * (g - 1) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcross (le_of_lt hBpos)
  nlinarith

lemma Ymax_le_at_22 {g : ℝ} (hg : 22 / 10 ≤ g) :
    (beta + 2 * sigma61) * g / (g - 1) ≤
      (beta + 2 * sigma61) * (22 / 10) / ((22 / 10 : ℝ) - 1) := by
  have hg1pos : 0 < g - 1 := by linarith
  have h2pos : (0 : ℝ) < (22 / 10 : ℝ) - 1 := by norm_num
  have hBpos : 0 < beta + 2 * sigma61 := by unfold beta sigma61; norm_num
  rw [div_le_div_iff₀ hg1pos h2pos]
  have hcross : g * ((22 / 10 : ℝ) - 1) ≤ (22 / 10 : ℝ) * (g - 1) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcross (le_of_lt hBpos)
  nlinarith

/-- Main numerical margin lemma. -/
lemma mainExp_le_neg {y g z : ℝ}
    (hg0 : 2 - delta ≤ g) (hg1 : g ≤ 2.34)
    (hy0 : 99 / 100 ≤ y)
    (hy1 : y ≤ (beta + 2 * sigma61) * g / (g - 1))
    (hz0 : 0 ≤ z) (hz1 : z ≤ 3 / 20)
    (hz2 : z ≤ max 0 (y - 1) + 1 / 1000000) :
    mainExp y g z ≤ - (7 / 2 : ℝ) * marginEta := by
  have hgpos : 0 < g := by linarith [delta_pos, delta_lt]
  have hg1pos : 0 < g - 1 := by linarith [delta_pos, delta_lt]
  have hcz15 := coefZ_le_15 hg0 hg1
  have htarget : - (7 / 2 : ℝ) * marginEta = -(35 / 1000000 : ℝ) := by
    unfold marginEta; norm_num
  rw [htarget]
  by_cases hy_le : y ≤ 1
  · -- regime y ≤ 1
    unfold mainExp Bmid
    rw [max_eq_left (by linarith : y - 1 ≤ 0)]
    have hc_le : g - 1 - 3 / 2 * Aparam ≤ - (3 / 20 : ℝ) := by
      unfold Aparam; linarith [hg1, delta_pos, delta_lt]
    have hr_ge : (11 / 52 : ℝ) ≤ y / (2 * g) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * g)]
      calc (11 / 52 : ℝ) * (2 * g) = (11 / 26) * g := by ring
        _ ≤ (11 / 26) * 2.34 := by
            apply mul_le_mul_of_nonneg_left hg1 (by norm_num)
        _ = 99 / 100 := by norm_num
        _ ≤ y := hy0
    have hr_nonneg : 0 ≤ y / (2 * g) := by positivity
    have h1 : (g - 1 - 3 / 2 * Aparam) * (y / 2) / g ≤ (- (3 / 20 : ℝ)) * (y / (2 * g)) := by
      have heq : (g - 1 - 3 / 2 * Aparam) * (y / 2) / g =
          (g - 1 - 3 / 2 * Aparam) * (y / (2 * g)) := by
        field_simp [ne_of_gt hgpos]
      rw [heq]
      exact mul_le_mul_of_nonneg_right hc_le hr_nonneg
    have h2 : (- (3 / 20 : ℝ)) * (y / (2 * g)) ≤ (- (3 / 20 : ℝ)) * (11 / 52) := by
      have hr := hr_ge
      have := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 3 / 20)
      linarith
    have hB : Bmid y g ≤ -(3 / 20 : ℝ) * (11 / 52) := by
      unfold Bmid
      have hmax0 : max 0 (y - 1) = 0 := max_eq_left (by linarith : y - 1 ≤ 0)
      rw [hmax0]
      have := mul_le_mul_of_nonneg_right hc_le hr_nonneg
      have hmain := h1
      -- direct combination
      have hB' : 0 + (g - 1 - 3 / 2 * Aparam) * (y / 2) / g ≤
          0 + (- (3 / 20 : ℝ)) * (11 / 52) := by
        linarith
      simpa using hB'
    have hzcoef : z * coefZ g ≤ (3 / 20 : ℝ) * (3 / 20) := by
      by_cases hcg : 0 ≤ coefZ g
      · exact mul_le_mul hz1 hcz15 hcg (by norm_num)
      · have hcgneg : coefZ g ≤ 0 := le_of_not_ge hcg
        have hm := mul_le_mul_of_nonneg_left hcgneg hz0
        rw [mul_zero] at hm
        linarith
    have hBnum : -(3 / 20 : ℝ) * (11 / 52) = -(33 / 1040 : ℝ) := by norm_num
    have hfin : -(33 / 1040 : ℝ) + (3 / 20 : ℝ) * (3 / 20) ≤ -(35 / 1000000 : ℝ) := by norm_num
    linarith
  · -- regime `y > 1`
    have hy_gt1 : 1 < y := lt_of_not_ge hy_le
    have hy_ge_one0 : 1 ≤ y := le_of_lt hy_gt1
    have hY1 : 1 ≤ (beta + 2 * sigma61) * g / (g - 1) := le_trans hy_ge_one0 hy1
    have hYeq := Bmid_at_Y_eq_P0g hgpos hg1pos hY1
    have hslope : 0 ≤ 1 + (g - 1 - 3 / 2 * Aparam) / (2 * g) := by
      have hc_ge : -(1 / 2 + delta) ≤ g - 1 - 3 / 2 * Aparam := by
        have hA := Aparam_le_one
        linarith [hA, hg0, delta_pos]
      -- c/(2g) >= -1/4
      have hdenpos : 0 < 2 * g := by positivity
      have hfrac : -(1 / 4 : ℝ) ≤ (g - 1 - 3 / 2 * Aparam) / (2 * g) := by
        rw [le_div_iff₀ hdenpos]
        have hprod : -(1 / 4 : ℝ) * (2 * g) = - g / 2 := by ring
        rw [hprod]
        -- from hc_ge: c >= -0.50001 and g>=1.99999 gives c >= -g/2
        nlinarith [hc_ge, hg0, delta_pos, delta_lt]
      linarith
    by_cases hcoef_nonpos : coefZ g ≤ 0
    · -- z term nonpositive, use P0g bound
      have hzterm : z * coefZ g ≤ 0 := by
        have hm := mul_le_mul_of_nonneg_left hcoef_nonpos hz0
        rw [mul_zero] at hm
        exact hm
      have hB_lin : Bmid y g = y * (1 + (g - 1 - 3 / 2 * Aparam) / (2 * g)) - 1 := by
        unfold Bmid
        rw [max_eq_right (by linarith : (0 : ℝ) ≤ y - 1)]
        field_simp [ne_of_gt hgpos]
        ring
      have hYlin : Bmid ((beta + 2 * sigma61) * g / (g - 1)) g =
          ((beta + 2 * sigma61) * g / (g - 1)) *
            (1 + (g - 1 - 3 / 2 * Aparam) / (2 * g)) - 1 := by
        unfold Bmid
        rw [max_eq_right (by linarith : (0 : ℝ) ≤ (beta + 2 * sigma61) * g / (g - 1) - 1)]
        field_simp [ne_of_gt hgpos]
        ring
      have hB_leY : Bmid y g ≤ Bmid ((beta + 2 * sigma61) * g / (g - 1)) g := by
        rw [hB_lin, hYlin]
        have hmul := mul_le_mul_of_nonneg_right hy1 hslope
        linarith
      have hP := P0g_le_const_start hg0 hg1
      have hmain : mainExp y g z ≤ -(35 / 1000000 : ℝ) := by
        unfold mainExp
        rw [htarget] at hP
        have hYeq' := hYeq
        rw [← hYeq'] at hP
        linarith
      exact hmain
    · -- coefZ positive
      have hcoef_nonpos' : 0 < coefZ g := lt_of_not_ge hcoef_nonpos
      have hg_gt := coefZ_pos_imp hg0 hg1 hcoef_nonpos'
      have hy_ge_one : 1 ≤ y := le_of_lt hy_gt1
      have hz_le_y : z ≤ y - 1 + 1 / 1000000 := by
        have := hz2
        rw [max_eq_right (by linarith : (0 : ℝ) ≤ y - 1)] at this
        exact this
      -- monotonicity in y of the affine expression
      have hslope2 : 0 ≤ 1 + (g - 1 - 3 / 2 * Aparam) / (2 * g) + coefZ g := by
        have hcpos := le_of_lt hcoef_nonpos'
        linarith [hslope, hcpos]
      have hB_lin : Bmid y g = y * (1 + (g - 1 - 3 / 2 * Aparam) / (2 * g)) - 1 := by
        unfold Bmid
        rw [max_eq_right (by linarith : (0 : ℝ) ≤ y - 1)]
        field_simp [ne_of_gt hgpos]
        ring
      have hmain_le : mainExp y g z ≤
          Bmid y g + (y - 1 + 1 / 1000000) * coefZ g := by
        unfold mainExp
        have hm := mul_le_mul_of_nonneg_right hz_le_y (le_of_lt hcoef_nonpos')
        linarith
      have hYlin : Bmid ((beta + 2 * sigma61) * g / (g - 1)) g =
          ((beta + 2 * sigma61) * g / (g - 1)) *
            (1 + (g - 1 - 3 / 2 * Aparam) / (2 * g)) - 1 := by
        unfold Bmid
        rw [max_eq_right (by linarith : (0 : ℝ) ≤ (beta + 2 * sigma61) * g / (g - 1) - 1)]
        field_simp [ne_of_gt hgpos]
        ring
      have hlin_y : Bmid y g + (y - 1 + 1 / 1000000) * coefZ g ≤
          Bmid ((beta + 2 * sigma61) * g / (g - 1)) g +
            (((beta + 2 * sigma61) * g / (g - 1)) - 1 + 1 / 1000000) * coefZ g := by
        rw [hB_lin, hYlin]
        have hmul1 := mul_le_mul_of_nonneg_right hy1 hslope2
        have hmul2 := mul_le_mul_of_nonneg_right hy1 (le_of_lt hcoef_nonpos')
        nlinarith [hmul1, hmul2]
      have hY_bound : Bmid ((beta + 2 * sigma61) * g / (g - 1)) g +
            (((beta + 2 * sigma61) * g / (g - 1)) - 1 + 1 / 1000000) * coefZ g ≤
          -(35 / 1000000 : ℝ) := by
        rw [hYeq]
        have hBpos : 0 ≤ beta + 2 * sigma61 := by unfold beta sigma61; norm_num
        have hYpos : 0 ≤ (beta + 2 * sigma61) * g / (g - 1) := by positivity
        have hcoef15 := hcz15
        have hkappa : (beta + 2 * sigma61) * g / (g - 1) - 1 ≤
            2 * (beta + 2 * sigma61) - 1 := by
          have := Ymax_le_2B (by linarith [delta_pos, delta_lt, hg0] : 2 ≤ g)
          linarith
        by_cases hg21 : g ≤ 21 / 10
        · -- g ∈ [2.00002, 2.1]
          have hginv : 1 / (g - 1) ≤ 1 - (g - 2) / 2 := by
            rw [div_le_iff₀ hg1pos]
            have heta0 : 0 ≤ g - 2 := by linarith [delta_pos, hg_gt]
            have heta1 : g - 2 ≤ 1 := by linarith
            have hprod : 0 ≤ (g - 2) * (1 - (g - 2)) := mul_nonneg heta0 (by linarith)
            nlinarith
          have hPη := P0g_le_of_inv hginv
          have hPη' : P0g g ≤
              (beta + 2 * sigma61) * (3 / 2 + (1 / 4 + 3 / 4 * delta) * (1 - (g - 2) / 2)) - 1 :=
            hPη
          -- write coefficient shapes
          have hPbase : (beta + 2 * sigma61) * (3 / 2 + (1 / 4 + 3 / 4 * delta) * (1 - (g - 2) / 2)) - 1 =
              ((beta + 2 * sigma61) * (7 / 4 + 3 / 4 * delta) - 1) -
                ((beta + 2 * sigma61) * (1 / 4 + 3 / 4 * delta) / 2) * (g - 2) := by ring
          rw [hPbase] at hPη'
          -- bound (Y-1)*coefZ
          have hcoef_eq : coefZ g = (g - 2 - 2 * delta) / g := by
            unfold coefZ
            rw [max_eq_left (by linarith : (0 : ℝ) ≤ g - 2)]
            unfold Aparam
            field_simp [ne_of_gt hgpos]
            ring
          have hcoef_nonneg : 0 ≤ coefZ g := le_of_lt hcoef_nonpos'
          have hcoef_le_eta : coefZ g ≤ (g - 2) / 2 := by
            rw [hcoef_eq]
            have hnum : g - 2 - 2 * delta ≤ g - 2 := by linarith [delta_pos]
            have h1 : (g - 2 - 2 * delta) / g ≤ (g - 2) / g :=
              div_le_div_of_nonneg_right hnum (le_of_lt hgpos)
            have h2 : (g - 2) / g ≤ (g - 2) / 2 := by
              apply div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith : (2 : ℝ) ≤ g)
            linarith
          have hprod_le : (((beta + 2 * sigma61) * g / (g - 1)) - 1) * coefZ g ≤
              (2 * (beta + 2 * sigma61) - 1) * ((g - 2) / 2) := by
            have hYnn : 0 ≤ (beta + 2 * sigma61) * g / (g - 1) - 1 := by linarith
            exact mul_le_mul hkappa hcoef_le_eta hcoef_nonneg (by unfold beta sigma61; norm_num)
          have hsmall : (1 / 1000000 : ℝ) * coefZ g ≤ (1 / 1000000) * (3 / 20) :=
            mul_le_mul_of_nonneg_left hcoef15 (by norm_num)
          have hconst1 : (beta + 2 * sigma61) * (7 / 4 + 3 / 4 * delta) - 1 ≤
              - (41 / 1000000 : ℝ) := by
            unfold beta sigma61 delta
            norm_num
          have hlin_const : (2 * (beta + 2 * sigma61) - 1) * (1 / 2 : ℝ) ≤
              (beta + 2 * sigma61) * (1 / 4 + 3 / 4 * delta) / 2 := by
            unfold beta sigma61 delta
            norm_num
          have heta_nn : 0 ≤ g - 2 := by linarith [delta_pos, hg_gt]
          have hcoef_eta : (2 * (beta + 2 * sigma61) - 1) * ((g - 2) / 2) ≤
              ((beta + 2 * sigma61) * (1 / 4 + 3 / 4 * delta) / 2) * (g - 2) := by
            have := mul_le_mul_of_nonneg_right hlin_const heta_nn
            linarith
          have hsmallconst : (1 / 1000000 : ℝ) * (3 / 20) = 15 / 100000000 := by norm_num
          linarith
        · have hg21' : 21 / 10 < g := lt_of_not_ge hg21
          by_cases hg22 : g ≤ 22 / 10
          · have hP21 := P0g_le_const_21 (by linarith : (21 / 10 : ℝ) ≤ g)
            have hY21 := Ymax_le_at_21 (by linarith : (21 / 10 : ℝ) ≤ g)
            have hcoef10 := coefZ_le_tenth_of_le (by linarith : (21 / 10 : ℝ) ≤ g) hg22
            have hcoef_nn := le_of_lt hcoef_nonpos'
            have hYnn : 0 ≤ (beta + 2 * sigma61) * g / (g - 1) - 1 := by
              linarith
            have hprod := mul_le_mul (by linarith [hY21] : (beta + 2 * sigma61) * g / (g - 1) - 1 ≤
              (beta + 2 * sigma61) * (21 / 10 : ℝ) / ((21 / 10 : ℝ) - 1) - 1) hcoef10 hcoef_nn
              (by unfold beta sigma61; norm_num)
            have hsmall : (1 / 1000000 : ℝ) * coefZ g ≤ (1 / 1000000) * (3 / 20) :=
              mul_le_mul_of_nonneg_left hcz15 (by norm_num)
            have hnum21 : - (1 / 100 : ℝ) +
                ((beta + 2 * sigma61) * (21 / 10 : ℝ) / ((21 / 10 : ℝ) - 1) - 1) * (1 / 10) +
                (1 / 1000000) * (3 / 20) ≤ -(35 / 1000000 : ℝ) := by
              unfold beta sigma61
              norm_num
            linarith
          · have hg22' : 22 / 10 < g := lt_of_not_ge hg22
            have hP22 := P0g_le_const_22 (by linarith : (22 / 10 : ℝ) ≤ g)
            have hY22 := Ymax_le_at_22 (by linarith : (22 / 10 : ℝ) ≤ g)
            have hcoef_nn := le_of_lt hcoef_nonpos'
            have hprod := mul_le_mul (by linarith [hY22] : (beta + 2 * sigma61) * g / (g - 1) - 1 ≤
              (beta + 2 * sigma61) * (22 / 10 : ℝ) / ((22 / 10 : ℝ) - 1) - 1) hcz15 hcoef_nn
              (by unfold beta sigma61; norm_num)
            have hsmall : (1 / 1000000 : ℝ) * coefZ g ≤ (1 / 1000000) * (3 / 20) :=
              mul_le_mul_of_nonneg_left hcz15 (by norm_num)
            have hnum22 : - (2 / 100 : ℝ) +
                ((beta + 2 * sigma61) * (22 / 10 : ℝ) / ((22 / 10 : ℝ) - 1) - 1) * (3 / 20) +
                (1 / 1000000) * (3 / 20) ≤ -(35 / 1000000 : ℝ) := by
              unfold beta sigma61
              norm_num
            linarith
      linarith

end

end P312III
