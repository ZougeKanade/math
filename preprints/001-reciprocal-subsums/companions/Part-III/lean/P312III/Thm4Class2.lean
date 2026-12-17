import P312III.Thm4Class
import P312III.Thm4Setup2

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

/-- The logarithm of `H_p + 1` varies by at most `5` over a dyadic class. -/
lemma logH_spread_F {x : ℝ} {F : Finset ℕ} {p0 : ℕ} (hs : AnalyticSmall x)
    (hFp : ∀ p ∈ F, p.Prime) (hp0F : p0 ∈ F)
    (hmin : ∀ p ∈ F, p0 ≤ p) (hlt : ∀ p ∈ F, p < 2 * p0)
    (hp0dom : x ^ (2 - delta) ≤ (p0 : ℝ)) :
    ∀ p ∈ F, |Real.log ((H x p + 1 : ℕ) : ℝ) -
      Real.log ((H x p0 + 1 : ℕ) : ℝ)| ≤ 5 := by
  intro p hpF
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hLbig := hs.hL_big
  have hL1 := hs.L_ge_one
  have hp0posR : (0 : ℝ) < (p0 : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hp0dom
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have hle : (p0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmin p hpF
    linarith
  have hp_ge : 100 * x * L x ≤ (p : ℝ) := by
    have h1 : 100 * x * L x ≤ x ^ (2 - delta) := hs.hp0_dom
    have h2 : x ^ (2 - delta) ≤ (p0 : ℝ) := hp0dom
    have h3 : (p0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmin p hpF
    linarith
  have hHp_ub : ((H x p + 1 : ℕ) : ℝ) ≤ 2 * (p : ℝ) / (3 * x * L x) := by
    have hH := H_le_aux hx0 hLpos p
    have hdenpos : (0 : ℝ) < 3 * x * L x := by positivity
    have hfracge1 : (1 : ℝ) ≤ (p : ℝ) / (3 * x * L x) := by
      rw [le_div_iff₀ hdenpos]
      have hxLpos : 0 < x * L x := mul_pos hx0 hLpos
      nlinarith [hp_ge, hxLpos]
    have hcast : ((H x p + 1 : ℕ) : ℝ) = (H x p : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have h1 : (p : ℝ) / (3 * x * L x) + 1 ≤ 2 * ((p : ℝ) / (3 * x * L x)) := by
      linarith
    have h2 : 2 * ((p : ℝ) / (3 * x * L x)) = 2 * (p : ℝ) / (3 * x * L x) := by ring
    linarith [hH, h1, h2]
  have hHp0_lb : (p0 : ℝ) / (4 * x * L x) < ((H x p0 + 1 : ℕ) : ℝ) := by
    have h := H_add_one_gt_aux hx0 hL1 p0
    have hcast : ((H x p0 + 1 : ℕ) : ℝ) = (H x p0 : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    exact h
  have hlogHp_le : Real.log ((H x p + 1 : ℕ) : ℝ) ≤
      Real.log (2 * (p : ℝ) / (3 * x * L x)) :=
    Real.log_le_log (by positivity) hHp_ub
  have hlogHp0_ge : Real.log ((p0 : ℝ) / (4 * x * L x)) ≤
      Real.log ((H x p0 + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (le_of_lt hHp0_lb)
  have hratio : Real.log (2 * (p : ℝ) / (3 * x * L x)) -
      Real.log ((p0 : ℝ) / (4 * x * L x)) = Real.log (8 * (p : ℝ) / (3 * (p0 : ℝ))) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp [ne_of_gt hx0, ne_of_gt hLpos, ne_of_gt hp0posR]
    ring
  have hratio_le : Real.log (8 * (p : ℝ) / (3 * (p0 : ℝ))) ≤ 5 := by
    have hposr : (0 : ℝ) < 8 * (p : ℝ) / (3 * (p0 : ℝ)) := by positivity
    have hlt6 : 8 * (p : ℝ) / (3 * (p0 : ℝ)) ≤ 6 := by
      rw [div_le_iff₀ (by positivity)]
      have hple : (p : ℝ) ≤ 2 * (p0 : ℝ) := by
        exact_mod_cast le_of_lt (hlt p hpF)
      nlinarith [hp0posR, hple]
    have hlog6 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
      linarith
    exact le_trans (Real.log_le_log hposr hlt6) hlog6
  have hmono : Real.log ((H x p0 + 1 : ℕ) : ℝ) ≤ Real.log ((H x p + 1 : ℕ) : ℝ) := by
    apply Real.log_le_log (by positivity)
    apply Nat.cast_le.mpr
    have hm := H_mono hx0 hLpos (hmin p hpF)
    omega
  have hdiff_le : Real.log ((H x p + 1 : ℕ) : ℝ) - Real.log ((H x p0 + 1 : ℕ) : ℝ) ≤ 5 := by
    linarith [hlogHp_le, hlogHp0_ge, hratio, hratio_le]
  rw [abs_of_nonneg (by linarith)]
  exact hdiff_le

lemma x_rpow_ge_log_terms {x : ℝ} (hs : AnalyticSmall x) :
    8 * x * (L x) ^ 3 ≤ x ^ (2 - delta) ∧
      4 * (L x) ^ 4 ≤ x ^ (2 - delta) := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hLbig := hs.hL_big
  have hXpos : (0 : ℝ) < x ^ (2 - delta) := Real.rpow_pos_of_pos hx0 _
  have hlogX : Real.log (x ^ (2 - delta)) = (2 - delta) * L x := log_rpow_x_eq hx0
  have hlogL := hs.logL_le
  have hlog8 : Real.log (8 : ℝ) ≤ 7 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
    linarith
  have hlog4 : Real.log (4 : ℝ) ≤ 7 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  constructor
  · have hpos : (0 : ℝ) < 8 * x * (L x) ^ 3 := by positivity
    have hlog_le : Real.log (8 * x * (L x) ^ 3) ≤ Real.log (x ^ (2 - delta)) := by
      rw [hlogX]
      have hlog_eq : Real.log (8 * x * (L x) ^ 3) =
          Real.log 8 + L x + 3 * Real.log (L x) := by
        have hLne : (L x) ≠ 0 := ne_of_gt hLpos
        have hpow_ne : (L x) ^ 3 ≠ 0 := by positivity
        rw [show 8 * x * (L x) ^ 3 = 8 * (x * (L x) ^ 3) by ring]
        rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (by positivity)]
        rw [Real.log_mul (ne_of_gt hx0) hpow_ne]
        rw [Real.log_pow]
        push_cast
        rw [show Real.log x = L x from rfl]
        ring
      rw [hlog_eq]
      have h7le : (7 : ℝ) ≤ (7 / 1000000000) * L x := by
        have h := mul_le_mul_of_nonneg_left hLbig (by norm_num : (0 : ℝ) ≤ 7 / 1000000000)
        linarith
      unfold delta
      nlinarith [hlog8, hlogL, hLbig, h7le]
    exact (Real.log_le_log_iff hpos hXpos).mp hlog_le
  · have hpos : (0 : ℝ) < 4 * (L x) ^ 4 := by positivity
    have hlog_le : Real.log (4 * (L x) ^ 4) ≤ Real.log (x ^ (2 - delta)) := by
      rw [hlogX]
      have hlog_eq : Real.log (4 * (L x) ^ 4) = Real.log 4 + 4 * Real.log (L x) := by
        have hpow_ne : (L x) ^ 4 ≠ 0 := by positivity
        rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hpow_ne]
        rw [Real.log_pow]
        push_cast
        ring
      rw [hlog_eq]
      have h7le : (7 : ℝ) ≤ (7 / 1000000000) * L x := by
        have h := mul_le_mul_of_nonneg_left hLbig (by norm_num : (0 : ℝ) ≤ 7 / 1000000000)
        linarith
      unfold delta
      nlinarith [hlog4, hlogL, hLbig, h7le]
    exact (Real.log_le_log_iff hpos hXpos).mp hlog_le

lemma nSample_le_b0 {x : ℝ} {p0 : ℕ} (hs : AnalyticSmall x)
    (hp0dom : x ^ (2 - delta) ≤ (p0 : ℝ)) : nSample x p0 ≤ b0 x := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hLbig := hs.hL_big
  have hp0pos : (0 : ℝ) < (p0 : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hp0dom
  have hlogH := log_H_add_one_bounds hs hp0dom
  have hlogp0 : (2 - delta) * L x ≤ Real.log (p0 : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hp0dom
    rwa [log_rpow_x_eq hx0] at h
  have hlogLsmall : Real.log (L x) + 3 ≤ (1 / 2 - delta) * L x := by
    have h3le : (3 : ℝ) ≤ 3 * L x / 1000000000 := by
      have : (3 : ℝ) ≤ 3 * (L x / 1000000000) := by
        have h := mul_le_mul_of_nonneg_left hLbig (by norm_num : (0 : ℝ) ≤ 3 / 1000000000)
        norm_num at h ⊢
        linarith
      linarith
    have hlogl := hs.logL_le
    unfold delta
    nlinarith [hlogl, h3le, hLbig]
  have hlogH_lb : (1 / 2 : ℝ) * L x ≤ Real.log ((H x p0 + 1 : ℕ) : ℝ) := by
    have h := hlogH.1
    nlinarith [h, hlogp0, hlogLsmall]
  have hlogH_pos : 0 < Real.log ((H x p0 + 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) < (1 / 2 : ℝ) * L x := by linarith
    linarith
  have harg_nonneg : 0 ≤ x / Real.log ((H x p0 + 1 : ℕ) : ℝ) :=
    div_nonneg (le_of_lt hx0) (le_of_lt hlogH_pos)
  have hceil := Nat.ceil_lt_add_one harg_nonneg
  have hxlog_le : x / Real.log ((H x p0 + 1 : ℕ) : ℝ) ≤ 2 * x / L x := by
    rw [div_le_div_iff₀ hlogH_pos hLpos]
    nlinarith [hlogH_lb, hx0]
  have hns_lt : (nSample x p0 : ℝ) < 2 * x / L x + 5 := by
    unfold nSample
    have hcast : ((Nat.ceil (x / Real.log ((H x p0 + 1 : ℕ) : ℝ)) + 4 : ℕ) : ℝ) =
        (Nat.ceil (x / Real.log ((H x p0 + 1 : ℕ) : ℝ)) : ℝ) + 4 := by
      push_cast; ring
    rw [hcast]
    linarith [hceil, hxlog_le]
  have hb0_ge : 3 * x / L x ≤ (b0 x : ℝ) := by
    unfold b0
    exact Nat.le_ceil (3 * x / L x)
  have hxL_ge5 : (5 : ℝ) ≤ x / L x := by
    have hq := hs.x_ge_L_sq_div
    rw [le_div_iff₀ hLpos]
    nlinarith [hq, hLbig]
  have hfrac_le : 2 * x / L x + 5 ≤ 3 * x / L x := by
    have h5L : 5 * L x ≤ x := (le_div_iff₀ hLpos).mp hxL_ge5
    have hnum : 2 * x + 5 * L x ≤ 3 * x := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hLpos)
    have heq : (2 * x + 5 * L x) / L x = 2 * x / L x + 5 := by
      field_simp [ne_of_gt hLpos]
    rw [heq] at hdiv
    exact hdiv
  have hfin : (nSample x p0 : ℝ) ≤ (b0 x : ℝ) := by linarith
  exact_mod_cast hfin

lemma half_card_of_l {x : ℝ} {F : Finset ℕ} {p0 l : ℕ}
    (hs : AnalyticSmall x) (hp0dom : x ^ (2 - delta) ≤ (p0 : ℝ))
    (hγhi : gammaOf x p0 ≤ 2.34)
    (hMlo : (1 + (1 - delta)) * L x - 4 * Real.log (L x) ≤ Real.log (F.card : ℝ))
    (hl_n : (l : ℝ) ≤ (beta + sigma61) * (nSample x p0 : ℝ)) :
    (l : ℝ) + 1 ≤ (F.card : ℝ) / 2 := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hLbig := hs.hL_big
  have hRpos : 0 < (1 + (1 - delta)) * L x - 4 * Real.log (L x) := by
    have hlogL := hs.logL_le
    have hd1 : (0 : ℝ) ≤ 1 - delta := by
      have := delta_pos
      unfold delta
      norm_num
    have h1 : L x ≤ (1 + (1 - delta)) * L x := by
      have hnn : 0 ≤ (1 - delta) * L x := mul_nonneg hd1 (le_of_lt hLpos)
      have hrew : (1 + (1 - delta)) * L x = L x + (1 - delta) * L x := by ring
      rw [hrew]
      linarith
    have h2 : 4 * Real.log (L x) ≤ 4 * (L x / 1000000000) := by linarith
    have h3 : 4 * (L x / 1000000000) ≤ L x / 2 := by linarith
    linarith
  have hlogpos : 0 < Real.log (F.card : ℝ) := lt_of_lt_of_le hRpos hMlo
  have hFpos : (0 : ℝ) < (F.card : ℝ) := by
    by_contra hnot
    have hle0 : (F.card : ℝ) ≤ 0 := le_of_not_gt hnot
    have hnn : 0 ≤ (F.card : ℝ) := Nat.cast_nonneg _
    have h0 : (F.card : ℝ) = 0 := le_antisymm hle0 hnn
    rw [h0] at hlogpos
    simp at hlogpos
  have hFge := Real.exp_le_exp.mpr hMlo
  rw [Real.exp_log hFpos] at hFge
  have hexp_eq : Real.exp ((1 + (1 - delta)) * L x - 4 * Real.log (L x)) =
      x ^ (2 - delta) / (L x) ^ 4 := by
    have hE : (1 + (1 - delta)) * L x = (2 - delta) * L x := by ring
    have h4 : (4 : ℝ) * Real.log (L x) = (4 : ℕ) * Real.log (L x) := by
      push_cast; ring
    rw [hE, Real.exp_sub, h4, Real.exp_nat_mul, Real.exp_log hLpos,
      ← log_rpow_x_eq hx0, Real.exp_log (Real.rpow_pos_of_pos hx0 _)]
  rw [hexp_eq] at hFge
  have hlogterms := x_rpow_ge_log_terms hs
  have hXge : 4 * x / L x + 2 ≤ x ^ (2 - delta) / (L x) ^ 4 := by
    have hL4pos : (0 : ℝ) < (L x) ^ 4 := by positivity
    rw [le_div_iff₀ hL4pos]
    have heq : (4 * x / L x + 2) * (L x) ^ 4 = 4 * x * (L x) ^ 3 + 2 * (L x) ^ 4 := by
      field_simp [ne_of_gt hLpos]
    rw [heq]
    have h1 := hlogterms.1
    have h2 := hlogterms.2
    linarith
  have hFbig : 4 * x / L x + 2 ≤ (F.card : ℝ) := le_trans hXge hFge
  have hns := nSample_le_two hs hp0dom hγhi
  have hbeta : beta + sigma61 ≤ 1 := by unfold beta sigma61; norm_num
  have hbs_nn : (0 : ℝ) ≤ beta + sigma61 := by unfold beta sigma61; norm_num
  have hl_bd : (l : ℝ) + 1 ≤ 2 * x / L x + 1 := by
    have h1 : (l : ℝ) ≤ (beta + sigma61) * (2 * x / L x) :=
      le_trans hl_n (mul_le_mul_of_nonneg_left hns hbs_nn)
    have h2 : (beta + sigma61) * (2 * x / L x) ≤ 1 * (2 * x / L x) :=
      mul_le_mul_of_nonneg_right hbeta (by positivity)
    linarith
  have hhalf : (4 * x / L x + 2) / 2 ≤ (F.card : ℝ) / 2 :=
    div_le_div_of_nonneg_right hFbig (by norm_num)
  have hhalf_eq : (4 * x / L x + 2) / 2 = 2 * x / L x + 1 := by
    field_simp [ne_of_gt hLpos]
    ring
  linarith [hhalf, hhalf_eq, hl_bd]

end

end P312III
