import P312III.Thm4Setup5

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

lemma two_jR_le_front {x : ℝ} {p0 l r : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ))
    (hγlo : 2 - delta ≤ gammaOf x p0) (hγhi : gammaOf x p0 ≤ 2.34)
    (hl1 : 1 ≤ l)
    (hl_n : (l : ℝ) ≤ (beta + sigma61) * (nSample x p0 : ℝ))
    (hr0 : rStart p0 (Bbox x p0) ≤ r)
    (hrR : r ≤ rEnd x p0 l) :
    2 * jR p0 r ≤ frontSize x l := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hR4 : 4 ≤ rEnd x p0 l :=
    le_trans (le_trans (rStart_ge_four hs hp0) hr0) hrR
  have hr0R : rStart p0 (Bbox x p0) ≤ rEnd x p0 l := le_trans hr0 hrR
  have hy_low : 99 / 100 ≤ (l : ℝ) * gammaOf x p0 * L x / x :=
    sample_y_ge hs hp0 hγlo hγhi hl_n hr0R
  have hyb := sample_y_le_max hs hp0 hγlo hγhi hl_n
  have hz := z_le_kappa hs hp0 hγhi hl_n hR4 hrR
  have hγpos : 0 < gammaOf x p0 := by
    have h := hγlo; unfold delta at h; norm_num at h; linarith
  have hγ1 : 1 ≤ gammaOf x p0 := by
    have h := hγlo; unfold delta at h; norm_num at h; linarith
  have hγLpos : 0 < gammaOf x p0 * L x := mul_pos hγpos hLpos
  have hL_le_x : L x ≤ (4 / 1000000000 : ℝ) * x := by
    have h := L_div_x_le hs
    have hm := mul_le_mul_of_nonneg_right h (le_of_lt hx0)
    have heq : (L x / x) * x = L x := by field_simp [ne_of_gt hx0]
    rwa [heq] at hm
  have hγL_le_x : gammaOf x p0 * L x / x ≤
      2.34 * ((4 / 1000000000 : ℝ)) := by
    rw [div_le_iff₀ hx0]
    have hγL_le : gammaOf x p0 * L x ≤ 2.34 * L x :=
      mul_le_mul_of_nonneg_right hγhi (le_of_lt hLpos)
    have hmul : 2.34 * L x ≤ 2.34 * ((4 / 1000000000 : ℝ) * x) :=
      mul_le_mul_of_nonneg_left hL_le_x (by norm_num)
    nlinarith
  -- jR upper
  have hjb := jR_bounds (r := r) hs hp0 hγlo
  let z : ℝ := (r : ℝ) * Real.log 2 / x
  have hz_mul : z * x = (r : ℝ) * Real.log 2 := by
    dsimp [z]
    field_simp [ne_of_gt hx0]
  have hja : (jR p0 r : ℝ) ≤ 2 * z * x / (gammaOf x p0 * L x) + 2 := by
    have h := hjb.2
    have hEq : 2 * (r : ℝ) * Real.log 2 / (gammaOf x p0 * L x) =
        2 * z * x / (gammaOf x p0 * L x) := by
      have h1 : 2 * (r : ℝ) * Real.log 2 = 2 * (z * x) := by
        rw [hz_mul]
        ring
      rw [h1]
      ring
    simpa [hEq] using h
  have h2j_le : 2 * (jR p0 r : ℝ) ≤ 4 * z * x / (gammaOf x p0 * L x) + 4 := by
    have hmul := mul_le_mul_of_nonneg_left hja (by norm_num : (0 : ℝ) ≤ 2)
    have hEq : 2 * (2 * z * x / (gammaOf x p0 * L x) + 2) =
        4 * z * x / (gammaOf x p0 * L x) + 4 := by ring
    linarith [hmul, hEq]
  -- sufficient bound by y/2 - correction
  have hbound : 4 * z + 4 * (gammaOf x p0 * L x) / x ≤
      (l : ℝ) * gammaOf x p0 * L x / x / 2 := by
    have hcorr : 4 * (gammaOf x p0 * L x) / x ≤ 4 * 2.34 * (4 / 1000000000) := by
      have hEq : 4 * (gammaOf x p0 * L x) / x = 4 * (gammaOf x p0 * L x / x) := by ring
      rw [hEq]
      have := mul_le_mul_of_nonneg_left hγL_le_x (by norm_num : (0 : ℝ) ≤ 4)
      linarith
    by_cases hy1 : (l : ℝ) * gammaOf x p0 * L x / x ≤ 1
    · have hznn : z ≤ 1 / 100000000 := by
        have hz' : z ≤ (l : ℝ) * gammaOf x p0 * L x / x - 1 + 1 / 100000000 := by
          dsimp [z]; exact hz
        linarith
      have h4z : 4 * z ≤ 4 / 100000000 := by linarith
      linarith [h4z, hcorr, hy_low]
    · have hy_ge1 : 1 ≤ (l : ℝ) * gammaOf x p0 * L x / x := le_of_lt (lt_of_not_ge hy1)
      have hz' : z ≤ (l : ℝ) * gammaOf x p0 * L x / x - 1 + 1 / 100000000 := by
        dsimp [z]; exact hz
      have hrat : (7 / 2 : ℝ) * ((beta + 2 * sigma61) * (2 + 2 * delta)) +
          4 / 100000000 + 4 * 2.34 * (4 / 1000000000) ≤ 4 := by
        unfold beta sigma61 delta
        norm_num
      have hyb2 : (l : ℝ) * gammaOf x p0 * L x / x ≤
          (beta + 2 * sigma61) * (2 + 2 * delta) := hyb
      nlinarith [hz', hcorr, hrat, hyb2]
  have hposX : (0 : ℝ) < x / (gammaOf x p0 * L x) := by positivity
  have hmul : 4 * z * x / (gammaOf x p0 * L x) + 4 ≤ (l : ℝ) / 2 := by
    have hb := mul_le_mul_of_nonneg_right hbound (le_of_lt hposX)
    have hEq1 : (4 * z + 4 * (gammaOf x p0 * L x) / x) *
        (x / (gammaOf x p0 * L x)) = 4 * z * x / (gammaOf x p0 * L x) + 4 := by
      field_simp [ne_of_gt hx0, ne_of_gt hγLpos]
    have hEq2 : ((l : ℝ) * gammaOf x p0 * L x / x / 2) *
        (x / (gammaOf x p0 * L x)) = (l : ℝ) / 2 := by
      field_simp [ne_of_gt hx0, ne_of_gt hγLpos]
    linarith [hb, hEq1, hEq2]
  have h2j_real : 2 * (jR p0 r : ℝ) ≤ (l : ℝ) / 2 := le_trans h2j_le hmul
  have hfront_half : (l : ℝ) / 2 ≤ (frontSize x l : ℝ) :=
    frontSize_ge_half hLpos hl1
  have hreal : (2 * jR p0 r : ℝ) ≤ (frontSize x l : ℝ) := by
    have hcast : (2 * jR p0 r : ℝ) = 2 * (jR p0 r : ℝ) := by push_cast; ring
    rw [hcast]
    linarith
  exact_mod_cast hreal

end

end P312III
