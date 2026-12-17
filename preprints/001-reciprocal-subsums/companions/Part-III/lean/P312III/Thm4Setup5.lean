import P312III.Thm4Setup4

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

lemma z_le_3_20 {x : ℝ} {p0 l r : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ))
    (hγlo : 2 - delta ≤ gammaOf x p0) (hγhi : gammaOf x p0 ≤ 2.34)
    (hl_n : (l : ℝ) ≤ (beta + sigma61) * (nSample x p0 : ℝ))
    (hR4 : 4 ≤ rEnd x p0 l) (hrR : r ≤ rEnd x p0 l) :
    (r : ℝ) * Real.log 2 / x ≤ 3 / 20 := by
  have hz := z_le_kappa hs hp0 hγhi hl_n hR4 hrR
  have hyb := sample_y_le_max hs hp0 hγlo hγhi hl_n
  have hrat : (beta + 2 * sigma61) * (2 + 2 * delta) - 1 + 1 / 100000000 ≤ 3 / 20 := by
    unfold beta sigma61 delta
    norm_num
  linarith

lemma C_sub_4z_ge_real {y C z : ℝ}
    (hy_low : 99 / 100 ≤ y)
    (hz_le : z ≤ y - 1 + 1 / 100000000)
    (hymax : y ≤ (beta + 2 * sigma61) * (2 + 2 * delta))
    (hCge : y / 2 ≤ C) :
    1 / 10000 ≤ C - 4 * z := by
  by_cases hy1 : y ≤ 1
  · have hznn : z ≤ 1 / 100000000 := by linarith
    have hCn : C ≥ 99 / 200 := by linarith
    nlinarith [hznn, hCn]
  · have hy_ge1 : 1 ≤ y := le_of_lt (lt_of_not_ge hy1)
    have hrat : 4 - (7 / 2 : ℝ) * ((beta + 2 * sigma61) * (2 + 2 * delta)) -
        4 / 100000000 ≥ 1 / 10000 := by
      unfold beta sigma61 delta
      norm_num
    have hCz : C - 4 * z ≥ y / 2 - 4 * (y - 1 + 1 / 100000000) := by
      have : 4 * z ≤ 4 * (y - 1 + 1 / 100000000) := by linarith
      linarith
    nlinarith [hCz, hymax, hrat]

end

end P312III
