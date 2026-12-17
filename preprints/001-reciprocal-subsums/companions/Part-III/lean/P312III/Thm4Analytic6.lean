import P312III.Thm4Analytic5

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

lemma sExp_le_four {g : ℝ} (hg0 : 2 - delta ≤ g) (hg1 : g ≤ 2.34) :
    sExp g ≤ 4 := by
  unfold sExp
  apply max_le
  · unfold epsStar; linarith
  · unfold epsStar; linarith

lemma deltaL_pos {x : ℝ} (hs : AnalyticSmall x) : 0 < deltaL x := by
  unfold deltaL
  have h := hs.L_pos
  positivity

lemma main_combine_identity {y C z γ x : ℝ} (hγpos : 0 < γ)
    (hglo : 2 - delta ≤ γ) (hghi : γ ≤ 2.34) :
    (max 0 (y - 1) - z) * x + 4 * z * (1 + (1 - delta)) * x / γ +
        (C - 4 * z) * (γ - 1 + (1 - delta) / 2 + epsStar) * x / γ +
        2 * z * x * sExp γ / γ - 4 * z * x / γ - (1 - delta) * y * x / γ =
      mainExp y γ z * x + (y * epsStar / (2 * γ)) * x +
        (4 * epsStar * z / γ) * x +
        ((C - y / 2) * (γ - 1 + (1 - delta) / 2 + epsStar) / γ) * x := by
  unfold mainExp Bmid coefZ Aparam
  by_cases h2 : γ ≤ 2
  · have hs : sExp γ = 2 * γ - 2 + 4 * epsStar := by
      unfold sExp
      rw [max_eq_right (by linarith [h2])]
    have hmax : max (γ - 2) 0 = 0 := max_eq_right (by linarith [h2])
    rw [hs, hmax]
    field_simp [ne_of_gt hγpos]
    ring
  · have h2lt : 2 < γ := lt_of_not_ge h2
    have hs : sExp γ = 3 * γ - 4 + 4 * epsStar := by
      unfold sExp
      rw [max_eq_left (by linarith [h2lt])]
    have hmax : max (γ - 2) 0 = γ - 2 := max_eq_left (by linarith [h2lt])
    rw [hs, hmax]
    field_simp [ne_of_gt hγpos]
    ring

lemma y_le_two_of_hyp {y γ : ℝ} (hglo : 2 - delta ≤ γ) (hghi : γ ≤ 2.34)
    (hγpos : 0 < γ) (hy : y ≤ (beta + 2 * sigma61) * γ / (γ - 1)) : y ≤ 2 := by
  have hγ1pos : 0 < γ - 1 := by linarith [delta_pos, delta_lt]
  have hfrac : γ / (γ - 1) ≤ 2 + 2 * delta := by
    have hinv := inv_g_sub_one_le_1_2delta hglo
    have heq : γ / (γ - 1) = 1 + 1 / (γ - 1) := by
      field_simp [ne_of_gt hγ1pos]
      ring
    rw [heq]
    linarith
  have hBpos : 0 ≤ beta + 2 * sigma61 := by unfold beta sigma61; norm_num
  have h1 : (beta + 2 * sigma61) * γ / (γ - 1) ≤ (beta + 2 * sigma61) * (2 + 2 * delta) := by
    have heq : (beta + 2 * sigma61) * γ / (γ - 1) =
        (beta + 2 * sigma61) * (γ / (γ - 1)) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hfrac hBpos
  have h2 : (beta + 2 * sigma61) * (2 + 2 * delta) ≤ 2 := by
    unfold beta sigma61 delta
    norm_num
  linarith

end

end P312III
