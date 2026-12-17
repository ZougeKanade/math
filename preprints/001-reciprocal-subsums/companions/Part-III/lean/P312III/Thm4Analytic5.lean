import P312III.Thm4Analytic4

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

lemma log_choose_lower_refined {x : ℝ} {M l : ℕ}
    (hs : AnalyticSmall x)
    (hMlo : (1 + (1 - delta)) * L x - 4 * Real.log (L x) ≤ Real.log (M : ℝ))
    (hl1 : 1 ≤ l) (hMl : (l : ℝ) + 1 ≤ (M : ℝ) / 2) (hlx : (l : ℝ) ≤ x) :
    (l : ℝ) * ((1 - delta) * L x - 4 * Real.log (L x) - Real.log 2) ≤
      Real.log (Nat.choose M l : ℝ) := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hL1 := hs.L_ge_one
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hleM : (l : ℝ) ≤ (M : ℝ) := by nlinarith [hMl, hlpos]
  have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le hlpos hleM
  have hkle : l ≤ M := by exact_mod_cast hleM
  have hchoose := log_choose_lower (N := M) (k := l) hl1 hkle
  have hleM1 : l ≤ M + 1 := by omega
  have hcast : ((M + 1 - l : ℕ) : ℝ) = (M : ℝ) + 1 - (l : ℝ) := by
    rw [Nat.cast_sub hleM1]
    push_cast
    ring
  have hcast_ge : (M : ℝ) / 2 ≤ ((M + 1 - l : ℕ) : ℝ) := by
    rw [hcast]
    linarith [hMl]
  have hcast_pos : (0 : ℝ) < ((M + 1 - l : ℕ) : ℝ) := by
    have : (0 : ℝ) < (M : ℝ) / 2 := by positivity
    linarith
  have hlogcast_ge : Real.log ((M : ℝ) / 2) ≤ Real.log ((M + 1 - l : ℕ) : ℝ) := by
    apply Real.log_le_log (by positivity) hcast_ge
  have hloghalf : Real.log ((M : ℝ) / 2) = Real.log (M : ℝ) - Real.log 2 := by
    rw [Real.log_div (ne_of_gt hMpos) (by norm_num : (2 : ℝ) ≠ 0)]
  have hlogcast : (1 + (1 - delta)) * L x - 4 * Real.log (L x) - Real.log 2 ≤
      Real.log ((M + 1 - l : ℕ) : ℝ) := by
    linarith [hlogcast_ge, hloghalf, hMlo]
  have hlogle : Real.log (l : ℝ) ≤ L x := by
    have := Real.log_le_log hlpos hlx
    simpa [L] using this
  have hmul1 : (l : ℝ) * ((1 + (1 - delta)) * L x - 4 * Real.log (L x) - Real.log 2) ≤
      (l : ℝ) * Real.log ((M + 1 - l : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hlogcast (le_of_lt hlpos)
  have hmul2 : (l : ℝ) * Real.log (l : ℝ) ≤ (l : ℝ) * L x :=
    mul_le_mul_of_nonneg_left hlogle (le_of_lt hlpos)
  have htarget_eq : (l : ℝ) * ((1 + (1 - delta)) * L x - 4 * Real.log (L x) - Real.log 2) -
      (l : ℝ) * L x = (l : ℝ) * ((1 - delta) * L x - 4 * Real.log (L x) - Real.log 2) := by
    ring
  linarith

end

end P312III
