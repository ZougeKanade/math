module

public import P312II.TailCount

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

/-- Number of dyadic weight bands, measured from the threshold `1 / g`. -/
def tailK (g : ℝ) : ℕ := Nat.ceil (Real.log g / Real.log 2)

/-- The sampling threshold `T` used in (2.8). -/
def tailT (g W α : ℝ) : ℕ := Nat.ceil (512 * g * max W (1 / α))

lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma tailK_pos {g : ℝ} (hg : 1 < g) : 0 < tailK g := by
  apply Nat.ceil_pos.mpr
  have hl : 0 < Real.log g := Real.log_pos hg
  positivity

lemma le_pow_two_tailK {g : ℝ} (hg : 0 < g) : g ≤ (2 : ℝ) ^ tailK g := by
  have hl2 : 0 < Real.log 2 := log_two_pos'
  let K : ℝ := tailK g
  have hK : Real.log g / Real.log 2 ≤ K := by dsimp [K]; exact Nat.le_ceil _
  have hmul := mul_le_mul_of_nonneg_right hK hl2.le
  rw [div_mul_cancel₀ _ (ne_of_gt hl2)] at hmul
  have hexp := Real.exp_le_exp.mpr hmul
  rw [Real.exp_log hg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
  exact hexp

lemma pow_two_tailK_sub_one_lt {g : ℝ} (hg : 1 < g) :
    (2 : ℝ) ^ (tailK g - 1) < g := by
  have hl2 : 0 < Real.log 2 := log_two_pos'
  have hKpos : 0 < tailK g := tailK_pos hg
  let t : ℝ := Real.log g / Real.log 2
  have ht0 : 0 ≤ t := by dsimp [t]; exact div_nonneg (Real.log_pos hg).le hl2.le
  have hceil : (tailK g : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0
  have hsub : ((tailK g - 1 : ℕ) : ℝ) < t := by
    rw [Nat.cast_sub hKpos]
    norm_num
    dsimp [t] at hceil
    linarith [hceil]
  have hmul := mul_lt_mul_of_pos_right hsub hl2
  rw [div_mul_cancel₀ _ (ne_of_gt hl2)] at hmul
  have hexp := Real.exp_lt_exp.mpr hmul
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (by linarith)] at hexp
  exact hexp

lemma tailK_le_two_mul_log {g : ℝ} (hg : 1 ≤ g) (hL : 2 ≤ Real.log g) :
    (tailK g : ℝ) ≤ 2 * Real.log g := by
  have hl2 : (69 / 100 : ℝ) < Real.log 2 := log_two_bounds.2
  have ht0 : 0 ≤ Real.log g / Real.log 2 := div_nonneg (by linarith [hg]) (by linarith)
  have hceil : (tailK g : ℝ) < Real.log g / Real.log 2 + 1 := Nat.ceil_lt_add_one ht0
  have h1 : Real.log g / Real.log 2 ≤ Real.log g / (69 / 100 : ℝ) := by
    have hpos : 0 < (69 / 100 : ℝ) := by norm_num
    exact div_le_div_of_nonneg_left (by linarith) hpos (by linarith)
  have h2 : Real.log g / (69 / 100 : ℝ) = (100 / 69) * Real.log g := by
    field_simp
  have h3 : Real.log g / Real.log 2 + 1 ≤ 2 * Real.log g := by
    nlinarith [h1, h2, hL, hceil]
  linarith

lemma tailT_props {g W α : ℝ} (hg : 1 ≤ g) (hW0 : 0 ≤ W) (hWg : W ≤ g)
    (hα0 : 0 < α) (hαinv : 1 / α ≤ g) :
    W ≤ (tailT g W α : ℝ) / (128 * g) ∧
      4 / α ≤ (tailT g W α : ℝ) / (128 * g) ∧
      (tailT g W α : ℝ) / (128 * g) ≤ 5 * g := by
  have hgpos : 0 < g := by linarith
  have hdenpos : 0 < 128 * g := by positivity
  have hleT : 512 * g * max W (1 / α) ≤ (tailT g W α : ℝ) := Nat.le_ceil _
  have hmaxW : W ≤ max W (1 / α) := le_max_left _ _
  have hmaxI : 1 / α ≤ max W (1 / α) := le_max_right _ _
  have hmulW := mul_le_mul_of_nonneg_left hmaxW (by positivity : 0 ≤ 512 * g)
  have hWleft : 512 * g * W ≤ (tailT g W α : ℝ) := le_trans hmulW hleT
  have hmulI := mul_le_mul_of_nonneg_left hmaxI (by positivity : 0 ≤ 512 * g)
  have hIleft : 512 * g * (1 / α) ≤ (tailT g W α : ℝ) := le_trans hmulI hleT
  constructor
  · rw [le_div_iff₀ hdenpos]
    nlinarith [hWleft, hW0, hgpos]
  constructor
  · rw [le_div_iff₀ hdenpos]
    field_simp [ne_of_gt hα0] at hIleft ⊢
    nlinarith [hIleft, hgpos]
  · have hltT : (tailT g W α : ℝ) < 512 * g * max W (1 / α) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hmaxle : max W (1 / α) ≤ g := max_le hWg hαinv
    have hmulmax : g * max W (1 / α) ≤ g * g := mul_le_mul_of_nonneg_left hmaxle hgpos.le
    have hTsq : (tailT g W α : ℝ) < 512 * g ^ 2 + 1 := by nlinarith
    rw [div_le_iff₀ hdenpos]
    have hg2 : 1 ≤ g ^ 2 := by nlinarith [hg, hgpos]
    nlinarith [hTsq, hg2, hgpos]

lemma tailT_le_xsq {x y W α : ℝ} (hx : 1000 ≤ x) (hLX : 1000 ≤ Real.log x)
    (hyL : (Real.log x) ^ 2 ≤ y) (hyS : y ≤ Real.sqrt x)
    (hWg : W ≤ x / y) (hα0 : 0 < α) (hαinv : 1 / α ≤ x / y) :
    (tailT (x / y) W α : ℝ) ≤ x ^ 2 := by
  have hxpos : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := by linarith
  have hypos : 0 < y := lt_of_lt_of_le (pow_pos hlogpos 2) hyL
  let g : ℝ := x / y
  have hgpos : 0 < g := by dsimp [g]; positivity
  have hylog : y ≤ x := by
    have hsqrtle : Real.sqrt x ≤ x := by
      have hxle_sq : x ≤ x ^ 2 := by nlinarith
      have h := Real.sqrt_le_sqrt hxle_sq
      rwa [Real.sqrt_sq hxpos.le] at h
    exact le_trans hyS hsqrtle
  have hg1 : 1 ≤ g := by
    dsimp [g]
    rw [one_le_div hypos]
    exact hylog
  have hg_le : g ≤ x / 1000000 := by
    dsimp [g]
    have hy1000 : (1000000 : ℝ) ≤ y := by
      have hsq : (1000 : ℝ) ^ 2 ≤ (Real.log x) ^ 2 := by nlinarith [hLX, hlogpos]
      nlinarith [hyL, hsq]
    rw [div_le_div_iff₀ hypos (by norm_num : (0 : ℝ) < 1000000)]
    nlinarith [hxpos, hy1000, hylog]
  have hg2le : g ^ 2 ≤ (x / 1000000) ^ 2 := pow_le_pow_left₀ hgpos.le hg_le 2
  have hWg' : W ≤ g := by simpa [g] using hWg
  have hαinv' : 1 / α ≤ g := by simpa [g] using hαinv
  have hmaxle : max W (1 / α) ≤ g := max_le hWg' hαinv'
  have hmaxmul : 512 * g * max W (1 / α) ≤ 512 * g ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hmaxle (by positivity : 0 ≤ 512 * g)
    nlinarith
  have hmaxpos : 0 < max W (1 / α) := lt_of_lt_of_le (by positivity : 0 < 1 / α) (le_max_right _ _)
  have hltT : (tailT g W α : ℝ) < 512 * g * max W (1 / α) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hx2 : (1000 : ℝ) ≤ x ^ 2 := by nlinarith [hx, hxpos]
  have hdivle : (x / 1000000) ^ 2 = x ^ 2 / 1000000000000 := by ring
  rw [hdivle] at hg2le
  have hquad : 512 * (x ^ 2 / 1000000000000) ≤ x ^ 2 := by nlinarith [hx2]
  have : (tailT g W α : ℝ) ≤ x ^ 2 := by nlinarith [hltT, hmaxmul, hg2le, hquad]
  simpa [g] using this

end
end P312II
