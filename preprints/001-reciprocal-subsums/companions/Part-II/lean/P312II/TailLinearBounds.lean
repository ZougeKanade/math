module

public import P312II.TailLinearAux

/-! Elementary numerical consequences for the tail-iteration parameters. -/

@[expose] public section
open scoped BigOperators
namespace P312II
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

lemma tableCstar_ge_inv_billion : (1 / (10 : ℝ) ^ 9) ≤ tableCstar := by
  norm_num [tableCstar, tableC, extraGap]

lemma exp_72_ge : (10 : ℝ) ^ 20 ≤ Real.exp 72 := by
  have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp : (2.7 : ℝ) ^ 72 ≤ (Real.exp 1) ^ 72 := pow_le_pow_left₀ (by norm_num) h27 72
  have heq : (Real.exp 1) ^ 72 = Real.exp 72 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [heq] at hp
  have hnum : (10 : ℝ) ^ 20 ≤ (2.7 : ℝ) ^ 72 := by norm_num
  linarith

lemma exp_neg18_mul_lt_tableCstar {k : ℕ} (hk : 4 ≤ k) :
    (880 : ℝ) * Real.exp (-(18 : ℝ) * (k : ℝ)) < tableCstar := by
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hle : Real.exp (-(18 : ℝ) * (k : ℝ)) ≤ Real.exp (-72) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hge := exp_72_ge
  have hinv : (Real.exp 72)⁻¹ ≤ ((10 : ℝ) ^ 20)⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hge
  have hneg : Real.exp (-72) = (Real.exp 72)⁻¹ := Real.exp_neg 72
  rw [hneg] at hle
  calc (880 : ℝ) * Real.exp (-(18 : ℝ) * (k : ℝ))
      ≤ 880 * (Real.exp 72)⁻¹ := mul_le_mul_of_nonneg_left hle (by norm_num)
    _ ≤ 880 * ((10 : ℝ) ^ 20)⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)
    _ < (1 : ℝ) / (10 : ℝ) ^ 9 := by norm_num
    _ ≤ tableCstar := tableCstar_ge_inv_billion

lemma floor_k_basic {x : ℝ} (hbig : (200 : ℝ) ^ 4 ≤ L x) :
    let k := Nat.floor (B x / (ell x + 20))
    4 ≤ k ∧ ell x ≤ (k : ℝ) ∧ L x ≤ Real.exp (k : ℝ) ∧
      (k : ℝ) ≤ B x / (ell x + 20) ∧ (20 : ℝ) * (k : ℝ) ≤ B x := by
  dsimp only
  set k : ℕ := Nat.floor (B x / (ell x + 20)) with hkdef
  have hg := growth_floor_data (x := x) hbig
  dsimp only at hg
  obtain ⟨_ht, _h4, _hq8, hel, hk4, hLexp⟩ := hg
  have hk4' : 4 ≤ k := by simpa [k] using hk4
  have hel' : ell x ≤ (k : ℝ) := by simpa [k] using hel
  have hLexp' : L x ≤ Real.exp (k : ℝ) := by simpa [k] using hLexp
  have hE : 0 ≤ ell x := by
    have hlog : 0 ≤ Real.log (L x) := Real.log_nonneg (by nlinarith [hbig])
    simpa [ell] using hlog
  have hkq : (k : ℝ) ≤ B x / (ell x + 20) := by
    rw [hkdef]
    exact Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) (by linarith))
  have hBq : B x = (ell x + 20) * (B x / (ell x + 20)) := by
    field_simp
  have h20 : (20 : ℝ) * (k : ℝ) ≤ B x := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
    calc (20 : ℝ) * (k : ℝ) ≤ (ell x + 20) * (k : ℝ) := by gcongr; linarith
      _ ≤ (ell x + 20) * (B x / (ell x + 20)) := by
          exact mul_le_mul_of_nonneg_left hkq (by linarith)
      _ = B x := hBq.symm
  exact ⟨hk4', hel', hLexp', hkq, h20⟩


def tailIt (x : ℝ) : ℕ := Nat.floor (B x / (ell x + 20))

lemma floor_k_basic' {x : ℝ} (hbig : (200 : ℝ) ^ 4 ≤ L x) :
    4 ≤ tailIt x ∧ ell x ≤ (tailIt x : ℝ) ∧ L x ≤ Real.exp (tailIt x : ℝ) ∧
      (tailIt x : ℝ) ≤ B x / (ell x + 20) ∧ (20 : ℝ) * (tailIt x : ℝ) ≤ B x := by
  simpa [tailIt] using floor_k_basic (x := x) hbig

lemma two_pow_le_exp_tailIt (x : ℝ) :
    (2 : ℝ) ^ tailIt x ≤ Real.exp (tailIt x : ℝ) := by
  have h2eq : Real.exp ((tailIt x : ℝ) * Real.log 2) = (2 : ℝ) ^ tailIt x := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [← h2eq]
  apply Real.exp_le_exp.mpr
  have h2 := log_two_bounds.1
  have h0 : (0 : ℝ) ≤ (tailIt x : ℝ) := by positivity
  nlinarith

lemma exp_tailIt_le_Y_div1000 {x : ℝ} (hbig : (200 : ℝ) ^ 4 ≤ L x) :
    Real.exp (tailIt x : ℝ) ≤ Y x / 1000 := by
  obtain ⟨hk4, _hkell, _hkexp, _hkq, hB20⟩ := floor_k_basic' (x := x) hbig
  have hk0 : (0 : ℝ) ≤ (tailIt x : ℝ) := by positivity
  have harg : (tailIt x : ℝ) ≤ B x - 10 * (tailIt x : ℝ) := by linarith
  have hexp := Real.exp_le_exp.mpr harg
  have hsplit : Real.exp (B x - 10 * (tailIt x : ℝ)) =
      Y x * Real.exp (-(10 : ℝ) * (tailIt x : ℝ)) := by
    rw [Y, ← Real.exp_add]
    congr 1
    ring
  have hneg : Real.exp (-(10 : ℝ) * (tailIt x : ℝ)) ≤
      Real.exp (-(8 : ℝ) * (tailIt x : ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hk0]
  have h1000 := exp_neg_eight_mul_le hk4
  calc Real.exp (tailIt x : ℝ)
      ≤ Real.exp (B x - 10 * (tailIt x : ℝ)) := hexp
    _ = Y x * Real.exp (-(10 : ℝ) * (tailIt x : ℝ)) := hsplit
    _ ≤ Y x * (1 / 1000) := mul_le_mul_of_nonneg_left (hneg.trans h1000) (by rw [Y]; positivity)
    _ = Y x / 1000 := by ring

lemma L_le_Y_div1000 {x : ℝ} (hbig : (200 : ℝ) ^ 4 ≤ L x) :
    L x ≤ Y x / 1000 := by
  obtain ⟨_hk4, _hkell, hkexp, _hkq, _hB20⟩ := floor_k_basic' (x := x) hbig
  exact hkexp.trans (exp_tailIt_le_Y_div1000 hbig)

lemma two_pow_tailIt_le_Y_div1000 {x : ℝ} (hbig : (200 : ℝ) ^ 4 ≤ L x) :
    (2 : ℝ) ^ tailIt x ≤ Y x / 1000 := by
  exact (two_pow_le_exp_tailIt x).trans (exp_tailIt_le_Y_div1000 hbig)

lemma exp19_tailIt_le_Y_div_two_pow {x : ℝ} (hbig : (200 : ℝ) ^ 4 ≤ L x) :
    Real.exp (19 * (tailIt x : ℝ)) ≤ Y x / (2 : ℝ) ^ tailIt x := by
  obtain ⟨_hk4, _hkell, _hkexp, _hkq, hB20⟩ := floor_k_basic' (x := x) hbig
  have hden : (0 : ℝ) < (2 : ℝ) ^ tailIt x := by positivity
  have h2exp := two_pow_le_exp_tailIt x
  apply (le_div_iff₀ hden).mpr
  calc Real.exp (19 * (tailIt x : ℝ)) * (2 : ℝ) ^ tailIt x
      ≤ Real.exp (19 * (tailIt x : ℝ)) * Real.exp (tailIt x : ℝ) :=
          mul_le_mul_of_nonneg_left h2exp (by positivity)
    _ = Real.exp (20 * (tailIt x : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          ring
    _ ≤ Real.exp (B x) := Real.exp_le_exp.mpr hB20
    _ = Y x := rfl

lemma log_iterDeg_tailIt_le_sub {x : ℝ} (hbig : (200 : ℝ) ^ 4 ≤ L x)
    {i : ℕ} (hi : i ≤ tailIt x) :
    Real.log (iterDeg x i : ℝ) ≤ B x - 10 * (tailIt x : ℝ) := by
  obtain ⟨_hk4, hkell, hkexp, hkq, _hB20⟩ := floor_k_basic' (x := x) hbig
  have hE : 0 ≤ ell x := by
    have hlog : 0 ≤ Real.log (L x) := Real.log_nonneg (by nlinarith [hbig])
    simpa [ell] using hlog
  have hL1 : 1 ≤ L x := by nlinarith [hbig]
  have hiR : (i : ℝ) ≤ (tailIt x : ℝ) := by exact_mod_cast hi
  have h1 := log_iterDeg_le (x := x) hL1 i
  have h2 : (i : ℝ) * (ell x + 10) ≤ (tailIt x : ℝ) * (ell x + 10) :=
    mul_le_mul_of_nonneg_right hiR (by linarith)
  have hkS : (tailIt x : ℝ) * (ell x + 20) ≤ B x := by
    have hm := mul_le_mul_of_nonneg_right hkq (by linarith : 0 ≤ ell x + 20)
    have hdiv : (B x / (ell x + 20)) * (ell x + 20) = B x :=
      div_mul_cancel₀ _ (by linarith)
    linarith
  have hkE10 : (tailIt x : ℝ) * (ell x + 10) ≤ B x - 10 * (tailIt x : ℝ) := by
    nlinarith [hkS]
  linarith

lemma iterDeg_le_Y_div1000 {x : ℝ} (hbig : (200 : ℝ) ^ 4 ≤ L x)
    {i : ℕ} (hi : i ≤ tailIt x) :
    (iterDeg x i : ℝ) ≤ Y x / 1000 := by
  have hlog := log_iterDeg_tailIt_le_sub hbig hi
  have hLpos : 0 < L x := by nlinarith [hbig]
  have hd : 0 < (iterDeg x i : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one (iterDeg_pos hLpos i))
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hd] at hexp
  have hsplit : Real.exp (B x - 10 * (tailIt x : ℝ)) =
      Y x * Real.exp (-(10 : ℝ) * (tailIt x : ℝ)) := by
    rw [Y, ← Real.exp_add]
    congr 1
    ring
  have hk4 : 4 ≤ tailIt x := (floor_k_basic' (x := x) hbig).1
  have hneg : Real.exp (-(10 : ℝ) * (tailIt x : ℝ)) ≤
      Real.exp (-(8 : ℝ) * (tailIt x : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have : (0 : ℝ) ≤ (tailIt x : ℝ) := by positivity
    nlinarith
  have h1000 := exp_neg_eight_mul_le hk4
  calc (iterDeg x i : ℝ) ≤ Real.exp (B x - 10 * (tailIt x : ℝ)) := hexp
    _ = Y x * Real.exp (-(10 : ℝ) * (tailIt x : ℝ)) := hsplit
    _ ≤ Y x * (1 / 1000) := mul_le_mul_of_nonneg_left (hneg.trans h1000) (by rw [Y]; positivity)
    _ = Y x / 1000 := by ring

lemma iterDeg_mul_L_le_Y_div1000 {x : ℝ} (hbig : (200 : ℝ) ^ 4 ≤ L x)
    {i : ℕ} (hi : i ≤ tailIt x) :
    (iterDeg x i : ℝ) * L x ≤ Y x / 1000 := by
  obtain ⟨hk4, hkell, _hkexp, hkq, _hB20⟩ := floor_k_basic' (x := x) hbig
  have hE : 0 ≤ ell x := by
    have hlog : 0 ≤ Real.log (L x) := Real.log_nonneg (by nlinarith [hbig])
    simpa [ell] using hlog
  have hL1 : 1 ≤ L x := by nlinarith [hbig]
  have hLpos : 0 < L x := by nlinarith [hbig]
  have hd : 0 < (iterDeg x i : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one (iterDeg_pos hLpos i))
  have hlogmul := Real.log_mul hd.ne' hLpos.ne'
  have hellx : Real.log (L x) = ell x := rfl
  rw [hellx] at hlogmul
  have h1 := log_iterDeg_le (x := x) hL1 i
  have hiR : (i : ℝ) ≤ (tailIt x : ℝ) := by exact_mod_cast hi
  have h2 : (i : ℝ) * (ell x + 10) ≤ (tailIt x : ℝ) * (ell x + 10) :=
    mul_le_mul_of_nonneg_right hiR (by linarith)
  have hkS : (tailIt x : ℝ) * (ell x + 20) ≤ B x := by
    have hm := mul_le_mul_of_nonneg_right hkq (by linarith : 0 ≤ ell x + 20)
    have hdiv : (B x / (ell x + 20)) * (ell x + 20) = B x :=
      div_mul_cancel₀ _ (by linarith)
    linarith
  have hkE10 : (tailIt x : ℝ) * (ell x + 10) ≤ B x - 10 * (tailIt x : ℝ) := by
    nlinarith [hkS]
  have hlogle : Real.log (iterDeg x i : ℝ) + ell x ≤ B x - 9 * (tailIt x : ℝ) :=
    by linarith
  have hposprod : 0 < (iterDeg x i : ℝ) * L x := mul_pos hd hLpos
  have hexp := Real.exp_le_exp.mpr hlogle
  rw [← hlogmul, Real.exp_log hposprod] at hexp
  have hsplit : Real.exp (B x - 9 * (tailIt x : ℝ)) =
      Y x * Real.exp (-(9 : ℝ) * (tailIt x : ℝ)) := by
    rw [Y, ← Real.exp_add]
    congr 1
    ring
  have hneg : Real.exp (-(9 : ℝ) * (tailIt x : ℝ)) ≤
      Real.exp (-(8 : ℝ) * (tailIt x : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have : (0 : ℝ) ≤ (tailIt x : ℝ) := by positivity
    nlinarith
  have h1000 := exp_neg_eight_mul_le hk4
  calc (iterDeg x i : ℝ) * L x ≤ Real.exp (B x - 9 * (tailIt x : ℝ)) := hexp
    _ = Y x * Real.exp (-(9 : ℝ) * (tailIt x : ℝ)) := hsplit
    _ ≤ Y x * (1 / 1000) := mul_le_mul_of_nonneg_left (hneg.trans h1000) (by rw [Y]; positivity)
    _ = Y x / 1000 := by ring


lemma tail_ratio_lt_tableCstar {x : ℝ} (hbig : (200 : ℝ) ^ 4 ≤ L x) (hL1000 : 1000 ≤ L x)
    {i : ℕ} (hi : i < tailIt x) :
    40 * (Nat.ceil (10 * L x) : ℝ) *
        (1 + tailRatio x (Y x) (tailIt x) i) <
      tableCstar * Y x / (2 : ℝ) ^ tailIt x := by
  set k : ℕ := tailIt x with hk
  obtain ⟨hk4, hkell, hkexp, hkq, hB20⟩ := floor_k_basic' (x := x) hbig
  have hLpos : 0 < L x := by nlinarith [hbig]
  have hL1 : 1 ≤ L x := by nlinarith [hbig]
  have hdpos : 0 < (iterDeg x i : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one (iterDeg_pos hLpos i))
  have hd1 : (1 : ℝ) ≤ (iterDeg x i : ℝ) := by exact_mod_cast iterDeg_pos hLpos i
  have hP2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hP2one : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hNnonneg : (0 : ℝ) ≤ (Nat.ceil (10 * L x) : ℝ) := by positivity
  have hNle : (Nat.ceil (10 * L x) : ℝ) ≤ 11 * L x := by
    have hc := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 10 * L x)
    nlinarith
  have hE19 : Real.exp (19 * (k : ℝ)) ≤ Y x / (2 : ℝ) ^ k := by
    simpa [k] using exp19_tailIt_le_Y_div_two_pow (x := x) hbig
  have hcross : Real.exp (19 * (k : ℝ)) * (2 : ℝ) ^ k ≤ Y x := by
    exact (le_div_iff₀ hP2pos).mp hE19
  have hz : Real.exp (19 * (k : ℝ)) * Real.exp (-(19 : ℝ) * (k : ℝ)) = 1 := by
    rw [← Real.exp_add, show 19 * (k : ℝ) + -(19 : ℝ) * (k : ℝ) = 0 by ring, Real.exp_zero]
  have hP2le : (2 : ℝ) ^ k ≤ Y x * Real.exp (-(19 : ℝ) * (k : ℝ)) := by
    have hc := le_of_lt (Real.exp_pos (-(19 : ℝ) * (k : ℝ)))
    calc (2 : ℝ) ^ k = (Real.exp (19 * (k : ℝ)) * Real.exp (-(19 : ℝ) * (k : ℝ))) * (2 : ℝ) ^ k := by
          rw [hz, one_mul]
      _ = Real.exp (19 * (k : ℝ)) * (2 : ℝ) ^ k * Real.exp (-(19 : ℝ) * (k : ℝ)) := by ring
      _ ≤ Y x * Real.exp (-(19 : ℝ) * (k : ℝ)) := mul_le_mul_of_nonneg_right hcross hc
  have hfirst : 40 * (Nat.ceil (10 * L x) : ℝ) * (2 : ℝ) ^ k < tableCstar * Y x / 2 := by
    have hstep1 : 40 * (Nat.ceil (10 * L x) : ℝ) * (2 : ℝ) ^ k ≤ 440 * L x * (2 : ℝ) ^ k := by
      have h := mul_le_mul_of_nonneg_right hNle (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
      nlinarith
    have hstep2 : 440 * L x * (2 : ℝ) ^ k ≤ 440 * L x * (Y x * Real.exp (-(19 : ℝ) * (k : ℝ))) :=
      mul_le_mul_of_nonneg_left hP2le (by positivity)
    have hstep3 : 440 * L x * (Y x * Real.exp (-(19 : ℝ) * (k : ℝ))) ≤
        440 * Real.exp (k : ℝ) * Y x * Real.exp (-(19 : ℝ) * (k : ℝ)) := by
      have hYpos : (0 : ℝ) ≤ Y x := by rw [Y]; positivity
      have hc : (0 : ℝ) ≤ Real.exp (-(19 : ℝ) * (k : ℝ)) := by positivity
      have hLe : 440 * L x ≤ 440 * Real.exp (k : ℝ) := by linarith [hkexp]
      have h := mul_le_mul_of_nonneg_right hLe (mul_nonneg hYpos hc)
      simpa [mul_assoc] using h
    have hcombine : Real.exp (k : ℝ) * Real.exp (-(19 : ℝ) * (k : ℝ)) = Real.exp (-(18 : ℝ) * (k : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hstep4 : 440 * Real.exp (k : ℝ) * Y x * Real.exp (-(19 : ℝ) * (k : ℝ)) =
        440 * Y x * Real.exp (-(18 : ℝ) * (k : ℝ)) := by
      calc 440 * Real.exp (k : ℝ) * Y x * Real.exp (-(19 : ℝ) * (k : ℝ)) =
          440 * Y x * (Real.exp (k : ℝ) * Real.exp (-(19 : ℝ) * (k : ℝ))) := by ring
        _ = 440 * Y x * Real.exp (-(18 : ℝ) * (k : ℝ)) := by rw [hcombine]
    have hsmall := exp_neg18_mul_lt_tableCstar hk4
    have hYpos : (0 : ℝ) < Y x := by rw [Y]; positivity
    have hlt : 440 * Y x * Real.exp (-(18 : ℝ) * (k : ℝ)) < tableCstar * Y x / 2 := by
      have h1 : 440 * Real.exp (-(18 : ℝ) * (k : ℝ)) < tableCstar / 2 := by linarith
      have := mul_lt_mul_of_pos_right h1 hYpos
      linarith
    linarith
  have hrterm : 40 * (Nat.ceil (10 * L x) : ℝ) * ((2 : ℝ) ^ k * tailRatio x (Y x) k i) <
      tableCstar * Y x / 2 := by
    have hEq : (2 : ℝ) ^ k * tailRatio x (Y x) k i =
        Y x / ((iterDeg x i : ℝ) * (L x) ^ 3 * (2 : ℝ) ^ k) := by
      dsimp [tailRatio]
      field_simp [hdpos.ne', hLpos.ne', hP2pos.ne']
      ring
    rw [hEq]
    have hYpos : (0 : ℝ) ≤ Y x := by rw [Y]; positivity
    have hden1 : L x ^ 3 ≤ (iterDeg x i : ℝ) * L x ^ 3 * (2 : ℝ) ^ k := by
      have hL3 : (0 : ℝ) ≤ L x ^ 3 := by positivity
      calc L x ^ 3 = 1 * L x ^ 3 * 1 := by ring
        _ ≤ (iterDeg x i : ℝ) * L x ^ 3 * (2 : ℝ) ^ k := by gcongr
    have hdenpos : (0 : ℝ) < (iterDeg x i : ℝ) * L x ^ 3 * (2 : ℝ) ^ k := by positivity
    have hfreverse : 1 / ((iterDeg x i : ℝ) * L x ^ 3 * (2 : ℝ) ^ k) ≤ 1 / L x ^ 3 := by
      exact one_div_le_one_div_of_le (by positivity) hden1
    have hfrac : 40 * (Nat.ceil (10 * L x) : ℝ) *
        (Y x / ((iterDeg x i : ℝ) * (L x) ^ 3 * (2 : ℝ) ^ k)) ≤
        40 * (Nat.ceil (10 * L x) : ℝ) * Y x * (1 / L x ^ 3) := by
      have h := mul_le_mul_of_nonneg_left hfreverse (by positivity : (0 : ℝ) ≤ 40 * (Nat.ceil (10 * L x) : ℝ) * Y x)
      calc 40 * (Nat.ceil (10 * L x) : ℝ) * (Y x / ((iterDeg x i : ℝ) * (L x) ^ 3 * (2 : ℝ) ^ k))
          = 40 * (Nat.ceil (10 * L x) : ℝ) * Y x *
              (1 / ((iterDeg x i : ℝ) * (L x) ^ 3 * (2 : ℝ) ^ k)) := by field_simp
        _ ≤ 40 * (Nat.ceil (10 * L x) : ℝ) * Y x * (1 / L x ^ 3) := h
    have hsplit : 40 * (Nat.ceil (10 * L x) : ℝ) * Y x * (1 / L x ^ 3) =
        40 * (Nat.ceil (10 * L x) : ℝ) * (Y x / L x ^ 3) := by field_simp
    rw [hsplit] at hfrac
    have hN2 := hNle
    have hboundnum : 40 * (Nat.ceil (10 * L x) : ℝ) ≤ 440 * L x := by linarith
    have hq1 : 40 * (Nat.ceil (10 * L x) : ℝ) * (Y x / L x ^ 3) ≤
        440 * L x * (Y x / L x ^ 3) := mul_le_mul_of_nonneg_right hboundnum (by positivity)
    have hq2 : 440 * L x * (Y x / L x ^ 3) = 440 * Y x / L x ^ 2 := by
      field_simp [hLpos.ne']
    have hL9 : (10 : ℝ) ^ 9 ≤ L x := by nlinarith [hbig]
    have hsq : (10 : ℝ) ^ 18 ≤ L x ^ 2 := by
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 9) hL9 2
      norm_num at this ⊢
      linarith
    have hcs := tableCstar_ge_inv_billion
    have hsmall : (440 : ℝ) / L x ^ 2 < tableCstar / 2 := by
      have hdenpos2 : (0 : ℝ) < L x ^ 2 := by positivity
      rw [div_lt_iff₀ hdenpos2]
      norm_num at hsq hcs ⊢
      nlinarith
    have hYpos : (0 : ℝ) < Y x := by rw [Y]; positivity
    have hprod := mul_lt_mul_of_pos_right hsmall hYpos
    have hub : 40 * (Nat.ceil (10 * L x) : ℝ) *
        (Y x / ((iterDeg x i : ℝ) * L x ^ 3 * (2 : ℝ) ^ k)) ≤ 440 * Y x / L x ^ 2 := by
      exact hfrac.trans (hq1.trans hq2.le)
    calc 40 * (Nat.ceil (10 * L x) : ℝ) *
        (Y x / ((iterDeg x i : ℝ) * L x ^ 3 * (2 : ℝ) ^ k)) ≤ 440 * Y x / L x ^ 2 := hub
      _ = (440 / L x ^ 2) * Y x := by ring
      _ < tableCstar / 2 * Y x := hprod
      _ = tableCstar * Y x / 2 := by ring
  have hP2gap : 40 * (Nat.ceil (10 * L x) : ℝ) *
      (1 + tailRatio x (Y x) k i) * (2 : ℝ) ^ k =
      40 * (Nat.ceil (10 * L x) : ℝ) * (2 : ℝ) ^ k +
        40 * (Nat.ceil (10 * L x) : ℝ) * ((2 : ℝ) ^ k * tailRatio x (Y x) k i) := by ring
  rw [lt_div_iff₀ hP2pos, hP2gap]
  linarith

end
end P312II
