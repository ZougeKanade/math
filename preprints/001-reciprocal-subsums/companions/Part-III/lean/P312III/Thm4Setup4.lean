import P312III.Thm4Setup3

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

lemma rStart_ge_four {x : ℝ} {p0 : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ)) :
    4 ≤ rStart p0 (Bbox x p0) := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hLbig := hs.hL_big
  have hBge := Bbox_ge_one hs hp0
  have hBpos : (0 : ℝ) < (Bbox x p0 : ℝ) := lt_of_lt_of_le zero_lt_one hBge
  have hBnatpos : 0 < Bbox x p0 := by exact_mod_cast hBpos
  have h2Blt := two_Bbox_lt_p0 hs hp0
  have h2B : 2 * Bbox x p0 ≤ p0 - 1 := by omega
  have hTlt := Tzero_lt_pow_rStart (B := Bbox x p0) hs hp0 hBnatpos h2B
  have hTlog := log_Tzero_bounds hs
  have hlogTbig : (3 : ℝ) < Real.log (Tzero x : ℝ) := by
    have hA : (3 : ℝ) < ((1 - delta) / 2) * L x := by
      have hd : delta ≤ 1 / 2 := by unfold delta; norm_num
      nlinarith [hLbig, hd]
    linarith [hTlog.1]
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog8le3 : Real.log (8 : ℝ) ≤ 3 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
    push_cast; nlinarith [hlog2le]
  have hTposR : (0 : ℝ) < (Tzero x : ℝ) := by
    exact_mod_cast Tzero_pos hx0
  have h8T : (8 : ℝ) < (Tzero x : ℝ) := by
    have hlog8lt : Real.log (8 : ℝ) < Real.log (Tzero x : ℝ) := by linarith
    exact (Real.log_lt_log_iff (by norm_num : (0 : ℝ) < 8) hTposR).mp hlog8lt
  have h8T' : (8 : ℝ) < ((2 ^ rStart p0 (Bbox x p0) : ℕ) : ℝ) := by
    have hpowcast : ((2 ^ rStart p0 (Bbox x p0) : ℕ) : ℝ) =
        (2 : ℝ) ^ rStart p0 (Bbox x p0) := by push_cast; rfl
    have hTltR : (Tzero x : ℝ) < ((2 ^ rStart p0 (Bbox x p0) : ℕ) : ℝ) := by
      exact_mod_cast hTlt
    linarith
  by_contra hnot
  have hle3 : rStart p0 (Bbox x p0) ≤ 3 := by omega
  have hpowle : (2 : ℝ) ^ rStart p0 (Bbox x p0) ≤ (2 : ℝ) ^ 3 :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle3
  have hpowcast : ((2 ^ rStart p0 (Bbox x p0) : ℕ) : ℝ) =
      (2 : ℝ) ^ rStart p0 (Bbox x p0) := by push_cast; rfl
  norm_num at hpowle
  linarith

lemma coeffK_pos {x : ℝ} {p0 l : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ)) : 0 < coeffK x p0 l := by
  have hx0 := hs.x_pos
  unfold coeffK
  have hDpos : 0 < Dstar x := by unfold Dstar; exact Real.rpow_pos_of_pos hx0 _
  have heta_pos : 0 < eta x := by unfold eta; exact Real.exp_pos _
  have hp0posR : (0 : ℝ) < (p0 : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hp0
  have : (0 : ℝ) < (2 * (p0 : ℝ)) ^ l := by positivity
  positivity

lemma coeffK_log_eq {x : ℝ} {p0 l : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ)) :
    Real.log (coeffK x p0 l) =
      (l : ℝ) * gammaOf x p0 * L x + (l : ℝ) * Real.log 2 + epsStar * L x - x := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hp0ge2 : 2 ≤ p0 := by have := p0_ge_16 hs hp0; omega
  have hp0posR : (0 : ℝ) < (p0 : ℝ) := by
    have : (2 : ℝ) ≤ (p0 : ℝ) := by exact_mod_cast hp0ge2
    linarith
  unfold coeffK
  have hDpos : 0 < Dstar x := by unfold Dstar; exact Real.rpow_pos_of_pos hx0 _
  have heta_pos : 0 < eta x := by unfold eta; exact Real.exp_pos _
  rw [Real.log_mul (by positivity) (ne_of_gt heta_pos)]
  rw [Real.log_mul (by positivity) (ne_of_gt hDpos)]
  rw [Real.log_pow]
  have hlogD : Real.log (Dstar x) = epsStar * L x := by
    unfold Dstar epsStar; rw [Real.log_rpow hx0]; rfl
  have hlogeta : Real.log (eta x) = -x := by
    unfold eta; rw [Real.log_exp]
  have hlogp0 : Real.log (p0 : ℝ) = gammaOf x p0 * L x := by
    unfold gammaOf; field_simp [ne_of_gt hLpos]
  have hlognum : Real.log (2 * (p0 : ℝ)) =
      gammaOf x p0 * L x + Real.log 2 := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hp0posR), hlogp0]
    ring
  rw [hlognum, hlogD, hlogeta]
  ring

lemma rEnd_bounds {x : ℝ} {p0 l : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ)) (hR4 : 4 ≤ rEnd x p0 l) :
    1 ≤ coeffK x p0 l ∧
      ((2 ^ rEnd x p0 l : ℕ) : ℝ) ≤ 4 * coeffK x p0 l := by
  set K : ℝ := coeffK x p0 l
  have hKpos : 0 < K := by dsimp [K]; exact coeffK_pos hs hp0
  set m : ℕ := Nat.ceil K
  have hmpos : 0 < m := Nat.ceil_pos.mpr hKpos
  have hRdef : rEnd x p0 l = Nat.log 2 m + 1 := by
    unfold rEnd; dsimp [m, K]
  have hlog2m_ge3 : 3 ≤ Nat.log 2 m := by omega
  have hm_ge8 : 8 ≤ m := by
    have hpow := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hmpos)
    have hlepow : 2 ^ 3 ≤ 2 ^ Nat.log 2 m :=
      Nat.pow_le_pow_right (by norm_num : 0 < 2) hlog2m_ge3
    omega
  have hKge1 : 1 ≤ K := by
    by_contra hnot
    have hKle1 : K ≤ 1 := le_of_not_ge hnot
    have hmle1 : m ≤ 1 := Nat.ceil_le.mpr (by simpa using hKle1)
    omega
  have h2R : ((2 ^ rEnd x p0 l : ℕ) : ℝ) ≤ 4 * K := by
    have hnat : 2 ^ rEnd x p0 l ≤ 2 * m := by
      rw [hRdef]
      calc 2 ^ (Nat.log 2 m + 1) = 2 * 2 ^ Nat.log 2 m := by rw [pow_succ]; ring
        _ ≤ 2 * m := by
            have hpow := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hmpos)
            exact Nat.mul_le_mul_left 2 hpow
    have hnatR : ((2 ^ rEnd x p0 l : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnat
    have hmleK : (m : ℝ) ≤ K + 1 := by
      have h := Nat.ceil_lt_add_one (le_of_lt hKpos)
      dsimp [m]; linarith
    have hKle : K + 1 ≤ 2 * K := by linarith
    linarith
  exact ⟨hKge1, h2R⟩

lemma sample_y_le_max {x : ℝ} {p0 l : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ))
    (hγlo : 2 - delta ≤ gammaOf x p0) (hγhi : gammaOf x p0 ≤ 2.34)
    (hl_n : (l : ℝ) ≤ (beta + sigma61) * (nSample x p0 : ℝ)) :
    (l : ℝ) * gammaOf x p0 * L x / x ≤
      (beta + 2 * sigma61) * (2 + 2 * delta) := by
  have hy := sample_y_upper hs hp0 hγhi hl_n
  have hγ1pos : 0 < gammaOf x p0 - 1 := by
    have h := hγlo; unfold delta at h; norm_num at h; linarith
  have hfrac : gammaOf x p0 / (gammaOf x p0 - 1) ≤ 2 + 2 * delta := by
    have hinv := inv_g_sub_one_le_1_2delta hγlo
    have heq : gammaOf x p0 / (gammaOf x p0 - 1) = 1 + 1 / (gammaOf x p0 - 1) := by
      field_simp [ne_of_gt hγ1pos]; ring
    rw [heq]; linarith
  have hBnn : 0 ≤ beta + 2 * sigma61 := by unfold beta sigma61; norm_num
  have h1 : (beta + 2 * sigma61) * gammaOf x p0 / (gammaOf x p0 - 1) =
      (beta + 2 * sigma61) * (gammaOf x p0 / (gammaOf x p0 - 1)) := by
    rw [mul_div_assoc]
  have h2 := mul_le_mul_of_nonneg_left hfrac hBnn
  linarith

lemma z_le_kappa {x : ℝ} {p0 l r : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ))
    (hγhi : gammaOf x p0 ≤ 2.34)
    (hl_n : (l : ℝ) ≤ (beta + sigma61) * (nSample x p0 : ℝ))
    (hR4 : 4 ≤ rEnd x p0 l) (hrR : r ≤ rEnd x p0 l) :
    (r : ℝ) * Real.log 2 / x ≤
      (l : ℝ) * gammaOf x p0 * L x / x - 1 + 1 / 100000000 := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hKpos := coeffK_pos (x := x) (p0 := p0) (l := l) hs hp0
  have hK := rEnd_bounds hs hp0 hR4
  have h2R := hK.2
  have hRge : ((2 ^ r : ℕ) : ℝ) ≤ ((2 ^ rEnd x p0 l : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hrR
  have h2r_le : ((2 ^ r : ℕ) : ℝ) ≤ 4 * coeffK x p0 l := le_trans hRge h2R
  have hpos2r : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
  have hrlog_le : (r : ℝ) * Real.log 2 ≤ Real.log (4 * coeffK x p0 l) := by
    have hpowcast : ((2 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ r := by push_cast; rfl
    have hlogeq : Real.log ((2 : ℝ) ^ r) = (r : ℝ) * Real.log 2 := by
      rw [Real.log_pow]
    have hlogmono := Real.log_le_log hpos2r h2r_le
    have hlog4K : Real.log (4 * coeffK x p0 l) =
        Real.log 4 + Real.log (coeffK x p0 l) := by
      rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (ne_of_gt hKpos)]
    rw [hpowcast, hlog4K] at hlogmono
    linarith [hlogmono, hlogeq]
  have hlogKrec := coeffK_log_eq (x := x) (p0 := p0) (l := l) hs hp0
  have hlog4K' : Real.log (4 * coeffK x p0 l) =
      Real.log 4 + ((l : ℝ) * gammaOf x p0 * L x + (l : ℝ) * Real.log 2 +
        epsStar * L x - x) := by
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (ne_of_gt hKpos), hlogKrec]
  have hl_le : (l : ℝ) ≤ 2 * x / L x := sample_l_le hs hp0 hγhi hl_n
  have hxL_le : x / L x ≤ (1 / 1000000000 : ℝ) * x := by
    calc x / L x = x * (1 / L x) := by ring
      _ ≤ x * (1 / 1000000000) :=
          mul_le_mul_of_nonneg_left (inv_L_le hs) (le_of_lt hx0)
      _ = (1 / 1000000000 : ℝ) * x := by ring
  have hL_le_x : L x ≤ (4 / 1000000000 : ℝ) * x := by
    have h := L_div_x_le hs
    have hm := mul_le_mul_of_nonneg_right h (le_of_lt hx0)
    have heq : (L x / x) * x = L x := by field_simp [ne_of_gt hx0]
    rwa [heq] at hm
  have hl2x : (l : ℝ) * Real.log 2 ≤ 2 * ((1 / 1000000000 : ℝ) * x) := by
    have h1 : (l : ℝ) * Real.log 2 ≤ (l : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2le (by positivity)
    have h2 : (l : ℝ) * 1 ≤ 2 * x / L x := by simpa using hl_le
    have h3 : 2 * x / L x = 2 * (x / L x) := by ring
    have h4 : 2 * (x / L x) ≤ 2 * ((1 / 1000000000 : ℝ) * x) :=
      mul_le_mul_of_nonneg_left hxL_le (by norm_num)
    linarith
  have hepsL_le : epsStar * L x ≤ (1 / 1000000000000 : ℝ) * x := by
    have heps : epsStar = 1 / 1000000 := rfl
    rw [heps]
    have := mul_le_mul_of_nonneg_left hL_le_x (by norm_num : (0 : ℝ) ≤ 1 / 1000000)
    norm_num at this ⊢
    linarith
  have hlog4_le : Real.log (4 : ℝ) ≤ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast; nlinarith [hlog2le]
  have hxbig := hs.x_ge_billion
  have hconst : (l : ℝ) * Real.log 2 + epsStar * L x + Real.log 4 ≤
      (1 / 100000000 : ℝ) * x := by
    have hlog4x : Real.log (4 : ℝ) ≤ (2 / 1000000000 : ℝ) * x := by
      have : (2 : ℝ) ≤ (2 / 1000000000) * x := by nlinarith
      linarith [hlog4_le]
    have hcoef : (2 / 1000000000 : ℝ) + 1 / 1000000000000 + 2 / 1000000000 ≤
        1 / 100000000 := by norm_num
    have := mul_le_mul_of_nonneg_right hcoef (le_of_lt hx0)
    nlinarith [hl2x, hepsL_le, hlog4x, this]
  have hmain : (r : ℝ) * Real.log 2 ≤
      (l : ℝ) * gammaOf x p0 * L x + (l : ℝ) * Real.log 2 + epsStar * L x - x +
        Real.log 4 := by
    linarith [hrlog_le, hlog4K', hlog4_le]
  have hdiv : (r : ℝ) * Real.log 2 / x ≤
      ((l : ℝ) * gammaOf x p0 * L x - x +
        ((l : ℝ) * Real.log 2 + epsStar * L x + Real.log 4)) / x := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hx0)
    linarith [hmain]
  have hrw : ((l : ℝ) * gammaOf x p0 * L x - x +
        ((l : ℝ) * Real.log 2 + epsStar * L x + Real.log 4)) / x =
      (l : ℝ) * gammaOf x p0 * L x / x - 1 +
        ((l : ℝ) * Real.log 2 + epsStar * L x + Real.log 4) / x := by
    field_simp [ne_of_gt hx0]
  have hconstdiv : ((l : ℝ) * Real.log 2 + epsStar * L x + Real.log 4) / x ≤
      1 / 100000000 := by
    rw [div_le_iff₀ hx0]
    simpa [mul_comm] using hconst
  linarith [hdiv, hrw, hconstdiv]

end

end P312III
