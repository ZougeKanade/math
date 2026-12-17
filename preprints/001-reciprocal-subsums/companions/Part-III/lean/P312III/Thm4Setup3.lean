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

lemma two_Bbox_lt_p0 {x : ℝ} {p0 : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ)) :
    2 * Bbox x p0 < p0 := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hLbig := hs.hL_big
  have hlogp0 : Real.log (p0 : ℝ) = gammaOf x p0 * L x := by
    unfold gammaOf; field_simp [ne_of_gt hLpos]
  have hp0pos : (0 : ℝ) < (p0 : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hp0
  have hBge := Bbox_ge_one hs hp0
  have hBpos : (0 : ℝ) < (Bbox x p0 : ℝ) := lt_of_lt_of_le zero_lt_one hBge
  have hLB := log_Bbox_upper hs hp0
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hε : epsStar ≤ 1 / 2 := by unfold epsStar; norm_num
  have hεL : epsStar * L x ≤ L x / 2 := by
    have := mul_le_mul_of_nonneg_right hε (le_of_lt hLpos)
    linarith
  have hlt : Real.log (2 * (Bbox x p0 : ℝ)) < Real.log (p0 : ℝ) := by
    have hlog2B : Real.log (2 * (Bbox x p0 : ℝ)) =
        Real.log 2 + Real.log (Bbox x p0 : ℝ) := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hBpos)]
    rw [hlog2B]
    have hL := hLbig
    linarith [hLB, hεL, hlog2le]
  have hpos2B : (0 : ℝ) < 2 * (Bbox x p0 : ℝ) := by positivity
  have hltR : 2 * (Bbox x p0 : ℝ) < (p0 : ℝ) :=
    (Real.log_lt_log_iff hpos2B hp0pos).mp hlt
  have hnat : 2 * Bbox x p0 < p0 := by exact_mod_cast hltR
  exact hnat

lemma sample_y_ge {x : ℝ} {p0 l : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ))
    (hγlo : 2 - delta ≤ gammaOf x p0) (hγhi : gammaOf x p0 ≤ 2.34)
    (hl_n : (l : ℝ) ≤ (beta + sigma61) * (nSample x p0 : ℝ))
    (hr0R : rStart p0 (Bbox x p0) ≤ rEnd x p0 l) :
    (99 / 100 : ℝ) ≤ (l : ℝ) * gammaOf x p0 * L x / x := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hL1 := hs.L_ge_one
  have hLbig := hs.hL_big
  have hp0log := p0_log_ge hs hp0
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hBge := Bbox_ge_one hs hp0
  have hBpos : (0 : ℝ) < (Bbox x p0 : ℝ) := lt_of_lt_of_le zero_lt_one hBge
  have hBnatpos : 0 < Bbox x p0 := by exact_mod_cast hBpos
  have h2Blt := two_Bbox_lt_p0 hs hp0
  have h2B : 2 * Bbox x p0 ≤ p0 - 1 := by omega
  have hp0ge2 : 2 ≤ p0 := by have := p0_ge_16 hs hp0; omega
  -- rStart at least 4 via Tzero > 8
  have hTlt := Tzero_lt_pow_rStart (B := Bbox x p0) hs hp0 hBnatpos h2B
  have hTlog := log_Tzero_bounds hs
  have hlogTbig : (3 : ℝ) < Real.log (Tzero x : ℝ) := by
    have hA : (3 : ℝ) < ((1 - delta) / 2) * L x := by
      have hd : delta ≤ 1 / 2 := by unfold delta; norm_num
      nlinarith [hLbig, hd]
    linarith [hTlog.1]
  have hlog8le : Real.log (8 : ℝ) ≤ Real.log 2 * 3 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [h8, Real.log_pow]; push_cast; ring_nf; rfl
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
  have hr0ge4 : 4 ≤ rStart p0 (Bbox x p0) := by
    by_contra hnot
    have hle3 : rStart p0 (Bbox x p0) ≤ 3 := by omega
    have hpowle : (2 : ℝ) ^ rStart p0 (Bbox x p0) ≤ (2 : ℝ) ^ 3 :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle3
    have hpowcast : ((2 ^ rStart p0 (Bbox x p0) : ℕ) : ℝ) =
        (2 : ℝ) ^ rStart p0 (Bbox x p0) := by push_cast; rfl
    norm_num at hpowle
    linarith
  have hRge4 : 4 ≤ rEnd x p0 l := le_trans hr0ge4 hr0R
  -- K properties
  set K : ℝ := coeffK x p0 l
  have hKpos : 0 < K := by
    dsimp [K]
    unfold coeffK
    have hDpos : 0 < Dstar x := by unfold Dstar; exact Real.rpow_pos_of_pos hx0 _
    have heta_pos : 0 < eta x := by unfold eta; exact Real.exp_pos _
    have hp0posR : (0 : ℝ) < (p0 : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hp0
    have : (0 : ℝ) < (2 * (p0 : ℝ)) ^ l := by positivity
    positivity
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
  have h2R_le : ((2 ^ rEnd x p0 l : ℕ) : ℝ) ≤ 4 * K := by
    have hnat : 2 ^ rEnd x p0 l ≤ 2 * m := by
      rw [hRdef]
      calc 2 ^ (Nat.log 2 m + 1) = 2 * 2 ^ Nat.log 2 m := by rw [pow_succ]; ring
        _ ≤ 2 * m := by
            have hpow := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hmpos)
            exact Nat.mul_le_mul_left 2 hpow
    have hnatR : ((2 ^ rEnd x p0 l : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      exact_mod_cast hnat
    have hmleK : (m : ℝ) ≤ K + 1 := by
      have h := Nat.ceil_lt_add_one (le_of_lt hKpos)
      dsimp [m]
      linarith
    have hKle : K + 1 ≤ 2 * K := by linarith
    linarith
  -- K lower bound from 2^r0 < 4K
  have hpowr0_lt : ((p0 : ℝ) - 1) < 4 * (Bbox x p0 : ℝ) *
      (2 : ℝ) ^ rStart p0 (Bbox x p0) :=
    rStart_pow_gt hBnatpos hp0ge2 h2B
  have hpowr0_leR : ((2 ^ rStart p0 (Bbox x p0) : ℕ) : ℝ) ≤
      ((2 ^ rEnd x p0 l : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hr0R
  have hpowcast0 : ((2 ^ rStart p0 (Bbox x p0) : ℕ) : ℝ) =
      (2 : ℝ) ^ rStart p0 (Bbox x p0) := by push_cast; rfl
  -- actually use log inequality from K > (p0-1)/(16B) ≥ p0/(32B)
  have hlogK_gt : L x - epsStar * L x - 7 * Real.log 2 ≤ Real.log K := by
    have hBpos' := hBpos
    have hp0pos : (0 : ℝ) < (p0 : ℝ) := by
      have hp0r : (2 : ℝ) ≤ (p0 : ℝ) := by exact_mod_cast hp0ge2
      linarith
    have hKgt : (p0 : ℝ) / (32 * (Bbox x p0 : ℝ)) < K := by
      have h3 : (p0 : ℝ) - 1 < 16 * (Bbox x p0 : ℝ) * K := by
        have h1 : (p0 : ℝ) - 1 < 4 * (Bbox x p0 : ℝ) *
            ((2 ^ rStart p0 (Bbox x p0) : ℕ) : ℝ) := by
          rw [hpowcast0]; exact hpowr0_lt
        have h2 : 4 * (Bbox x p0 : ℝ) * ((2 ^ rStart p0 (Bbox x p0) : ℕ) : ℝ) ≤
            4 * (Bbox x p0 : ℝ) * (4 * K) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_trans hpowr0_leR h2R_le
        linarith
      have hKgt1 : ((p0 : ℝ) - 1) / (16 * (Bbox x p0 : ℝ)) < K := by
        rw [div_lt_iff₀ (by positivity)]
        linarith [h3]
      have hp0half : (p0 : ℝ) / 2 ≤ (p0 : ℝ) - 1 := by
        have hp0r : (2 : ℝ) ≤ (p0 : ℝ) := by exact_mod_cast hp0ge2
        linarith
      have hdenpos : 0 < 16 * (Bbox x p0 : ℝ) := by positivity
      have hstep : (p0 : ℝ) / (32 * (Bbox x p0 : ℝ)) ≤
          ((p0 : ℝ) - 1) / (16 * (Bbox x p0 : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) hdenpos]
        nlinarith [hBpos, hp0half]
      linarith
    have hargpos : 0 < (p0 : ℝ) / (32 * (Bbox x p0 : ℝ)) := by positivity
    have hloglt := Real.log_lt_log hargpos hKgt
    have hlogarg : Real.log ((p0 : ℝ) / (32 * (Bbox x p0 : ℝ))) =
        Real.log (p0 : ℝ) - Real.log 32 - Real.log (Bbox x p0 : ℝ) := by
      have h32pos : (0 : ℝ) < 32 * (Bbox x p0 : ℝ) := by positivity
      rw [Real.log_div (ne_of_gt hp0pos) (by positivity)]
      rw [Real.log_mul (by norm_num : (32 : ℝ) ≠ 0) (ne_of_gt hBpos)]
      ring
    rw [hlogarg] at hloglt
    have hlog32le : Real.log 32 ≤ 5 * Real.log 2 := by
      have h32 : (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
      rw [h32, Real.log_pow]; push_cast; ring_nf; rfl
    have hBle := log_Bbox_upper hs hp0
    linarith [hloglt, hlog32le, hBle]
  -- exact logK formula
  have hlogK_eq : Real.log K =
      (l : ℝ) * gammaOf x p0 * L x + (l : ℝ) * Real.log 2 + epsStar * L x - x := by
    dsimp [K]
    unfold coeffK
    have hDpos : 0 < Dstar x := by unfold Dstar; exact Real.rpow_pos_of_pos hx0 _
    have heta_pos : 0 < eta x := by unfold eta; exact Real.exp_pos _
    have h2p0pos : (0 : ℝ) < 2 * (p0 : ℝ) := by
      have : (2 : ℝ) ≤ (p0 : ℝ) := by exact_mod_cast hp0ge2
      linarith
    rw [Real.log_mul (by positivity) (ne_of_gt heta_pos)]
    rw [Real.log_mul (by positivity) (ne_of_gt hDpos)]
    rw [Real.log_pow]
    have hlogD : Real.log (Dstar x) = epsStar * L x := by
      unfold Dstar epsStar; rw [Real.log_rpow hx0]; rfl
    have hlogeta : Real.log (eta x) = -x := by
      unfold eta; rw [Real.log_exp]
    have hlognum : Real.log (2 * (p0 : ℝ)) =
        gammaOf x p0 * L x + Real.log 2 := by
      have hlogp0 : Real.log (p0 : ℝ) = gammaOf x p0 * L x := by
        unfold gammaOf; field_simp [ne_of_gt hLpos]
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt (by linarith : (0 : ℝ) < (p0 : ℝ))), hlogp0]
      ring
    rw [hlognum, hlogD, hlogeta]
    ring
  -- combine to y lower bound
  have hl_le : (l : ℝ) ≤ 2 * x / L x :=
    sample_l_le hs hp0 hγhi hl_n
  have hl_log2_le : (l : ℝ) * Real.log 2 ≤ 2 * x / L x := by
    have h1 : (l : ℝ) * Real.log 2 ≤ (l : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2le (by positivity)
    -- l≤2x/L => l*1≤2x/L
    have hxLpos : 0 < L x := hLpos
    have hl_le' : (l : ℝ) ≤ 2 * x / L x := hl_le
    linarith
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
  have hlogK_ge1 : L x - epsStar * L x - 7 * Real.log 2 ≤ Real.log K := hlogK_gt
  have hlogK_eq' : Real.log K =
      (l : ℝ) * gammaOf x p0 * L x + (l : ℝ) * Real.log 2 + epsStar * L x - x := hlogK_eq
  have hεL : epsStar * L x ≤ (1 / 1000 : ℝ) * L x := by
    have he : epsStar ≤ 1 / 1000 := by unfold epsStar; norm_num
    have := mul_le_mul_of_nonneg_right he (le_of_lt hLpos)
    linarith
  have h7log2 : 7 * Real.log 2 ≤ 7 := by linarith [hlog2le]
  have hxpos := hx0
  have hLnonneg : 0 ≤ L x := le_of_lt hLpos
  have hγnn : 0 ≤ gammaOf x p0 := by
    have h := hγlo; unfold delta at h; norm_num at h; linarith
  have hlpos : 0 ≤ (l : ℝ) * gammaOf x p0 * L x / x := by
    apply div_nonneg _ (le_of_lt hx0)
    apply mul_nonneg (mul_nonneg (Nat.cast_nonneg l) hγnn) (le_of_lt hLpos)
  -- derive inequality directly
  have hmain_ineq : (0.99 : ℝ) * x ≤ (l : ℝ) * gammaOf x p0 * L x := by
    have h1 : (l : ℝ) * gammaOf x p0 * L x ≥ x + L x - epsStar * L x - 7 * Real.log 2 - epsStar * L x - (l : ℝ) * Real.log 2 := by
      linarith [hlogK_ge1, hlogK_eq']
    have hllog2_le_x : (l : ℝ) * Real.log 2 ≤ 2 * (1 / 1000000000 : ℝ) * x := by
      have h2xL : 2 * x / L x ≤ 2 * ((1 / 1000000000 : ℝ) * x) := by
        calc 2 * x / L x = 2 * (x / L x) := by ring
          _ ≤ 2 * ((1 / 1000000000 : ℝ) * x) :=
              mul_le_mul_of_nonneg_left hxL_le (by norm_num)
      linarith [hl_log2_le, h2xL]
    have hLbig' : (1 / 2 : ℝ) * L x ≥ 500000000 := by linarith [hLbig]
    have hLterm : epsStar * L x + epsStar * L x + 7 * Real.log 2 ≤ (1 / 100 : ℝ) * x := by
      have hxbig := hs.x_ge_billion
      -- 2 eps L ≤ 2*(1/1000)L = L/500; need ≤? x/100 huge
      have hLxsmall : L x ≤ (4 / 1000000000 : ℝ) * x := hL_le_x
      have heps2 : 2 * (epsStar * L x) ≤ (2 / 1000 : ℝ) * L x := by
        have := mul_le_mul_of_nonneg_right (show epsStar ≤ 1/1000 by unfold epsStar; norm_num) (le_of_lt hLpos)
        linarith
      have hLsmallx : (2 / 1000 : ℝ) * L x ≤ (2 / 1000) * ((4 / 1000000000 : ℝ) * x) :=
        mul_le_mul_of_nonneg_left hLxsmall (by norm_num)
      have h7 : 7 * Real.log 2 ≤ (1 / 100 : ℝ) * x / 2 := by
        have hxbig2 := hs.x_ge_billion
        have : (7 : ℝ) ≤ (1 / 200 : ℝ) * x := by nlinarith [hs.x_ge_billion]
        linarith [hlog2le]
      nlinarith [heps2, hLsmallx, h7, hx0]
    have hrest : 2 * (1 / 1000000000 : ℝ) * x ≤ (1 / 100 : ℝ) * x := by
      nlinarith [hx0]
    nlinarith [h1, hllog2_le_x, hLterm, hrest, hLnonneg, hx0]
  have hdiv : (0.99 : ℝ) ≤ ((l : ℝ) * gammaOf x p0 * L x) / x := by
    rw [le_div_iff₀ hx0]
    linarith [hmain_ineq]
  have h0 : ((l : ℝ) * gammaOf x p0 * L x) / x =
      (l : ℝ) * gammaOf x p0 * L x / x := rfl
  -- target is exactly same
  linarith [hdiv]

end

end P312III
