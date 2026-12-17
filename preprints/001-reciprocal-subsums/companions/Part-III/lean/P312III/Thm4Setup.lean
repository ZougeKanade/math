import P312III.Thm4Analytic8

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

lemma Bbox_lt_p0 {x : ℝ} {p0 : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ)) : Bbox x p0 < p0 := by
  have hx0 := hs.x_pos
  have hLbig := hs.hL_big
  have hLpos := hs.L_pos
  have hlogp0 : Real.log (p0 : ℝ) = gammaOf x p0 * L x := by
    unfold gammaOf; field_simp [ne_of_gt hLpos]
  have hp0pos : (0 : ℝ) < (p0 : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hp0
  have hγpos : 0 < gammaOf x p0 := by
    have hp0gt1 : (1 : ℝ) < (p0 : ℝ) := by
      have hx1 := hs.x_ge_one
      have hle : x ≤ x ^ (2 - delta) := by
        have h := Real.rpow_le_rpow_of_exponent_le hx1
          (show (1 : ℝ) ≤ 2 - delta by unfold delta; norm_num)
        simpa using h
      have hx := hs.hx_big
      linarith
    have hlogpos : 0 < Real.log (p0 : ℝ) := Real.log_pos hp0gt1
    unfold gammaOf; exact div_pos hlogpos hLpos
  have hLB := log_Bbox_upper hs hp0
  have hBge := Bbox_ge_one hs hp0
  have hBpos : (0 : ℝ) < (Bbox x p0 : ℝ) := lt_of_lt_of_le zero_lt_one hBge
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlt : Real.log (Bbox x p0 : ℝ) < Real.log (p0 : ℝ) := by
    have hε : epsStar ≤ 1 / 2 := by unfold epsStar; norm_num
    have h1 : epsStar * L x ≤ L x / 2 := by
      have := mul_le_mul_of_nonneg_right hε (le_of_lt hLpos)
      linarith
    have h2 : 2 * Real.log 2 ≤ 2 := by linarith
    have hLbig' := hLbig
    linarith
  have hp0posR := hp0pos
  have hlt' : (Bbox x p0 : ℝ) < (p0 : ℝ) := by
    by_contra hnot
    have hle : (p0 : ℝ) ≤ (Bbox x p0 : ℝ) := le_of_not_gt hnot
    have hlogmono := Real.log_le_log hp0posR hle
    linarith
  exact_mod_cast hlt'

lemma p0_ge_16 {x : ℝ} {p0 : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ)) : 16 ≤ p0 := by
  have hx1 := hs.x_ge_one
  have hxbig := hs.hx_big
  have hle : x ≤ x ^ (2 - delta) := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1
      (show (1 : ℝ) ≤ 2 - delta by unfold delta; norm_num)
    simpa using h
  have h16 : (16 : ℝ) ≤ (p0 : ℝ) := by linarith
  exact_mod_cast h16

lemma p0_log_ge {x : ℝ} {p0 : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ)) :
    (3 / 2 : ℝ) * L x ≤ Real.log (p0 : ℝ) := by
  have hx0 := hs.x_pos
  have hle := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hp0
  rw [Real.log_rpow hx0] at hle
  have hre : Real.log x = L x := rfl
  have hle2 : (2 - delta) * L x ≤ Real.log (p0 : ℝ) := by
    simpa [hre] using hle
  unfold delta at hle2
  have hLbig := hs.hL_big
  nlinarith [hLbig, hle2]

lemma rStart_pow_le {p0 B : ℕ} (hB : 0 < B) (hp0 : 2 ≤ p0)
    (h2B : 2 * B ≤ p0 - 1) :
    2 * 2 ^ (rStart p0 B) * B ≤ p0 := by
  have hBne : B ≠ 0 := Nat.pos_iff_ne_zero.mp hB
  unfold rStart
  rw [if_neg hBne]
  set m := (p0 - 1) / (2 * B)
  have hmpos : 0 < m := Nat.div_pos h2B (by positivity)
  have hmlog : 2 ^ (Nat.log 2 m) ≤ m := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hmpos)
  have hle_m : m * (2 * B) ≤ p0 - 1 := by
    have := Nat.div_mul_le_self (p0 - 1) (2 * B)
    simpa [m, mul_comm] using this
  calc 2 * 2 ^ (Nat.log 2 m) * B
      = (2 ^ (Nat.log 2 m) * B) * 2 := by ring
    _ ≤ (m * B) * 2 := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_right hmlog (by positivity)
    _ = m * (2 * B) := by ring
    _ ≤ p0 - 1 := hle_m
    _ ≤ p0 := Nat.sub_le _ _

lemma rStart_pow_gt {p0 B : ℕ} (hB : 0 < B) (hp0 : 2 ≤ p0)
    (h2B : 2 * B ≤ p0 - 1) :
    (p0 : ℝ) - 1 < 4 * (B : ℝ) * (2 : ℝ) ^ (rStart p0 B) := by
  have hBne : B ≠ 0 := Nat.pos_iff_ne_zero.mp hB
  unfold rStart
  rw [if_neg hBne]
  set m := (p0 - 1) / (2 * B)
  have hmpos : 0 < m := Nat.div_pos h2B (by positivity)
  have hmlt : m < 2 ^ (Nat.log 2 m + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
  have hm1 : m + 1 ≤ 2 ^ (Nat.log 2 m + 1) := hmlt
  have hdiv_lt : p0 - 1 < 2 * B * (m + 1) := by
    have hmod := Nat.div_add_mod (p0 - 1) (2 * B)
    have hrem := Nat.mod_lt (p0 - 1) (by positivity : 0 < 2 * B)
    have hmod' : m * (2 * B) + (p0 - 1) % (2 * B) = p0 - 1 := by
      have h := hmod
      rw [Nat.mul_comm] at h
      simpa [m] using h
    have hcomm : (m + 1) * (2 * B) = m * (2 * B) + 2 * B := by ring
    have hcomm2 : 2 * B * (m + 1) = (m + 1) * (2 * B) := by ring
    omega
  have hnat : p0 - 1 < 2 * B * (2 ^ (Nat.log 2 m + 1)) := by
    calc p0 - 1 < 2 * B * (m + 1) := hdiv_lt
      _ ≤ 2 * B * (2 ^ (Nat.log 2 m + 1)) :=
          Nat.mul_le_mul_left (2 * B) hm1
  have hnat2 : p0 - 1 < 4 * B * 2 ^ (Nat.log 2 m) := by
    calc p0 - 1 < 2 * B * (2 ^ (Nat.log 2 m + 1)) := hnat
      _ = 4 * B * 2 ^ (Nat.log 2 m) := by
          rw [pow_succ]; ring
  have hcast : ((p0 - 1 : ℕ) : ℝ) < ((4 * B * 2 ^ (Nat.log 2 m) : ℕ) : ℝ) := by
    exact_mod_cast hnat2
  push_cast at hcast
  have hsub : ((p0 - 1 : ℕ) : ℝ) = (p0 : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p0)]; norm_num
  rw [hsub] at hcast
  exact hcast

lemma Tzero_lt_pow_rStart {x : ℝ} {p0 B : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ)) (hBpos : 0 < Bbox x p0)
    (h2B : 2 * Bbox x p0 ≤ p0 - 1) :
    Tzero x < 2 ^ (rStart p0 (Bbox x p0)) := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hLbig := hs.hL_big
  have hp0log := p0_log_ge hs hp0
  set B := Bbox x p0
  set r := rStart p0 B
  have hmlt : (p0 : ℝ) - 1 < 4 * (B : ℝ) * (2 : ℝ) ^ r :=
    rStart_pow_gt hBpos (by omega) h2B
  -- lower bound on log of `(p0-1)/(4B)`
  have hp0_ge2 : (2 : ℝ) ≤ (p0 : ℝ) := by
    have := p0_ge_16 hs hp0
    exact_mod_cast (show 2 ≤ p0 by omega)
  have hlogB := log_Bbox_upper hs hp0
  have hlogp0_ge := hp0log
  -- r log 2 > L - eps L - 5 log2
  have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hBpos
  have hp0posR : (0 : ℝ) < (p0 : ℝ) := by linarith
  have hBneR : (B : ℝ) ≠ 0 := ne_of_gt hBposR
  have hmlog_ge : Real.log ((p0 : ℝ) - 1) <
      Real.log (4 * (B : ℝ) * (2 : ℝ) ^ r) :=
    Real.log_lt_log (by linarith) hmlt
  have hlog4Bpow : Real.log (4 * (B : ℝ) * (2 : ℝ) ^ r) =
      Real.log 4 + Real.log (B : ℝ) + (r : ℝ) * Real.log 2 := by
    have h4pos : (0 : ℝ) < 4 := by norm_num
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hBneR]
    rw [Real.log_pow]
  rw [hlog4Bpow] at hmlog_ge
  have hp0m1 : (p0 : ℝ) / 2 ≤ (p0 : ℝ) - 1 := by linarith
  have hloghalf_le : Real.log ((p0 : ℝ) / 2) ≤ Real.log ((p0 : ℝ) - 1) :=
    Real.log_le_log (by positivity) hp0m1
  have hloghalf : Real.log ((p0 : ℝ) / 2) =
      Real.log (p0 : ℝ) - Real.log 2 := by
    rw [Real.log_div (ne_of_gt hp0posR) (by norm_num : (2 : ℝ) ≠ 0)]
  have hlogmass : Real.log (p0 : ℝ) - Real.log 2 ≤
      Real.log 4 + Real.log (B : ℝ) + (r : ℝ) * Real.log 2 := by
    linarith
  have hlogB_le := hlogB
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog4le : Real.log 4 ≤ 2 := by
    have h4eq : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4eq, Real.log_pow]
    push_cast
    nlinarith [hlog2le]
  have hrlog_gt : L x - epsStar * L x - 5 ≤ (r : ℝ) * Real.log 2 := by
    have hBle : Real.log (B : ℝ) ≤
        Real.log (p0 : ℝ) - L x + epsStar * L x + 2 * Real.log 2 := by
      have h := hlogB
      rwa [show (B : ℝ) = (Bbox x p0 : ℝ) from rfl] at h
    have h4le : Real.log 4 ≤ 2 := hlog4le
    have h2le : Real.log 2 ≤ 1 := hlog2le
    linarith [hlogmass, hBle, h4le, h2le]
  have hlogT_bounds := log_Tzero_bounds hs
  have hlogT_lt : Real.log (Tzero x : ℝ) < Real.log (((2 ^ r : ℕ)) : ℝ) := by
    have hpowcast : (((2 ^ r : ℕ)) : ℝ) = (2 : ℝ) ^ r := by push_cast; rfl
    rw [hpowcast, Real.log_pow]
    have hepsL : epsStar * L x ≤ (1 / 1000 : ℝ) * L x := by
      have he : epsStar ≤ 1 / 1000 := by unfold epsStar; norm_num
      have := mul_le_mul_of_nonneg_right he (le_of_lt hLpos)
      linarith
    have hA : ((1 - delta) / 2) * L x ≤ (1 / 2 : ℝ) * L x := by
      have hd : 0 ≤ delta := le_of_lt delta_pos
      nlinarith [hLpos]
    have hLbig' := hLbig
    linarith [hlogT_bounds.2, hA, hrlog_gt, hepsL]
  have hTpos : (0 : ℝ) < (Tzero x : ℝ) := by
    exact_mod_cast Tzero_pos hx0
  have hpowpos : (0 : ℝ) < (((2 ^ r : ℕ)) : ℝ) := by positivity
  have hlt : (Tzero x : ℝ) < (((2 ^ r : ℕ)) : ℝ) :=
    (Real.log_lt_log_iff hTpos hpowpos).mp hlogT_lt
  exact_mod_cast hlt

lemma rEnd_pow {x : ℝ} {p0 l : ℕ} :
    Nat.ceil (coeffK x p0 l) ≤ 2 ^ (rEnd x p0 l) := by
  unfold rEnd
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.ceil (coeffK x p0 l))
  exact le_of_lt h

lemma frontSize_pow_gt {x : ℝ} {p0 l : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ)) (hl1 : 1 ≤ l) :
    (2 * p0) ^ (l - frontSize x l) < p0 ^ frontSize x l := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hL1 := hs.L_ge_one
  have hlogp0_ge := p0_log_ge hs hp0
  have hLbig := hs.hL_big
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hposp0 : (0 : ℝ) < (p0 : ℝ) := by
    have hx1 := hs.x_ge_one
    have hle : x ≤ x ^ (2 - delta) := by
      have h := Real.rpow_le_rpow_of_exponent_le hx1
        (show (1 : ℝ) ≤ 2 - delta by unfold delta; norm_num)
      simpa using h
    have hx := hs.hx_big
    linarith
  have hfl : frontSize x l ≤ l := frontSize_le_l (by linarith) hl1
  have hk1 : 1 ≤ Nat.ceil ((l : ℝ) / L x) := by
    have hc : 0 < Nat.ceil ((l : ℝ) / L x) :=
      Nat.ceil_pos.mpr (div_pos hlpos hLpos)
    omega
  have hfloor_ge : (l : ℝ) / 2 - 1 / 2 ≤ ((l / 2 : ℕ) : ℝ) := by
    have h := Nat.div_add_mod l 2
    have hcast_nat : 2 * (l / 2) + l % 2 = l := by
      have h' := h; omega
    have hcast : 2 * ((l / 2 : ℕ) : ℝ) + ((l % 2 : ℕ) : ℝ) = (l : ℝ) := by
      exact_mod_cast hcast_nat
    have hmod : ((l % 2 : ℕ) : ℝ) ≤ 1 := by
      have hm := Nat.mod_lt l (by norm_num : 0 < 2)
      have : l % 2 ≤ 1 := by omega
      exact_mod_cast this
    linarith
  have hceil_ge : (l : ℝ) / L x ≤ (Nat.ceil ((l : ℝ) / L x) : ℝ) := Nat.le_ceil _
  have hf_eq : (frontSize x l : ℝ) = ((l / 2 : ℕ) : ℝ) +
      (Nat.ceil ((l : ℝ) / L x) : ℝ) := by
    unfold frontSize; push_cast; ring
  set F : ℝ := (frontSize x l : ℝ)
  have h2F_ge : 2 * F - (l : ℝ) ≥ 1 := by
    have hFexpr : F = ((l / 2 : ℕ) : ℝ) +
        (Nat.ceil ((l : ℝ) / L x) : ℝ) := hf_eq
    have hkR : (1 : ℝ) ≤ (Nat.ceil ((l : ℝ) / L x) : ℝ) := by exact_mod_cast hk1
    linarith
  have h2F_ge2 : 2 * F - (l : ℝ) ≥ 2 * ((l : ℝ) / L x) - 1 := by
    have hFexpr : F = ((l / 2 : ℕ) : ℝ) +
        (Nat.ceil ((l : ℝ) / L x) : ℝ) := hf_eq
    linarith
  have h2fl_ge : (l : ℝ) / L x ≤ 2 * F - (l : ℝ) := by
    by_cases hle : (l : ℝ) ≤ L x
    · have hdiv_le1 : (l : ℝ) / L x ≤ 1 := by
        rw [div_le_one hLpos]; exact hle
      linarith
    · have hge1 : 1 ≤ (l : ℝ) / L x := by
        rw [le_div_iff₀ hLpos]; linarith [lt_of_not_ge hle]
      linarith
  have hlogp0_large : (l : ℝ) < ((l : ℝ) / L x) * Real.log (p0 : ℝ) := by
    have hlogmul := mul_le_mul_of_nonneg_left hlogp0_ge (by positivity : (0 : ℝ) ≤ (l : ℝ) / L x)
    have hLcancel : ((l : ℝ) / L x) * ((3 / 2 : ℝ) * L x) = (3 / 2 : ℝ) * (l : ℝ) := by
      field_simp [ne_of_gt hLpos]
    linarith
  have hmul_le : ((l : ℝ) / L x) * Real.log (p0 : ℝ) ≤
      (2 * F - (l : ℝ)) * Real.log (p0 : ℝ) :=
    mul_le_mul_of_nonneg_right h2fl_ge (le_of_lt (by linarith [hlogp0_ge, hLpos] : 0 < Real.log (p0 : ℝ)))
  have hlogpos : 0 < Real.log (p0 : ℝ) := by linarith [hlogp0_ge, hLpos]
  have hstrict : ((l : ℝ) - F) < (2 * F - (l : ℝ)) * Real.log (p0 : ℝ) := by
    have hFnonneg : 0 ≤ F := by
      dsimp [F]
      positivity
    have hlF_le : ((l : ℝ) - F) ≤ (l : ℝ) := by linarith
    linarith
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog2p : Real.log (2 * (p0 : ℝ)) = Real.log 2 + Real.log (p0 : ℝ) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hposp0)]
  have hcast_sub : ((l - frontSize x l : ℕ) : ℝ) = (l : ℝ) - F := by
    rw [Nat.cast_sub hfl]
  have hp0nat : 0 < p0 := by exact_mod_cast hposp0
  have hNpos : 0 < p0 ^ frontSize x l := pow_pos hp0nat _
  have hDpos : 0 < (2 * p0) ^ (l - frontSize x l) := pow_pos (by omega) _
  have hlog : Real.log (((2 * p0) ^ (l - frontSize x l) : ℕ) : ℝ) <
      Real.log ((p0 ^ frontSize x l : ℕ) : ℝ) := by
    push_cast
    rw [Real.log_pow, Real.log_pow, hlog2p, hcast_sub]
    have hFnonneg : 0 ≤ F := by dsimp [F]; positivity
    have h1 : ((l : ℝ) - F) * (Real.log 2 + Real.log (p0 : ℝ)) ≤
        ((l : ℝ) - F) * (1 + Real.log (p0 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      linarith
    have h2 : ((l : ℝ) - F) * (1 + Real.log (p0 : ℝ)) =
        ((l : ℝ) - F) * Real.log (p0 : ℝ) + ((l : ℝ) - F) := by ring
    have h3 : F * Real.log (p0 : ℝ) =
        ((l : ℝ) - F) * Real.log (p0 : ℝ) + (2 * F - (l : ℝ)) * Real.log (p0 : ℝ) := by ring
    linarith
  exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast hDpos) (by exact_mod_cast hNpos)).mp hlog

end

end P312III
