import P312III.Thm4Analytic3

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

/-! ## Small error helpers -/

lemma inv_L_le {x : ℝ} (hs : AnalyticSmall x) : 1 / L x ≤ 1 / 1000000000 := by
  have hL := hs.hL_big
  have hpos := hs.L_pos
  rw [one_div_le_one_div hpos (by norm_num)]
  exact hL

lemma L_div_x_le {x : ℝ} (hs : AnalyticSmall x) : L x / x ≤ 4 / 1000000000 := by
  have hx0 := hs.x_pos
  have hsq := hs.x_ge_L_sq_div
  have hL := hs.L_ge_billion
  rw [div_le_iff₀ hx0]
  -- L ≤ (4/1e9) x since L^2/4 ≤ x and L ≥ 1e9
  have hLle : L x ≤ (L x) ^ 2 / 1000000000 := by
    have : (1 : ℝ) ≤ L x / 1000000000 := by linarith
    nlinarith [hs.L_pos]
  have h4 : (4 / 1000000000 : ℝ) * x ≥ (L x) ^ 2 / 1000000000 := by
    nlinarith [hsq]
  linarith

lemma logL_div_L_le {x : ℝ} (hs : AnalyticSmall x) :
    Real.log (L x) / L x ≤ 1 / 1000000000 := by
  have h := hs.logL_le
  have hpos := hs.L_pos
  rw [div_le_iff₀ hpos]
  nlinarith [h, hpos]

lemma inv_x_le {x : ℝ} (hs : AnalyticSmall x) : 1 / x ≤ 1 / 1000000000 := by
  have hx := hs.x_ge_billion
  have hx0 := hs.x_pos
  rw [one_div_le_one_div hx0 (by norm_num)]
  exact hx

lemma smaxBound_pos {B p0 : ℕ} (hB : 0 < B) (hp0 : 0 < p0) :
    0 < smaxBound B p0 := by
  unfold smaxBound
  have h1 : (0 : ℝ) < 200000 * (B : ℝ) ^ 4 / (p0 : ℝ) := by
    have : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have : (0 : ℝ) < (p0 : ℝ) := by exact_mod_cast hp0
    positivity
  have h2 : (0 : ℝ) ≤ 1000 * (B : ℝ) ^ 2 * (1 + Real.log (2 * (B : ℝ) + 2)) := by
    have hBnn : (0 : ℝ) ≤ (B : ℝ) := by positivity
    have hlog : (0 : ℝ) ≤ 1 + Real.log (2 * (B : ℝ) + 2) := by
      have hle : (1 : ℝ) ≤ 2 * (B : ℝ) + 2 := by linarith
      have := Real.log_nonneg hle
      linarith
    positivity
  linarith

lemma ravgBound_pos {F : Finset ℕ} {B p0 Qhi T0 : ℕ} (hFne : F.Nonempty)
    (hp0 : 1 < p0) (hB : 0 < B) :
    0 < ravgBound F B p0 Qhi T0 := by
  unfold ravgBound
  have hp0pos : (0 : ℝ) < (p0 : ℝ) := by
    have h1 : (1 : ℝ) < (p0 : ℝ) := by exact_mod_cast hp0
    linarith
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have h1 : (0 : ℝ) < 24 * (B : ℝ) ^ 2 / (p0 : ℝ) := by positivity
  have hFcardpos : (0 : ℝ) < (F.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hFne
  have hT : (0 : ℝ) ≤ (T0 : ℝ) := by positivity
  have hlogp0 : (0 : ℝ) < Real.log (p0 : ℝ) := by
    apply Real.log_pos
    exact_mod_cast hp0
  have hlogarg : (0 : ℝ) ≤ Real.log (2 * (Qhi : ℝ) * (T0 : ℝ) + 1) := by
    apply Real.log_nonneg
    have hQ : (0 : ℝ) ≤ (Qhi : ℝ) := by positivity
    nlinarith
  have h2 : (0 : ℝ) ≤ 6 * (B : ℝ) *
      (1 / (T0 : ℝ) +
        9 * (T0 : ℝ) *
          (Real.log (2 * (Qhi : ℝ) * (T0 : ℝ) + 1) / Real.log (p0 : ℝ)) /
            (F.card : ℝ)) := by
    have hA : (0 : ℝ) ≤ 6 * (B : ℝ) := by positivity
    have hinner : (0 : ℝ) ≤ 1 / (T0 : ℝ) +
        9 * (T0 : ℝ) *
          (Real.log (2 * (Qhi : ℝ) * (T0 : ℝ) + 1) / Real.log (p0 : ℝ)) /
            (F.card : ℝ) := by
      apply add_nonneg
      · positivity
      · apply div_nonneg (mul_nonneg (by positivity) _) (le_of_lt hFcardpos)
        exact div_nonneg hlogarg (le_of_lt hlogp0)
    exact mul_nonneg hA hinner
  linarith

/-! ## The multiplier factor -/

lemma log_multBound_le {x : ℝ} {p0 l r : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ))
    (hlx : (l : ℝ) ≤ x) (hr1 : 1 ≤ r)
    (hz2 : (r : ℝ) * Real.log 2 / x ≤
      max 0 ((l : ℝ) * gammaOf x p0 * L x / x - 1) + 1 / 1000000) :
    Real.log ((2 * lmultBound x p0 l r + 1 : ℕ) : ℝ) ≤
      (max 0 ((l : ℝ) * gammaOf x p0 * L x / x - 1) -
          (r : ℝ) * Real.log 2 / x) * x +
        (l : ℝ) * Real.log 2 + epsStar * L x + Real.log 5 +
          (1 / 1000000 : ℝ) * x := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hL1 := hs.L_ge_one
  have hlogp0 : Real.log (p0 : ℝ) = gammaOf x p0 * L x := by
    unfold gammaOf; field_simp [ne_of_gt hLpos]
  have hp0pos : (0 : ℝ) < (p0 : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hp0
  have hp0gt1 : (1 : ℝ) < (p0 : ℝ) := by
    have hpow : x ≤ x ^ (2 - delta) := by
      have h := Real.rpow_le_rpow_of_exponent_le (hs.x_ge_one)
        (show (1 : ℝ) ≤ 2 - delta by unfold delta; norm_num)
      simpa using h
    have hx := hs.hx_big
    linarith
  -- log of K
  have hDpos : 0 < Dstar x := by unfold Dstar; exact Real.rpow_pos_of_pos hx0 _
  have heta_pos : 0 < eta x := by unfold eta; exact Real.exp_pos _
  have hKpos : 0 < coeffK x p0 l := by
    unfold coeffK
    have : (0 : ℝ) < (2 * (p0 : ℝ)) ^ l := by positivity
    positivity
  have hlogK : Real.log (coeffK x p0 l) =
      (l : ℝ) * Real.log (2 * (p0 : ℝ)) + epsStar * L x - x := by
    unfold coeffK
    have h2p0pos : (0 : ℝ) < 2 * (p0 : ℝ) := by positivity
    rw [Real.log_mul (by positivity) (ne_of_gt heta_pos)]
    rw [Real.log_mul (by positivity) (ne_of_gt hDpos)]
    rw [Real.log_pow]
    have hlogD : Real.log (Dstar x) = epsStar * L x := by
      unfold Dstar epsStar
      rw [Real.log_rpow hx0]
      rfl
    have hlogeta : Real.log (eta x) = -x := by
      unfold eta
      rw [Real.log_exp]
    rw [hlogD, hlogeta]
    ring
  have hlognum : Real.log (2 * (p0 : ℝ)) = gammaOf x p0 * L x + Real.log 2 := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hp0pos), hlogp0]
    ring
  -- Let a = Lmult, and write a ≤ K/2^r + 1
  set K : ℝ := coeffK x p0 l
  set t : ℝ := Real.log K - (r : ℝ) * Real.log 2
  have hpow2pos : (0 : ℝ) < ((2 : ℝ) ^ r) := by positivity
  have hKdiv : K / ((2 : ℝ) ^ r) = Real.exp t := by
    have hexp : Real.exp t = Real.exp (Real.log K) / Real.exp ((r : ℝ) * Real.log 2) := by
      dsimp [t]; rw [Real.exp_sub]
    rw [hexp, Real.exp_log hKpos]
    have h2r : Real.exp ((r : ℝ) * Real.log 2) = (2 : ℝ) ^ r := by
      have hrew : (r : ℝ) * Real.log 2 = (r : ℕ) * Real.log 2 := by push_cast; ring
      rw [hrew, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [h2r]
  have ht_le : t ≤ (max 0 ((l : ℝ) * gammaOf x p0 * L x / x - 1) -
      (r : ℝ) * Real.log 2 / x) * x + (l : ℝ) * Real.log 2 + epsStar * L x := by
    have hlogKexp : Real.log K =
        (l : ℝ) * (gammaOf x p0 * L x + Real.log 2) + epsStar * L x - x := by
      rw [hlogK, hlognum]
    dsimp [t]
    rw [hlogKexp]
    have hlγL : (l : ℝ) * gammaOf x p0 * L x =
        ((l : ℝ) * gammaOf x p0 * L x / x) * x := by
      field_simp [ne_of_gt hx0]
    have hy_le_max : ((l : ℝ) * gammaOf x p0 * L x / x - 1) ≤
        max 0 ((l : ℝ) * gammaOf x p0 * L x / x - 1) := le_max_right _ _
    have hzx : (r : ℝ) * Real.log 2 = ((r : ℝ) * Real.log 2 / x) * x := by
      field_simp [ne_of_gt hx0]
    have h1 : (l : ℝ) * gammaOf x p0 * L x - x ≤
        max 0 ((l : ℝ) * gammaOf x p0 * L x / x - 1) * x := by
      have hm := mul_le_mul_of_nonneg_right hy_le_max (le_of_lt hx0)
      have heq : (((l : ℝ) * gammaOf x p0 * L x / x) - 1) * x =
          (l : ℝ) * gammaOf x p0 * L x - x := by
        field_simp [ne_of_gt hx0]
      linarith
    linarith
  -- log bound on 2 ceil(exp t)+1
  set a : ℕ := lmultBound x p0 l r
  have ha_le : (a : ℝ) ≤ K / ((2 : ℝ) ^ r) + 1 := by
    have hceil : (a : ℝ) ≤ coeffK x p0 l / ((2 ^ r : ℕ) : ℝ) + 1 := by
      dsimp [a]
      unfold lmultBound
      have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ coeffK x p0 l / ((2 ^ r : ℕ) : ℝ) by
        have : (0 : ℝ) < (2 ^ r : ℕ) := by positivity
        positivity)
      linarith
    have hcast2 : ((2 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ r := by push_cast; rfl
    rw [hcast2] at hceil
    simpa [K] using hceil
  have ha_pos : (0 : ℝ) < (2 * a + 1 : ℕ) := by positivity
  have hlogleft : Real.log ((2 * lmultBound x p0 l r + 1 : ℕ) : ℝ) =
      Real.log (2 * (a : ℝ) + 1) := by
    dsimp [a]
    push_cast
    ring_nf
  rw [hlogleft]
  have hle_arg : 2 * (a : ℝ) + 1 ≤ 2 * Real.exp t + 3 := by
    have : (a : ℝ) ≤ Real.exp t + 1 := by
      have := ha_le
      rwa [hKdiv] at this
    linarith
  have hargpos : 0 < 2 * (a : ℝ) + 1 := by positivity
  have harg2pos : 0 < 2 * Real.exp t + 3 := by positivity
  have hlogle := Real.log_le_log hargpos hle_arg
  -- case split on sign of t
  by_cases ht : 0 ≤ t
  · have hle5 : 2 * Real.exp t + 3 ≤ 5 * Real.exp t := by
      have := Real.one_le_exp ht
      nlinarith
    have hlog5 : Real.log (5 * Real.exp t) = Real.log 5 + t := by
      rw [Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) (ne_of_gt (Real.exp_pos t)), Real.log_exp]
    have hstep : Real.log (2 * Real.exp t + 3) ≤ Real.log 5 + t := by
      have h := Real.log_le_log harg2pos hle5
      rwa [hlog5] at h
    have hzneg : ((r : ℝ) * Real.log 2 / x) ≤
        max 0 ((l : ℝ) * gammaOf x p0 * L x / x - 1) + 1 / 1000000 := hz2
    have hmul := mul_le_mul_of_nonneg_right hzneg (le_of_lt hx0)
    have hzx : ((r : ℝ) * Real.log 2 / x) * x = (r : ℝ) * Real.log 2 := by
      field_simp [ne_of_gt hx0]
    have hgoal_t : t ≤ (max 0 ((l : ℝ) * gammaOf x p0 * L x / x - 1) -
        (r : ℝ) * Real.log 2 / x) * x + (l : ℝ) * Real.log 2 + epsStar * L x
        + (1 / 1000000 : ℝ) * x := by
      have hmaxx : max 0 ((l : ℝ) * gammaOf x p0 * L x / x - 1) * x =
          (max 0 ((l : ℝ) * gammaOf x p0 * L x / x - 1)) * x := rfl
      have hrhs : (max 0 ((l : ℝ) * gammaOf x p0 * L x / x - 1) -
          (r : ℝ) * Real.log 2 / x) * x =
          max 0 ((l : ℝ) * gammaOf x p0 * L x / x - 1) * x - (r : ℝ) * Real.log 2 := by
        rw [sub_mul, hzx]
      rw [hrhs]
      linarith
    have hfin := le_trans hlogle hstep
    linarith
  · -- t < 0
    have htneg : t < 0 := lt_of_not_ge ht
    have hexp_le1 : Real.exp t < 1 := by
      have := Real.exp_lt_exp.mpr htneg
      simpa using this
    have hstep : Real.log (2 * Real.exp t + 3) ≤ Real.log 5 := by
      apply Real.log_le_log harg2pos
      linarith
    have hzneg : ((r : ℝ) * Real.log 2 / x) ≤
        max 0 ((l : ℝ) * gammaOf x p0 * L x / x - 1) + 1 / 1000000 := hz2
    have hmul := mul_le_mul_of_nonneg_right hzneg (le_of_lt hx0)
    have hzx : ((r : ℝ) * Real.log 2 / x) * x = (r : ℝ) * Real.log 2 := by
      field_simp [ne_of_gt hx0]
    have hmain : (max 0 ((l : ℝ) * gammaOf x p0 * L x / x - 1) -
        (r : ℝ) * Real.log 2 / x) * x ≥ -(1 / 1000000 : ℝ) * x := by
      have hrhs : (max 0 ((l : ℝ) * gammaOf x p0 * L x / x - 1) -
          (r : ℝ) * Real.log 2 / x) * x =
          max 0 ((l : ℝ) * gammaOf x p0 * L x / x - 1) * x - (r : ℝ) * Real.log 2 := by
        rw [sub_mul, hzx]
      rw [hrhs]
      linarith
    have hllog : 0 ≤ (l : ℝ) * Real.log 2 := by
      have hlr : (0 : ℝ) ≤ (l : ℝ) := by positivity
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      positivity
    have hepsL : 0 ≤ epsStar * L x := by unfold epsStar; positivity
    linarith

/-! ## Combinatorial block bounds -/

lemma comb_block_bound {M j B p0 : ℕ} (hj1 : 1 ≤ j) (hjM : j ≤ M)
    (hB : 0 < B) (hp0 : 0 < p0) :
    Real.log (Nat.choose M j : ℝ) +
        (j : ℝ) * Real.log ((M : ℝ) * smaxBound B p0) -
        Real.log (Nat.factorial j : ℝ) ≤
      2 * (j : ℝ) * Real.log (M : ℝ) +
        (j : ℝ) * Real.log (smaxBound B p0) -
        2 * (j : ℝ) * Real.log (j : ℝ) + 2 * (j : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hp0pos : (0 : ℝ) < (p0 : ℝ) := by exact_mod_cast hp0
  have hsmaxpos : 0 < smaxBound B p0 := smaxBound_pos hB hp0
  have hchoose := log_choose_upper (N := M) (k := j) hj1 hjM
  have hfac := (log_factorial_bounds j).1
  have hlogmul : Real.log ((M : ℝ) * smaxBound B p0) =
      Real.log (M : ℝ) + Real.log (smaxBound B p0) := by
    rw [Real.log_mul (ne_of_gt hMpos) (ne_of_gt hsmaxpos)]
  rw [hlogmul]
  nlinarith [hchoose, hfac]

/-! ## Bounds for the block size `jR` -/

lemma jR_bounds {x : ℝ} {p0 r : ℕ} (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ))
    (_hγlo : 2 - delta ≤ gammaOf x p0) :
    (2 * (r : ℝ) * Real.log 2) / (gammaOf x p0 * L x) ≤ (jR p0 r : ℝ) ∧
      (jR p0 r : ℝ) ≤
        (2 * (r : ℝ) * Real.log 2) / (gammaOf x p0 * L x) + 2 := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hL1 := hs.L_ge_one
  have hlogp0 : Real.log (p0 : ℝ) = gammaOf x p0 * L x := by
    unfold gammaOf; field_simp [ne_of_gt hLpos]
  have hp0pos : (0 : ℝ) < (p0 : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hp0
  have hp0gt1 : (1 : ℝ) < (p0 : ℝ) := by
    have hpow : x ≤ x ^ (2 - delta) := by
      have h := Real.rpow_le_rpow_of_exponent_le (hs.x_ge_one)
        (show (1 : ℝ) ≤ 2 - delta by unfold delta; norm_num)
      simpa using h
    have hx := hs.hx_big
    linarith
  have hγpos : 0 < gammaOf x p0 := by
    unfold gammaOf
    exact div_pos (Real.log_pos hp0gt1) hLpos
  have hlogp0pos : 0 < Real.log (p0 : ℝ) := by
    rw [hlogp0]; exact mul_pos hγpos hLpos
  have hp0_1 : 1 < p0 := by exact_mod_cast hp0gt1
  set j : ℕ := jR p0 r
  have hj1 : 1 ≤ j := by
    dsimp [j]; unfold jR; exact Nat.succ_le_succ (Nat.zero_le _)
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  -- N = 8 * qhi^2
  set N : ℕ := 8 * (qhiR r) ^ 2
  have hNpos : 0 < N := by dsimp [N, qhiR]; positivity
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hqhi : qhiR r = 2 ^ (r + 1) := rfl
  have hN_eq : (N : ℝ) = (2 : ℝ) ^ (2 * r + 5) := by
    dsimp [N, qhiR]
    push_cast
    have h81 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [h81, ← pow_mul, ← pow_add]
    congr 1
    omega
  have hlogN_eq : Real.log (N : ℝ) = (2 * (r : ℝ) + 5) * Real.log 2 := by
    rw [hN_eq, Real.log_pow]
    push_cast
    ring
  have hlog2nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  -- lower bound from jR_pow_gt
  have hgt := jR_pow_gt (p0 := p0) (r := r) hp0_1
  have hgtR : (N : ℝ) < ((p0 : ℝ) ^ j) := by
    dsimp [N, j]
    exact_mod_cast hgt
  have hloggt := Real.log_lt_log hNposR hgtR
  rw [hlogN_eq, Real.log_pow, hlogp0] at hloggt
  have hlogp0pos' : 0 < gammaOf x p0 * L x := by
    rwa [← hlogp0]
  have hlow : (2 * (r : ℝ) * Real.log 2) / (gammaOf x p0 * L x) ≤ (j : ℝ) := by
    rw [div_le_iff₀ hlogp0pos']
    have hge : 2 * (r : ℝ) * Real.log 2 ≤ (2 * (r : ℝ) + 5) * Real.log 2 := by
      nlinarith [hlog2nn]
    have hle := le_trans hge (le_of_lt hloggt)
    nlinarith [hlogp0pos']
  -- upper bound from jR_pow_pred_le
  have hpred := jR_pow_pred_le (p0 := p0) (r := r)
  have hpredR : ((p0 : ℝ) ^ (j - 1)) ≤ (N : ℝ) := by
    dsimp [N, j]
    exact_mod_cast hpred
  have hlogpred := Real.log_le_log (by positivity : (0 : ℝ) < ((p0 : ℝ) ^ (j - 1))) hpredR
  have hlogpowpred : Real.log ((p0 : ℝ) ^ (j - 1)) =
      ((j : ℝ) - 1) * Real.log (p0 : ℝ) := by
    rw [Real.log_pow]
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub hj1]; norm_num
    rw [hcast]
  rw [hlogpowpred, hlogp0, hlogN_eq] at hlogpred
  have hup : (j : ℝ) ≤
      (2 * (r : ℝ) * Real.log 2) / (gammaOf x p0 * L x) + 2 := by
    have hden : 0 < gammaOf x p0 * L x := hlogp0pos'
    have h1 : (j : ℝ) * (gammaOf x p0 * L x) ≤
        (2 * (r : ℝ) + 5) * Real.log 2 + gammaOf x p0 * L x := by
      nlinarith [hlogpred]
    have h2 : (5 : ℝ) * Real.log 2 ≤ gammaOf x p0 * L x := by
      have hLbig := hs.hL_big
      have hγ : 1 ≤ gammaOf x p0 := by
        have hlo := _hγlo
        unfold delta at hlo
        norm_num at hlo
        linarith
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      have hprod : (1000000000 : ℝ) ≤ gammaOf x p0 * L x := by
        calc (1000000000 : ℝ) ≤ L x := hLbig
          _ = 1 * L x := by ring
          _ ≤ gammaOf x p0 * L x :=
              mul_le_mul_of_nonneg_right hγ (le_of_lt hLpos)
      nlinarith [hprod, hlog2]
    have h3 : (j : ℝ) * (gammaOf x p0 * L x) ≤
        2 * (r : ℝ) * Real.log 2 + 2 * (gammaOf x p0 * L x) := by
      have : (2 * (r : ℝ) + 5) * Real.log 2 + gammaOf x p0 * L x ≤
          2 * (r : ℝ) * Real.log 2 + 2 * (gammaOf x p0 * L x) := by
        nlinarith [h2]
      linarith
    have hR : (2 * (r : ℝ) * Real.log 2) / (gammaOf x p0 * L x) + 2 =
        (2 * (r : ℝ) * Real.log 2 + 2 * (gammaOf x p0 * L x)) /
          (gammaOf x p0 * L x) := by
      have hDne : gammaOf x p0 * L x ≠ 0 := ne_of_gt hden
      rw [eq_div_iff hDne]
      field_simp [hDne]
    rw [hR, le_div_iff₀ hden]
    exact h3
  exact ⟨hlow, hup⟩

lemma frontSize_ge_half {x : ℝ} {l : ℕ} (hL : 0 < L x) (hl : 1 ≤ l) :
    (l : ℝ) / 2 ≤ (frontSize x l : ℝ) := by
  have hdiv : l ≤ 2 * (l / 2) + 1 := by
    have h := Nat.div_add_mod l 2
    have hm := Nat.mod_lt l (by norm_num : 0 < 2)
    omega
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hceil_pos : 0 < Nat.ceil ((l : ℝ) / L x) :=
    Nat.ceil_pos.mpr (div_pos hlpos hL)
  have hceil : 1 ≤ Nat.ceil ((l : ℝ) / L x) := Nat.succ_le_of_lt hceil_pos
  have hreal : (l : ℝ) ≤ 2 * ((l / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
  have hceilR : (1 : ℝ) ≤ (Nat.ceil ((l : ℝ) / L x) : ℕ) := by exact_mod_cast hceil
  unfold frontSize
  push_cast
  linarith

lemma frontSize_le_l {x : ℝ} {l : ℕ} (hL : 2 ≤ L x) (hl : 1 ≤ l) :
    frontSize x l ≤ l := by
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hLpos : 0 < L x := by linarith
  have hle1 : (l : ℝ) / L x ≤ (l : ℝ) / 2 := by
    rw [div_le_div_iff₀ hLpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hlpos, hL]
  have hle2 : (l : ℝ) / 2 ≤ (((l + 1) / 2 : ℕ) : ℝ) := by
    have hnat : l ≤ 2 * ((l + 1) / 2) := by
      have h := Nat.div_add_mod (l + 1) 2
      have hm := Nat.mod_lt (l + 1) (by norm_num : 0 < 2)
      omega
    have hcast : (l : ℝ) ≤ 2 * (((l + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hceil_le : Nat.ceil ((l : ℝ) / L x) ≤ (l + 1) / 2 := by
    apply Nat.ceil_le.mpr
    exact le_trans hle1 hle2
  unfold frontSize
  omega

lemma log_rangeR_eq {x : ℝ} {F : Finset ℕ} {B p0 l f T0 r : ℕ}
    (hFne : F.Nonempty) (hB : 0 < B) (hp0 : 1 < p0)
    (hjM : jR p0 r ≤ F.card) :
    Real.log (rangeR x F B p0 l f T0 r) =
      Real.log ((2 * lmultBound x p0 l r + 1 : ℕ) : ℝ) +
        Real.log (Nat.choose F.card (jR p0 r) : ℝ) +
        (jR p0 r : ℝ) * Real.log ((F.card : ℝ) * smaxBound B p0) -
        Real.log (Nat.factorial (jR p0 r) : ℝ) +
        ((f - 2 * jR p0 r : ℕ) : ℝ) *
          Real.log ((F.card : ℝ) * ravgBound F B p0 (qhiR r) T0) -
        Real.log (Nat.factorial (f - 2 * jR p0 r) : ℝ) := by
  have hMpos : (0 : ℝ) < (F.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hFne
  have hA1pos : (0 : ℝ) < ((2 * lmultBound x p0 l r + 1 : ℕ) : ℝ) := by positivity
  have hA2pos : (0 : ℝ) < (Nat.choose F.card (jR p0 r) : ℝ) := by
    exact_mod_cast Nat.choose_pos hjM
  have hsmaxpos : 0 < smaxBound B p0 := smaxBound_pos hB (by omega)
  have hMs_pos : (0 : ℝ) < (F.card : ℝ) * smaxBound B p0 := mul_pos hMpos hsmaxpos
  have hPow1pos : (0 : ℝ) < ((F.card : ℝ) * smaxBound B p0) ^ (jR p0 r) :=
    pow_pos hMs_pos _
  have hFac1pos : (0 : ℝ) < (Nat.factorial (jR p0 r) : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  have hFrac1pos : (0 : ℝ) <
      ((F.card : ℝ) * smaxBound B p0) ^ (jR p0 r) / (Nat.factorial (jR p0 r) : ℝ) :=
    div_pos hPow1pos hFac1pos
  have hravgpos : 0 < ravgBound F B p0 (qhiR r) T0 := ravgBound_pos hFne hp0 hB
  have hMr_pos : (0 : ℝ) < (F.card : ℝ) * ravgBound F B p0 (qhiR r) T0 :=
    mul_pos hMpos hravgpos
  have hPow2pos : (0 : ℝ) <
      ((F.card : ℝ) * ravgBound F B p0 (qhiR r) T0) ^ (f - 2 * jR p0 r) :=
    pow_pos hMr_pos _
  have hFac2pos : (0 : ℝ) < (Nat.factorial (f - 2 * jR p0 r) : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  have hFrac2pos : (0 : ℝ) <
      ((F.card : ℝ) * ravgBound F B p0 (qhiR r) T0) ^ (f - 2 * jR p0 r) /
        (Nat.factorial (f - 2 * jR p0 r) : ℝ) :=
    div_pos hPow2pos hFac2pos
  unfold rangeR
  rw [Real.log_mul (ne_of_gt (mul_pos (mul_pos hA1pos hA2pos) hFrac1pos)) (ne_of_gt hFrac2pos)]
  rw [Real.log_mul (ne_of_gt (mul_pos hA1pos hA2pos)) (ne_of_gt hFrac1pos)]
  rw [Real.log_mul (ne_of_gt hA1pos) (ne_of_gt hA2pos)]
  rw [Real.log_div (ne_of_gt hPow1pos) (ne_of_gt hFac1pos), Real.log_pow]
  rw [Real.log_div (ne_of_gt hPow2pos) (ne_of_gt hFac2pos), Real.log_pow]
  ring

lemma z_mul_neg_log_z_le_one {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    z * (- Real.log z) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hz0)
  have hlog : Real.log (1 / z) = - Real.log z := by
    rw [one_div, Real.log_inv]
  rw [hlog] at h
  have hm := mul_le_mul_of_nonneg_left h (le_of_lt hz0)
  have hz1eq : z * (1 / z) = 1 := by field_simp [ne_of_gt hz0]
  have hz1eq' : z * (1 / z - 1) = 1 - z := by
    rw [mul_sub, hz1eq]; ring
  rw [hz1eq'] at hm
  linarith

lemma neg_two_jlogj_bound {x : ℝ} {p0 r : ℕ} {z : ℝ}
    (hs : AnalyticSmall x)
    (hp0 : x ^ (2 - delta) ≤ (p0 : ℝ))
    (hγlo : 2 - delta ≤ gammaOf x p0) (hγhi : gammaOf x p0 ≤ 2.34)
    (hr1 : 1 ≤ r)
    (hzdef : z = (r : ℝ) * Real.log 2 / x)
    (hz20 : z ≤ 3 / 20) :
    -2 * (jR p0 r : ℝ) * Real.log (jR p0 r : ℝ) ≤
      - ((4 * z * x) / (gammaOf x p0)) + (errBudget / 10) * x := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hL1 := hs.L_ge_one
  have hLbig := hs.hL_big
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hzpos : 0 < z := by
    rw [hzdef]
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    exact div_pos (mul_pos hrpos hlog2pos) hx0
  have hγpos : 0 < gammaOf x p0 := by
    have hγ1 : (1 : ℝ) ≤ gammaOf x p0 := by
      have h := hγlo; unfold delta at h; norm_num at h; linarith
    linarith
  have hlogp0 : Real.log (p0 : ℝ) = gammaOf x p0 * L x := by
    unfold gammaOf; field_simp [ne_of_gt hLpos]
  set j : ℕ := jR p0 r
  have hj1 : 1 ≤ j := by
    dsimp [j]; unfold jR; exact Nat.succ_le_succ (Nat.zero_le _)
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hjr := jR_bounds (r := r) hs hp0 hγlo
  have ha0_le : (2 * z * x) / (gammaOf x p0 * L x) ≤ (j : ℝ) := by
    have hlow := hjr.1
    have heq : 2 * (r : ℝ) * Real.log 2 / (gammaOf x p0 * L x) =
        2 * z * x / (gammaOf x p0 * L x) := by
      rw [hzdef]
      field_simp [ne_of_gt hx0]
    rwa [heq] at hlow
  set a0 : ℝ := 2 * z * x / (gammaOf x p0 * L x)
  have ha0pos : 0 < a0 := by
    dsimp [a0]
    have hγLpos : 0 < gammaOf x p0 * L x := mul_pos hγpos hLpos
    positivity
  -- j log j ≥ a0 log a0
  have hlogj_ge : a0 * Real.log a0 ≤ (j : ℝ) * Real.log (j : ℝ) := by
    have hγ1 : (1 : ℝ) ≤ gammaOf x p0 := by
      have h := hγlo; unfold delta at h; norm_num at h; linarith
    by_cases ha1 : 1 ≤ a0
    · have hlogpos : 0 ≤ Real.log a0 := Real.log_nonneg ha1
      have hlogj_ge0 : 0 ≤ Real.log (j : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hj1)
      have hlog_mono : Real.log a0 ≤ Real.log (j : ℝ) :=
        Real.log_le_log ha0pos (by simpa [j] using ha0_le)
      have h1 : a0 * Real.log a0 ≤ (j : ℝ) * Real.log a0 :=
        mul_le_mul_of_nonneg_right (by simpa [j] using ha0_le) hlogpos
      have h2 : (j : ℝ) * Real.log a0 ≤ (j : ℝ) * Real.log (j : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_mono (le_of_lt hjpos)
      linarith
    · have ha1lt : a0 < 1 := lt_of_not_ge ha1
      have hlogn : Real.log a0 ≤ 0 := Real.log_nonpos (le_of_lt ha0pos) (le_of_lt ha1lt)
      have hprod : a0 * Real.log a0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha0pos) hlogn
      have hjlog : 0 ≤ (j : ℝ) * Real.log (j : ℝ) :=
        mul_nonneg (le_of_lt hjpos) (Real.log_nonneg (by exact_mod_cast hj1))
      linarith
  have hnegj : -2 * (j : ℝ) * Real.log (j : ℝ) ≤ -2 * (a0 * Real.log a0) := by
    nlinarith [hlogj_ge]
  -- compute a0 * log a0
  have hlog_a0 : Real.log a0 =
      Real.log 2 + Real.log z + L x - Real.log (gammaOf x p0) - Real.log (L x) := by
    dsimp [a0]
    have hnum : 2 * z * x = 2 * z * x := rfl
    rw [Real.log_div (by positivity) (ne_of_gt (mul_pos hγpos hLpos))]
    rw [Real.log_mul (by positivity) (ne_of_gt hx0)]
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hzpos)]
    rw [Real.log_mul (ne_of_gt hγpos) (ne_of_gt hLpos)]
    have hlogx : Real.log x = L x := rfl
    rw [hlogx]
    ring
  have hγLne : gammaOf x p0 * L x ≠ 0 := ne_of_gt (mul_pos hγpos hLpos)
  have ha0_eq : a0 = 2 * z * x / (gammaOf x p0 * L x) := rfl
  have hlog_a0_alt : Real.log a0 =
      L x - Real.log (L x) + (Real.log 2 + Real.log z - Real.log (gammaOf x p0)) := by
    rw [hlog_a0]; ring
  have hcal : a0 * Real.log a0 =
      (2 * z * x / (gammaOf x p0)) +
        (2 * z * x / (gammaOf x p0 * L x)) *
          (Real.log 2 + Real.log z - Real.log (gammaOf x p0) - Real.log (L x)) := by
    dsimp [a0]
    rw [hlog_a0]
    field_simp [ne_of_gt hγpos, ne_of_gt hLpos]
    ring
  -- error bound
  have hErr_eq : (2 * z * x / (gammaOf x p0 * L x)) *
      (Real.log 2 + Real.log z - Real.log (gammaOf x p0) - Real.log (L x)) =
      - ((2 * x / (gammaOf x p0 * L x)) *
        (z * (Real.log (gammaOf x p0) + Real.log (L x) - Real.log 2 - Real.log z))) := by
    field_simp [ne_of_gt hγpos, ne_of_gt hLpos]
    ring
  set Eabs : ℝ := (2 * x / (gammaOf x p0 * L x)) *
      (z * (Real.log (gammaOf x p0) + Real.log (L x) - Real.log 2 - Real.log z))
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hγ1top : (1 : ℝ) ≤ gammaOf x p0 := by
    have h := hγlo; unfold delta at h; norm_num at h; linarith
  have hlogγ_nn : 0 ≤ Real.log (gammaOf x p0) := Real.log_nonneg hγ1top
  have hlogγ_le : Real.log (gammaOf x p0) ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos hγpos
    linarith
  have hneglogz_le1 : z * (- Real.log z) ≤ 1 := z_mul_neg_log_z_le_one hzpos (by linarith)
  have hlogL_le : Real.log (L x) ≤ L x / 1000000000 := hs.logL_le
  have hzL : z * Real.log (L x) ≤ (3 / 20) * (L x / 1000000000) := by
    have hlogLnn : 0 ≤ Real.log (L x) := Real.log_nonneg hL1
    exact mul_le_mul hz20 hlogL_le hlogLnn (by norm_num)
  have hzlogγ : z * Real.log (gammaOf x p0) ≤ (3 / 20) * 2 :=
    mul_le_mul hz20 hlogγ_le hlogγ_nn (by norm_num)
  have hzlog2 : z * Real.log 2 ≤ (3 / 20) * 1 :=
    mul_le_mul hz20 hlog2_le (le_of_lt hlog2pos) (by norm_num)
  have hzlog2_nn : 0 ≤ z * Real.log 2 := mul_nonneg (le_of_lt hzpos) (le_of_lt hlog2pos)
  have hbracket :
      z * (Real.log (gammaOf x p0) + Real.log (L x) - Real.log 2 - Real.log z) ≤
        13 / 10 + (3 / 20) * (L x / 1000000000) := by
    nlinarith [hzL, hzlogγ, hneglogz_le1, hzlog2_nn]
  have hcoef_pos : 0 ≤ 2 * x / (gammaOf x p0 * L x) := by
    have hγLpos : 0 < gammaOf x p0 * L x := mul_pos hγpos hLpos
    positivity
  have hEabs_le : Eabs ≤ (2 * x / (gammaOf x p0 * L x)) *
      (13 / 10 + (3 / 20) * (L x / 1000000000)) := by
    dsimp [Eabs]
    exact mul_le_mul_of_nonneg_left hbracket hcoef_pos
  have hEabs_le2 : Eabs ≤ (errBudget / 20) * x := by
    refine le_trans hEabs_le ?_
    have hγ1 : (1 : ℝ) ≤ gammaOf x p0 := by
      have h := hγlo; unfold delta at h; norm_num at h; linarith
    have hγL_ge : L x ≤ gammaOf x p0 * L x := by
      calc L x = 1 * L x := by ring
        _ ≤ gammaOf x p0 * L x := mul_le_mul_of_nonneg_right hγ1 (le_of_lt hLpos)
    have hBpos : 0 ≤ 13 / 10 + (3 / 20) * (L x / 1000000000) := by
      have : 0 ≤ (3 / 20) * (L x / 1000000000) := by positivity
      linarith
    have hfrac : 2 * x / (gammaOf x p0 * L x) ≤ 2 * x / L x := by
      have hxnn : 0 ≤ 2 * x := by positivity
      exact div_le_div_of_nonneg_left hxnn hLpos hγL_ge
    have hstep1 : (2 * x / (gammaOf x p0 * L x)) *
        (13 / 10 + (3 / 20) * (L x / 1000000000)) ≤
        (2 * x / L x) * (13 / 10 + (3 / 20) * (L x / 1000000000)) :=
      mul_le_mul_of_nonneg_right hfrac hBpos
    have hfin1 : (2 * x / L x) * (13 / 10 + (3 / 20) * (L x / 1000000000)) =
        (13 / 5) * (x / L x) + (3 / 10) * (x / 1000000000) := by
      field_simp [ne_of_gt hLpos]
      ring
    have hxL : x / L x ≤ x / 1000000000 := by
      calc x / L x = x * (1 / L x) := by ring
        _ ≤ x * (1 / 1000000000) :=
            mul_le_mul_of_nonneg_left (inv_L_le hs) (le_of_lt hx0)
        _ = x / 1000000000 := by ring
    have hfin2 : (13 / 5) * (x / L x) + (3 / 10) * (x / 1000000000) ≤
        (29 / 10 : ℝ) * (x / 1000000000) := by
      have hxnn : 0 ≤ x / 1000000000 := by positivity
      have := mul_le_mul_of_nonneg_left hxL (by norm_num : (0 : ℝ) ≤ 13 / 5)
      linarith
    have hfin3 : (29 / 10 : ℝ) * (x / 1000000000) ≤ (errBudget / 20) * x := by
      have hEq : (29 / 10 : ℝ) * (x / 1000000000) =
          ((29 / 10 : ℝ) / 1000000000) * x := by ring
      rw [hEq]
      apply mul_le_mul_of_nonneg_right _ (le_of_lt hx0)
      unfold errBudget
      norm_num
    linarith [hstep1, hfin1, hfin2, hfin3]
  rw [hcal] at hnegj
  have hneg_eq : -2 * ((2 * z * x / gammaOf x p0) +
        (2 * z * x / (gammaOf x p0 * L x)) *
          (Real.log 2 + Real.log z - Real.log (gammaOf x p0) - Real.log (L x))) =
      - ((4 * z * x) / (gammaOf x p0)) + 2 * Eabs := by
    have hinner : (2 * z * x / (gammaOf x p0 * L x)) *
          (Real.log 2 + Real.log z - Real.log (gammaOf x p0) - Real.log (L x)) = -Eabs := by
      rw [show Eabs = (2 * x / (gammaOf x p0 * L x)) *
        (z * (Real.log (gammaOf x p0) + Real.log (L x) - Real.log 2 - Real.log z)) from rfl]
      exact hErr_eq
    rw [hinner]
    ring
  rw [hneg_eq] at hnegj
  have h2E : 2 * Eabs ≤ (errBudget / 10) * x := by
    have := mul_le_mul_of_nonneg_left hEabs_le2 (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  linarith

end

end P312III
