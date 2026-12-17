import P312III.Thm3Extract

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000

@[expose] public section

namespace P312III

open Filter Finset

noncomputable section

lemma apLogCount_of_Q {b : ℝ} {Q : ℕ} {x : ℝ}
    (hb : 0 ≤ b) (hx : 0 ≤ x) (hQ : 2 ≤ Q) :
    APLogCount b Q x := by
  unfold APLogCount
  set m : ℕ := ⌊b * x / Real.log (Q : ℝ)⌋₊
  have hQpos : (0 : ℝ) < Real.log (Q : ℝ) := by
    have hQgt1 : (1 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 1 < Q by omega)
    exact Real.log_pos hQgt1
  have hy_nonneg : 0 ≤ b * x / Real.log (Q : ℝ) := by positivity
  have hfloor_lt : b * x / Real.log (Q : ℝ) < (m : ℝ) + 1 := by
    dsimp [m]
    exact Nat.lt_floor_add_one _
  have hfloor_le : (m : ℝ) ≤ b * x / Real.log (Q : ℝ) := by
    dsimp [m]
    exact Nat.floor_le hy_nonneg
  have hmul_le : (m : ℝ) * Real.log (Q : ℝ) ≤ b * x := by
    have h := mul_le_mul_of_nonneg_right hfloor_le hQpos.le
    field_simp [hQpos.ne'] at h
    linarith
  have hmul_lt : b * x < (m : ℝ) * Real.log (Q : ℝ) + Real.log (Q : ℝ) := by
    have h := mul_lt_mul_of_pos_right hfloor_lt hQpos
    have hdist : ((m : ℝ) + 1) * Real.log (Q : ℝ) =
        (m : ℝ) * Real.log (Q : ℝ) + Real.log (Q : ℝ) := by ring
    rw [hdist] at h
    field_simp [hQpos.ne'] at h
    linarith
  rw [abs_le]
  constructor <;> linarith

lemma apDiffSum_eq_apSum_sub {m : ℕ} {E : Finset ℕ} {S : Finset ℕ}
    (f : Fin m → ℕ) (hf_inj : Function.Injective f) (hS : S = Finset.univ.image f)
    (u : Fin m → ℕ) (j j' : ℕ → ℕ) (w : ℕ → ℕ)
    (hw : ∀ i, w (f i) = u i + 1) :
    apDiffSum f (fun i => ((j (f i) : ℕ) : ℤ) - ((j' (f i) : ℕ) : ℤ)) u =
      apSum S w j - apSum S w j' := by
  classical
  have hsum_eq : ∀ g : ℕ → ℕ,
      apSum S w g = ∑ i : Fin m,
        (((g (f i) * (u i + 1) : ℕ) : ℝ) / (f i : ℝ)) := by
    intro g
    unfold apSum
    rw [hS]
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [hw i]
    · intro a ha b hb hab
      exact hf_inj hab
  rw [hsum_eq j, hsum_eq j', ← Finset.sum_sub_distrib]
  unfold apDiffSum
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  ring

lemma apSum_mass_le {m Q : ℕ} {S : Finset ℕ} {x : ℝ} {w j : ℕ → ℕ}
    (hS : S.card = m) (hm : 0 < m) (hQ : 2 ≤ Q) (hL : 0 < L x)
    (hprime : ∀ p ∈ S, p.Prime)
    (hw : ∀ p ∈ S, w p ≤ apStepCap x m Q p)
    (hj : ∀ p ∈ S, j p < Q) :
    apSum S w j ≤ (L x) ^ (-(2 : ℝ)) := by
  have hQpos : 0 < Q := by omega
  have hmposR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have hterm (p : ℕ) (hp : p ∈ S) :
      (((j p * w p : ℕ) : ℝ) / (p : ℝ)) ≤ 1 / ((m : ℝ) * (L x) ^ 2) := by
    have hp_pos_nat : 0 < p := (hprime p hp).pos
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos_nat
    have hjlt : j p < Q := hj p hp
    have hjle : (j p : ℝ) ≤ (Q - 1 : ℕ) := by
      have : j p ≤ Q - 1 := by omega
      exact_mod_cast this
    have hw' : (w p : ℝ) ≤ (apStepCap x m Q p : ℝ) := by
      exact_mod_cast hw p hp
    have hU_le : (apStepCap x m Q p : ℝ) ≤
        (p : ℝ) / ((m : ℝ) * (Q : ℝ) * (L x) ^ 2) := by
      dsimp [apStepCap]
      have harg : 0 ≤ (p : ℝ) / ((m : ℝ) * (Q : ℝ) * (L x) ^ 2) := by positivity
      exact Nat.floor_le harg
    have hw_le : (w p : ℝ) ≤
        (p : ℝ) / ((m : ℝ) * (Q : ℝ) * (L x) ^ 2) := hw'.trans hU_le
    have hterm1 : (((j p * w p : ℕ) : ℝ) / (p : ℝ)) ≤
        ((Q - 1 : ℕ) : ℝ) / ((m : ℝ) * (Q : ℝ) * (L x) ^ 2) := by
      have hnum : ((j p * w p : ℕ) : ℝ) ≤
          (Q - 1 : ℕ) * ((p : ℝ) / ((m : ℝ) * (Q : ℝ) * (L x) ^ 2)) := by
        calc
          ((j p * w p : ℕ) : ℝ) = (j p : ℝ) * (w p : ℝ) := by push_cast; ring
          _ ≤ (Q - 1 : ℕ) * ((p : ℝ) /
                ((m : ℝ) * (Q : ℝ) * (L x) ^ 2)) :=
                mul_le_mul hjle hw_le (by positivity) (by positivity)
      calc
        (((j p * w p : ℕ) : ℝ) / (p : ℝ))
            ≤ ((Q - 1 : ℕ) * ((p : ℝ) /
                ((m : ℝ) * (Q : ℝ) * (L x) ^ 2))) / (p : ℝ) :=
              div_le_div_of_nonneg_right hnum hp_pos.le
        _ = ((Q - 1 : ℕ) : ℝ) / ((m : ℝ) * (Q : ℝ) * (L x) ^ 2) := by
              field_simp [hp_pos.ne', hQposR.ne', hL.ne', hmposR.ne']
    have hterm2 : ((Q - 1 : ℕ) : ℝ) / ((m : ℝ) * (Q : ℝ) * (L x) ^ 2) ≤
        1 / ((m : ℝ) * (L x) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hQm1_le : ((Q - 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by
        have : Q - 1 ≤ Q := by omega
        exact_mod_cast this
      have hmL2pos : 0 < (m : ℝ) * (L x) ^ 2 := by positivity
      nlinarith [hQm1_le, hmL2pos]
    exact hterm1.trans hterm2
  calc
    apSum S w j = ∑ p ∈ S, (((j p * w p : ℕ) : ℝ) / (p : ℝ)) := rfl
    _ ≤ ∑ _p ∈ S, (1 / ((m : ℝ) * (L x) ^ 2)) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (1 / ((m : ℝ) * (L x) ^ 2)) := by simp
    _ = 1 / (L x) ^ 2 := by
          rw [hS]
          field_simp [hmposR.ne']
    _ = (L x) ^ (-(2 : ℝ)) := by
          rw [Real.rpow_neg hL.le]
          have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
          rw [h2, Real.rpow_natCast, one_div]

lemma eventually_exp_neg_mul_le {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, Real.exp (-(c * x)) ≤ a := by
  filter_upwards [eventually_ge_atTop (-(Real.log a) / c)] with x hx
  have hle : -(c * x) ≤ Real.log a := by
    have hmul : c * (-(Real.log a) / c) ≤ c * x :=
      mul_le_mul_of_nonneg_left hx hc.le
    have hEq : c * (-(Real.log a) / c) = -Real.log a := by
      field_simp [hc.ne']
    rw [hEq] at hmul
    linarith
  have h := Real.exp_le_exp.mpr hle
  rwa [Real.exp_log ha] at h

lemma Config.pow_mul_L_le_prime {x : ℝ} {E : Finset ℕ} (hE : Config x E)
    {p : ℕ} (hp : p ∈ E) (hL : 0 < L x) :
    x ^ (2 - delta) * L x ≤ (p : ℝ) := by
  have hNge : x ^ (2 - delta) / L x ≤ (N x : ℝ) := by
    unfold N
    have hceil1 : x ^ (2 - delta) ≤ (⌈x ^ (2 - delta)⌉₊ : ℝ) := Nat.le_ceil _
    have hceil2 : ((⌈x ^ (2 - delta)⌉₊ : ℝ) / L x) ≤
        (⌈((⌈x ^ (2 - delta)⌉₊ : ℝ) / L x)⌉₊ : ℝ) := Nat.le_ceil _
    exact (div_le_div_of_nonneg_right hceil1 hL.le).trans hceil2
  have hlower := Config.lower hE p hp
  have hmul : (x ^ (2 - delta) / L x) * (L x) ^ 2 ≤ (p : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hNge (sq_nonneg _)) hlower
  have hEq : (x ^ (2 - delta) / L x) * (L x) ^ 2 = x ^ (2 - delta) * L x := by
    field_simp [hL.ne']
  linarith

theorem thm3 (b : ℝ) : Thm3 b := by
  intro hb0 hbθ
  obtain ⟨Q, hQ2, hQineq, hQineq2⟩ := exists_good_Q hb0 hbθ
  refine ⟨Q, hQ2, ?_⟩
  have hQposNat : 0 < Q := by omega
  have hQgt1Nat : 1 < Q := by omega
  have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQposNat
  have hQgt1R : (1 : ℝ) < (Q : ℝ) := by exact_mod_cast hQgt1Nat
  have hlogQpos : 0 < Real.log (Q : ℝ) := Real.log_pos hQgt1R
  have hb1 : b < 1 := lt_trans hbθ theta0_lt_one
  have hb_nonneg : 0 ≤ b := hb0.le
  let β : ℝ := b * Real.log (2 * (Q : ℝ) - 1) / Real.log (Q : ℝ)
  have hβ_lt : β < theta 0 := hQineq
  have hβ_nonneg : 0 ≤ β := by
    dsimp [β]
    apply div_nonneg
    · apply mul_nonneg hb_nonneg
      apply Real.log_nonneg
      have h2Q : (1 : ℝ) ≤ 2 * (Q : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
        linarith
      exact h2Q
    · exact hlogQpos.le
  have hβ1 : β < 1 := lt_trans hβ_lt theta0_lt_one
  let ε1 : ℝ := (theta 0 - β) / 2
  have hε1pos : 0 < ε1 := by dsimp [ε1]; linarith
  let βsmall : ℝ := b * (Real.log 2 + (1 / 100) * Real.log (2 * (Q : ℝ))) /
    Real.log (Q : ℝ)
  have hβsmall_lt : βsmall < 1 / 25 := hQineq2
  have hβsmall_lt_01 : βsmall < 1 / 10 := by linarith
  have hβsmall_nonneg : 0 ≤ βsmall := by
    dsimp [βsmall]
    apply div_nonneg
    · apply mul_nonneg hb_nonneg
      have hlog2nonneg : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
      have hlog2Q : 0 ≤ Real.log (2 * (Q : ℝ)) := by
        apply Real.log_nonneg
        have : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
        linarith
      positivity
    · exact hlogQpos.le
  have hQm1posR : (0 : ℝ) < ((Q - 1 : ℕ) : ℝ) := by
    have : 0 < Q - 1 := by omega
    exact_mod_cast this
  let cQ : ℝ := b / (400 * ((Q - 1 : ℕ) : ℝ) * Real.log (Q : ℝ))
  have hcQpos : 0 < cQ := by
    dsimp [cQ]
    apply div_pos hb0
    positivity
  let ρ : ℝ := (1 / 2) * Real.exp (-(20 / cQ))
  have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
  have hρhalf : ρ ≤ 1 / 2 := by
    dsimp [ρ]
    have hexp_le1 : Real.exp (-(20 / cQ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ 20 / cQ := by positivity
      linarith
    nlinarith [Real.exp_pos (-(20 / cQ))]
  have hρ1 : ρ ≤ 1 := by linarith
  have htwoρ : 2 * ρ = Real.exp (-(20 / cQ)) := by
    dsimp [ρ]
    ring
  let CH : ℝ := 2 * (Q : ℝ) / ρ
  let CU : ℝ := ((Q - 1 : ℕ) : ℝ)
  have hCHpos : 0 < CH := by dsimp [CH]; positivity
  have hCUpos : 0 < CU := by dsimp [CU]; exact hQm1posR
  obtain ⟨xdfc, hdfc⟩ := discrete_frequency_count (a := 0) (ρ := ρ)
    (CH := CH) (CU := CU) (le_refl (0 : ℝ)) (by norm_num [delta])
    hρ0 hCHpos hCUpos ε1 hε1pos
  -- Basic eventual facts independent of E and B.
  have hLge1_ev : ∀ᶠ x : ℝ in atTop, 1 ≤ L x := eventually_L_ge_one
  have hLpos_ev : ∀ᶠ x : ℝ in atTop, 0 < L x := eventually_L_pos
  have hlogLsmall_ev : ∀ᶠ x : ℝ in atTop, Real.log (L x) ≤ (1 / 100) * L x :=
    eventually_log_L_le_mul (by norm_num)
  have hLbiglog_ev : ∀ᶠ x : ℝ in atTop, 100 * Real.log (4 * (Q : ℝ)) ≤ L x := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop
      (100 * Real.log (4 * (Q : ℝ)))] with x hx
    simpa [L] using hx
  have hlogrpow_ev : ∀ᶠ x : ℝ in atTop,
      L x ≤ (1 / (8 * (Q : ℝ))) * x ^ (1 - delta) :=
    eventually_log_le_mul_rpow (s := 1 - delta) (by norm_num [delta])
      (by positivity)
  have hL2half_ev : ∀ᶠ x : ℝ in atTop, (L x) ^ 2 ≤ x ^ ((1 : ℝ) / 2) := by
    have h := eventually_log_pow_le_mul_rpow 2 (s := 1 / 2) (c := 1)
      (by norm_num) (by norm_num)
    simpa using h
  have hlogQ2x_ev : ∀ᶠ x : ℝ in atTop, 2 ≤ b * x / Real.log (Q : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 * Real.log (Q : ℝ) / b)] with x hx
    have h := mul_le_mul_of_nonneg_left hx hb0.le
    have hEq : b * (2 * Real.log (Q : ℝ) / b) = 2 * Real.log (Q : ℝ) := by
      field_simp [hb0.ne']
    rw [hEq] at h
    rw [le_div_iff₀ hlogQpos]
    linarith
  -- Now the main B-dependent argument.
  intro B hB ε hε
  have hexpA_ev : ∀ᶠ x : ℝ in atTop,
      (1 : ℝ) * x ^ B ≤ Real.exp ((2 / 3) * x) :=
    eventually_const_mul_rpow_le_exp_mul 1 B (by norm_num)
  have hexpspace_ev : ∀ᶠ x : ℝ in atTop,
      (2 : ℝ) * x ^ B ≤ Real.exp ((1 / 6) * x) :=
    eventually_const_mul_rpow_le_exp_mul 2 B (by norm_num)
  have hexphsmall_ev : ∀ᶠ x : ℝ in atTop,
      (1 : ℝ) * x ^ B ≤ Real.exp ((1 / 2) * x) :=
    eventually_const_mul_rpow_le_exp_mul 1 B (by norm_num)
  have hexp2mL2_ev : ∀ᶠ x : ℝ in atTop,
      4 * (Q : ℝ) * x ^ ((3 : ℝ) / 2) ≤ Real.exp ((1 / 3) * x) :=
    eventually_const_mul_rpow_le_exp_mul (4 * (Q : ℝ)) (3 / 2) (by norm_num)
  have hexpbigterm1_ev : ∀ᶠ x : ℝ in atTop,
      24 * (Q : ℝ) * x ^ (B + 3 / 2) ≤ Real.exp ((4 / 5) * x) :=
    eventually_const_mul_rpow_le_exp_mul (24 * (Q : ℝ)) (B + 3 / 2)
      (by norm_num)
  have hexpbigterm2_ev : ∀ᶠ x : ℝ in atTop,
      12 * (Q : ℝ) * x ^ ((3 : ℝ) / 2) ≤ Real.exp ((1 / 6) * x) :=
    eventually_const_mul_rpow_le_exp_mul (12 * (Q : ℝ)) (3 / 2) (by norm_num)
  have hexpSmall64_ev : ∀ᶠ x : ℝ in atTop,
      Real.exp (-((1 / 2) * x)) ≤ 1 / 64 :=
    eventually_exp_neg_mul_le (by norm_num) (by norm_num)
  have hexpSmall15_ev : ∀ᶠ x : ℝ in atTop,
      Real.exp (-((1 / 15) * x)) ≤ 1 / 2 :=
    eventually_exp_neg_mul_le (by norm_num) (by norm_num)
  have hexpSmall10_ev : ∀ᶠ x : ℝ in atTop,
      Real.exp (-((1 / 10) * x)) ≤ 1 / 2 :=
    eventually_exp_neg_mul_le (by norm_num) (by norm_num)
  have hgap_pos : 0 < (theta 0 - β) / 4 := by linarith
  have hexpTailPow_ev : ∀ᶠ x : ℝ in atTop,
      512 * x ^ B ≤ Real.exp (((theta 0 - β) / 4) * x) :=
    eventually_const_mul_rpow_le_exp_mul 512 B hgap_pos
  have hexpTailExp_ev : ∀ᶠ x : ℝ in atTop,
      Real.exp (-(((theta 0 - β) / 4) * x)) ≤ 1 / 4 :=
    eventually_exp_neg_mul_le hgap_pos (by norm_num)
  have hTenMinusβ : 0 < 10 - β := by linarith
  have hexpTailSecond_ev : ∀ᶠ x : ℝ in atTop,
      Real.exp (-((10 - β) * x)) ≤ 1 / 48 :=
    eventually_exp_neg_mul_le hTenMinusβ (by norm_num)
  have hSmallGap : 0 < 1 / 10 - βsmall := by linarith
  have hexpSmallTail_ev : ∀ᶠ x : ℝ in atTop,
      Real.exp (-((1 / 10 - βsmall) * x)) ≤ 1 / 4 :=
    eventually_exp_neg_mul_le hSmallGap (by norm_num)
  have hev : ∀ᶠ x : ℝ in atTop, ∀ E : Finset ℕ, Config x E →
      APProductGood x b B Q E ∧ APLogCount b Q x := by
    filter_upwards [eventually_ge_atTop xdfc, eventually_gt_atTop (1 : ℝ),
      eventually_two_mul_m2_le_N, hLge1_ev, hLpos_ev, hlogLsmall_ev,
      hLbiglog_ev, hlogrpow_ev, hL2half_ev, hlogQ2x_ev,
      hexpA_ev, hexpspace_ev, hexphsmall_ev, hexp2mL2_ev,
      hexpbigterm1_ev, hexpbigterm2_ev, hexpSmall64_ev, hexpSmall15_ev,
      hexpSmall10_ev, hexpTailPow_ev, hexpTailExp_ev, hexpTailSecond_ev,
      hexpSmallTail_ev] with x hxdfc hxgt1 h2m2N hLge1 hLpos hlogLsmall hLbiglog
      hlogrpow hL2half hlogQ2x hexpA hexpspace hexphsmall hexp2mL2 hexpbigterm1
      hexpbigterm2 hexpsmall64 hexpsmall15 hexpsmall10 hexptailpow hexptailExp
      hexptailSecond hexpsmallTail
    intro E hE
    have hxpos : 0 < x := by linarith
    have hLpos' := hLpos
    have hL2pos : 0 < (L x) ^ 2 := sq_pos_of_pos hLpos
    have hprime : ∀ p ∈ E, p.Prime := Config.primes hE
    have hEcard : E.card = N x := Config.card_eq hE
    let m : ℕ := ⌊b * x / Real.log (Q : ℝ)⌋₊
    -- Basic bounds on `m`.
    have hmlog_le : (m : ℝ) ≤ b * x / Real.log (Q : ℝ) := by
      dsimp [m]
      exact Nat.floor_le (by apply div_nonneg (mul_nonneg hb_nonneg hxpos.le) hlogQpos.le)
    have hmlog_lt : b * x / Real.log (Q : ℝ) < (m : ℝ) + 1 := by
      dsimp [m]
      exact Nat.lt_floor_add_one _
    have hfloor_ge_half : (b * x / Real.log (Q : ℝ)) / 2 ≤ (m : ℝ) := by
      have h := hmlog_lt
      have hge := hlogQ2x
      linarith
    have hm_lower : (b / (2 * Real.log (Q : ℝ))) * x ≤ (m : ℝ) := by
      have hEq : (b * x / Real.log (Q : ℝ)) / 2 =
          (b / (2 * Real.log (Q : ℝ))) * x := by
        field_simp [hlogQpos.ne']
      linarith
    have hm_pos : 0 < m := by
      have hpos : 0 < (b / (2 * Real.log (Q : ℝ))) * x := by
        have hbdiv : 0 < b / (2 * Real.log (Q : ℝ)) := by positivity
        positivity
      have : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hpos hm_lower
      exact_mod_cast this
    have hm_le2x : (m : ℝ) ≤ 2 * x := by
      have hb_logQ_le2 : b / Real.log (Q : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hlogQpos]
        have hlog2half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hlogQge_half : (1 / 2 : ℝ) ≤ Real.log (Q : ℝ) := by
          have h2Q : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
          have : Real.log 2 ≤ Real.log (Q : ℝ) := Real.log_le_log (by norm_num) h2Q
          linarith
        nlinarith [hb1, hlogQge_half]
      have h1 : (m : ℝ) ≤ (b / Real.log (Q : ℝ)) * x := by
        have := hmlog_le
        have hEq : b * x / Real.log (Q : ℝ) =
            (b / Real.log (Q : ℝ)) * x := by field_simp [hlogQpos.ne']
        linarith
      have h2 : (b / Real.log (Q : ℝ)) * x ≤ 2 * x :=
        mul_le_mul_of_nonneg_right hb_logQ_le2 hxpos.le
      linarith
    have h2mE : 2 * m ≤ E.card := by
      have hm2_ge : 100 * x ≤ (m2 x : ℝ) := by
        dsimp [m2]
        exact Nat.le_ceil _
      have hNge4x : 4 * x ≤ (N x : ℝ) := by
        have h2m2R : (2 * m2 x : ℝ) ≤ (N x : ℝ) := by exact_mod_cast h2m2N
        have h2m2_eq : (2 * m2 x : ℝ) = 2 * (m2 x : ℝ) := by push_cast; ring
        nlinarith [hm2_ge, h2m2R, h2m2_eq]
      have h2m_le4x : (2 * m : ℝ) ≤ 4 * x := by
        have : (2 * m : ℝ) = 2 * (m : ℝ) := by push_cast; ring
        nlinarith [hm_le2x]
      have hreal : (2 * m : ℝ) ≤ (N x : ℝ) := by linarith
      rw [hEcard]
      exact_mod_cast hreal
    let hsep : ℝ := x ^ B * eta x
    have hsep_eq : hsep = x ^ B * Real.exp (-x) := by rfl
    have hsep_pos : 0 < hsep := by
      dsimp [hsep, eta]
      exact mul_pos (Real.rpow_pos_of_pos hxpos B) (Real.exp_pos _)
    have hpowB_ge1 : (1 : ℝ) ≤ x ^ B := by
      have h := Real.rpow_le_rpow (zero_le_one) (le_of_lt hxgt1) hB
      simpa using h
    have hsep_ge_expneg : Real.exp (-x) ≤ hsep := by
      have h := mul_le_mul_of_nonneg_right hpowB_ge1 (Real.exp_pos (-x)).le
      simpa [hsep_eq] using h
    have hEpos : 0 < E.card := by
      have : 0 < m := hm_pos
      omega
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hL2ge1 : (1 : ℝ) ≤ (L x) ^ 2 := by nlinarith [hLge1, hLpos]
    have hmL2ge1 : (1 : ℝ) ≤ (m : ℝ) * (L x) ^ 2 := by nlinarith [hm_ge1, hL2ge1]
    have hUbigCond : ∀ p ∈ E, 2 ≤ (p : ℝ) / ((m : ℝ) * (Q : ℝ) * (L x) ^ 2) := by
      intro p hp
      have hp_ge := Config.pow_mul_L_le_prime hE hp hLpos
      have hp_posR : 0 < (p : ℝ) := by
        have := (hprime p hp).pos
        exact_mod_cast this
      have h8QL : 8 * (Q : ℝ) * L x ≤ x ^ (1 - delta) := by
        have hpos8Q : 0 < 8 * (Q : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hlogrpow hpos8Q.le
        have hEq : 8 * (Q : ℝ) * ((1 / (8 * (Q : ℝ))) * x ^ (1 - delta)) =
            x ^ (1 - delta) := by
          field_simp [hQposR.ne']
        rwa [hEq] at hmul
      have hratio_ge4 : 4 ≤ x ^ (1 - delta) / (2 * (Q : ℝ) * L x) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [h8QL]
      have hpow_split : x ^ (2 - delta) * L x =
          x * x ^ (1 - delta) * L x := by
        have harg : (2 : ℝ) - delta = 1 + (1 - delta) := by ring
        rw [harg, Real.rpow_add hxpos, Real.rpow_one]
      have hp_rat : x ^ (1 - delta) / (2 * (Q : ℝ) * L x) ≤
          (p : ℝ) / ((m : ℝ) * (Q : ℝ) * (L x) ^ 2) := by
        have hEq1 : x ^ (1 - delta) / (2 * (Q : ℝ) * L x) =
            (x ^ (2 - delta) * L x) / (2 * x * (Q : ℝ) * (L x) ^ 2) := by
          rw [hpow_split]
          field_simp [hxpos.ne', hLpos.ne', hQposR.ne']
        rw [hEq1]
        have hden_le : (m : ℝ) * (Q : ℝ) * (L x) ^ 2 ≤
            2 * x * (Q : ℝ) * (L x) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hm_le2x
            (mul_nonneg hQposR.le hL2pos.le)
          nlinarith [this]
        have hnum_nonneg : 0 ≤ x ^ (2 - delta) * L x := by
          have hxr : 0 < x ^ (2 - delta) := Real.rpow_pos_of_pos hxpos _
          positivity
        have hdenpos' : 0 < (m : ℝ) * (Q : ℝ) * (L x) ^ 2 := by positivity
        have hdenpos2 : 0 < 2 * x * (Q : ℝ) * (L x) ^ 2 := by positivity
        calc
          (x ^ (2 - delta) * L x) / (2 * x * (Q : ℝ) * (L x) ^ 2)
              ≤ (x ^ (2 - delta) * L x) / ((m : ℝ) * (Q : ℝ) * (L x) ^ 2) := by
                rw [div_le_div_iff₀ hdenpos2 hdenpos']
                nlinarith [hden_le, hnum_nonneg]
          _ ≤ (p : ℝ) / ((m : ℝ) * (Q : ℝ) * (L x) ^ 2) := by
                exact div_le_div_of_nonneg_right hp_ge hdenpos'.le
      linarith
    have hstep_pos : ∀ p ∈ E, 0 < apStepCap x m Q p := by
      intro p hp
      have hUhalf := apStepCap_ge_half hm_pos hQposNat hLpos (hUbigCond p hp)
      have hhalf_ge1 : (1 : ℝ) ≤
          (p : ℝ) / (2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2) := by
        have hge := hUbigCond p hp
        have hEq : (p : ℝ) / (2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2) =
            ((p : ℝ) / ((m : ℝ) * (Q : ℝ) * (L x) ^ 2)) / 2 := by
          field_simp [hQposR.ne', hLpos.ne']
        rw [hEq]
        linarith
      have hUge1 : (1 : ℝ) ≤ (apStepCap x m Q p : ℝ) := hhalf_ge1.trans hUhalf
      have hUposR : (0 : ℝ) < (apStepCap x m Q p : ℝ) := by linarith
      exact_mod_cast hUposR
    have hlog2m : Real.log (2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2) ≤
        (103 / 100) * L x := by
      have hdenpos : 0 < 2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 := by positivity
      have hargpos4 : 0 < 4 * x * (Q : ℝ) * (L x) ^ 2 := by positivity
      have harg_le : 2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 ≤
          4 * x * (Q : ℝ) * (L x) ^ 2 := by
        have h := mul_le_mul_of_nonneg_right hm_le2x
          (by positivity : 0 ≤ 2 * (Q : ℝ) * (L x) ^ 2)
        calc
          2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 =
              (m : ℝ) * (2 * (Q : ℝ) * (L x) ^ 2) := by ring
          _ ≤ (2 * x) * (2 * (Q : ℝ) * (L x) ^ 2) := h
          _ = 4 * x * (Q : ℝ) * (L x) ^ 2 := by ring
      have hlog_le := Real.log_le_log hdenpos harg_le
      have hlog4 : Real.log (4 * x * (Q : ℝ) * (L x) ^ 2) =
          Real.log (4 * (Q : ℝ)) + L x + 2 * Real.log (L x) := by
        have hmul1 : 4 * x * (Q : ℝ) * (L x) ^ 2 = (4 * (Q : ℝ)) * x * (L x) ^ 2 := by
          ring
        rw [hmul1]
        have h4Qpos : 0 < 4 * (Q : ℝ) := by positivity
        have hxne : x ≠ 0 := hxpos.ne'
        rw [Real.log_mul (by positivity) (by positivity)]
        rw [Real.log_mul (by positivity) hxpos.ne']
        rw [Real.log_pow]
        dsimp [L]
      have hlog4Q_le : Real.log (4 * (Q : ℝ)) ≤ (1 / 100) * L x := by
        linarith [hLbiglog]
      linarith
    have hprefixE : ∀ S : Finset ℕ, S ⊆ E →
        Real.exp (x / 3) ≤ ∏ p ∈ S, (p : ℝ) →
          Real.exp (x / 10) ≤ ∏ p ∈ S, (apStepCap x m Q p : ℝ) := by
      intro S hSE hSprod
      apply ap_prod_lower_of_large_product (x := x) (m := m) (Q := Q)
        (S := S) (p := fun p => p) hm_pos hQposNat hLpos hxpos
      · intro p hp
        have hpE := hSE hp
        have := (hprime p hpE).pos
        exact_mod_cast this
      · intro p hp
        have hpE := hSE hp
        have hp_ge := Config.pow_mul_L_le_prime hE hpE hLpos
        have hbasepos : 0 < x ^ (2 - delta) * L x := by
          have hxr : 0 < x ^ (2 - delta) := Real.rpow_pos_of_pos hxpos _
          positivity
        have hlog_le := Real.log_le_log hbasepos hp_ge
        have hlogbase : Real.log (x ^ (2 - delta) * L x) =
            (2 - delta) * L x + Real.log (L x) := by
          rw [Real.log_mul (Real.rpow_pos_of_pos hxpos _).ne' hLpos.ne',
            Real.log_rpow hxpos]
          dsimp [L]
        have hlogL_nonneg : 0 ≤ Real.log (L x) := Real.log_nonneg hLge1
        linarith
      · intro p hp
        have hpE := hSE hp
        exact apStepCap_ge_half hm_pos hQposNat hLpos (hUbigCond p hpE)
      · exact hlog2m
      · exact hSprod
    have hAlower : Real.exp (x / 3) ≤ 1 / hsep := by
      rw [le_div_iff₀ hsep_pos]
      have hexpA' : x ^ B ≤ Real.exp ((2 / 3) * x) := by simpa using hexpA
      calc
        Real.exp (x / 3) * hsep
            = x ^ B * (Real.exp (x / 3) * Real.exp (-x)) := by
                rw [hsep_eq]; ring
        _ = x ^ B * Real.exp (-(2 / 3) * x) := by
              rw [← Real.exp_add]
              congr 2
              ring
        _ ≤ Real.exp ((2 / 3) * x) * Real.exp (-(2 / 3) * x) :=
              mul_le_mul_of_nonneg_right hexpA' (Real.exp_pos _).le
        _ = 1 := by
              rw [← Real.exp_add]
              have harg : (2 / 3) * x + -(2 / 3) * x = 0 := by ring
              rw [harg, Real.exp_zero]
    have hspace : 2 * hsep * (Real.exp (x / 3)) ^ 2 < 1 := by
      have hexpspace' : 2 * x ^ B ≤ Real.exp ((1 / 6) * x) := by simpa using hexpspace
      have hsq : (Real.exp (x / 3)) ^ 2 = Real.exp ((2 / 3) * x) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      calc
        2 * hsep * (Real.exp (x / 3)) ^ 2
            = 2 * x ^ B * Real.exp (-(1 / 3) * x) := by
                rw [hsep_eq, hsq]
                have hcombine : Real.exp (-x) * Real.exp ((2 / 3) * x) =
                    Real.exp (-(1 / 3) * x) := by
                  rw [← Real.exp_add]
                  congr 1
                  ring
                calc
                  2 * (x ^ B * Real.exp (-x)) * Real.exp ((2 / 3) * x)
                      = 2 * x ^ B * (Real.exp (-x) * Real.exp ((2 / 3) * x)) := by
                        ring
                  _ = 2 * x ^ B * Real.exp (-(1 / 3) * x) := by rw [hcombine]
        _ ≤ Real.exp ((1 / 6) * x) * Real.exp (-(1 / 3) * x) :=
              mul_le_mul_of_nonneg_right hexpspace' (Real.exp_pos _).le
        _ = Real.exp (-(1 / 6) * x) := by
              rw [← Real.exp_add]
              congr 1
              ring
        _ < 1 := by
              rw [Real.exp_lt_one_iff]
              linarith [hxpos]
    have hbigfrac : ∀ p : ℕ, Real.exp (x / 3) ≤ (p : ℝ) →
        3 * (2 * hsep * (p : ℝ) + 1) / (apStepCap x m Q p : ℝ) ≤
          Real.exp (-(x / 10)) := by
      intro p hpA
      have hpRpos : 0 < (p : ℝ) := lt_of_lt_of_le (Real.exp_pos (x / 3)) hpA
      have h2mQL2_exp : 2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 ≤ Real.exp (x / 3) := by
        have h1 : 2 * (m : ℝ) ≤ 4 * x := by linarith [hm_le2x]
        have hstep1 : 2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 ≤
            4 * x * (Q : ℝ) * x ^ ((1 : ℝ) / 2) := by
          calc
            2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 =
                (2 * (m : ℝ)) * ((Q : ℝ) * (L x) ^ 2) := by ring
            _ ≤ (4 * x) * ((Q : ℝ) * x ^ ((1 : ℝ) / 2)) := by
                  apply mul_le_mul h1 _ (by positivity) (by positivity)
                  exact mul_le_mul_of_nonneg_left hL2half hQposR.le
            _ = 4 * x * (Q : ℝ) * x ^ ((1 : ℝ) / 2) := by ring
        have hx35 : x * x ^ ((1 : ℝ) / 2) = x ^ ((3 : ℝ) / 2) := by
          calc
            x * x ^ ((1 : ℝ) / 2) = x ^ (1 : ℝ) * x ^ ((1 : ℝ) / 2) := by
              rw [Real.rpow_one]
            _ = x ^ ((1 : ℝ) + (1 : ℝ) / 2) :=
                  (Real.rpow_add hxpos (1 : ℝ) ((1 : ℝ) / 2)).symm
            _ = x ^ ((3 : ℝ) / 2) := by congr 1; norm_num
        have hstep2 : 4 * x * (Q : ℝ) * x ^ ((1 : ℝ) / 2) =
            4 * (Q : ℝ) * x ^ ((3 : ℝ) / 2) := by
          calc
            4 * x * (Q : ℝ) * x ^ ((1 : ℝ) / 2) =
                4 * (Q : ℝ) * (x * x ^ ((1 : ℝ) / 2)) := by ring
            _ = 4 * (Q : ℝ) * x ^ ((3 : ℝ) / 2) := by rw [hx35]
        have hexp2' : 4 * (Q : ℝ) * x ^ ((3 : ℝ) / 2) ≤ Real.exp (x / 3) := by
          simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hexp2mL2
        linarith [hstep1, hstep2, hexp2']
      have hUbigp : 2 ≤ (p : ℝ) / ((m : ℝ) * (Q : ℝ) * (L x) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [h2mQL2_exp, hpA]
      have hUhalf := apStepCap_ge_half hm_pos hQposNat hLpos hUbigp
      have hUposR : 0 < (apStepCap x m Q p : ℝ) := by
        have hpdivpos : 0 < (p : ℝ) / (2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2) := by
          positivity
        linarith
      have hden2pos : 0 < 2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 := by positivity
      have hinv : 1 / (apStepCap x m Q p : ℝ) ≤
          2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 / (p : ℝ) := by
        rw [div_le_div_iff₀ hUposR hpRpos]
        have h := (div_le_iff₀ hden2pos).mp hUhalf
        nlinarith [h]
      have hfrac_le1 : 3 * (2 * hsep * (p : ℝ) + 1) /
            (apStepCap x m Q p : ℝ) ≤
          3 * (2 * hsep * (p : ℝ) + 1) *
            (2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 / (p : ℝ)) := by
        calc
          3 * (2 * hsep * (p : ℝ) + 1) / (apStepCap x m Q p : ℝ)
              = 3 * (2 * hsep * (p : ℝ) + 1) *
                  (1 / (apStepCap x m Q p : ℝ)) := by ring
          _ ≤ 3 * (2 * hsep * (p : ℝ) + 1) *
                (2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 / (p : ℝ)) :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
      have hfrac_expand :
          3 * (2 * hsep * (p : ℝ) + 1) *
              (2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 / (p : ℝ)) =
            12 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 * hsep +
              6 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 / (p : ℝ) := by
        field_simp [hpRpos.ne']
        ring
      have hterm1 : 12 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 * hsep ≤
          (1 / 2) * Real.exp (-(x / 10)) := by
        have hcoefA : 12 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 ≤
            12 * (2 * x) * (Q : ℝ) * x ^ ((1 : ℝ) / 2) := by
          calc
            12 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 =
                (12 * (Q : ℝ)) * ((m : ℝ) * (L x) ^ 2) := by ring
            _ ≤ (12 * (Q : ℝ)) * ((2 * x) * x ^ ((1 : ℝ) / 2)) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  exact mul_le_mul hm_le2x hL2half (by positivity) (by positivity)
            _ = 12 * (2 * x) * (Q : ℝ) * x ^ ((1 : ℝ) / 2) := by ring
        have hcoefB := mul_le_mul_of_nonneg_right hcoefA hsep_pos.le
        have hpows : x * x ^ ((1 : ℝ) / 2) * x ^ B = x ^ (B + 3 / 2) := by
          calc
            x * x ^ ((1 : ℝ) / 2) * x ^ B =
                x ^ (1 : ℝ) * x ^ ((1 : ℝ) / 2) * x ^ B := by rw [Real.rpow_one]
            _ = (x ^ (1 : ℝ) * x ^ ((1 : ℝ) / 2)) * x ^ B := by ring
            _ = x ^ ((1 : ℝ) + (1 : ℝ) / 2) * x ^ B := by
                  rw [Real.rpow_add hxpos (1 : ℝ) ((1 : ℝ) / 2)]
            _ = x ^ (((1 : ℝ) + (1 : ℝ) / 2) + B) := by
                  rw [Real.rpow_add hxpos ((1 : ℝ) + (1 : ℝ) / 2) B]
            _ = x ^ (B + 3 / 2) := by congr 1; ring
        have hrhs_eq : 12 * (2 * x) * (Q : ℝ) * x ^ ((1 : ℝ) / 2) * hsep =
            24 * (Q : ℝ) * x ^ (B + 3 / 2) * Real.exp (-x) := by
          rw [hsep_eq]
          calc
            12 * (2 * x) * (Q : ℝ) * x ^ ((1 : ℝ) / 2) *
                (x ^ B * Real.exp (-x)) =
                24 * (Q : ℝ) * (x * x ^ ((1 : ℝ) / 2) * x ^ B) *
                  Real.exp (-x) := by ring
            _ = 24 * (Q : ℝ) * x ^ (B + 3 / 2) * Real.exp (-x) := by rw [hpows]
        have hcoefC : 12 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 * hsep ≤
            24 * (Q : ℝ) * x ^ (B + 3 / 2) * Real.exp (-x) := by
          linarith [hcoefB, hrhs_eq]
        have hstep := mul_le_mul_of_nonneg_right hexpbigterm1
          (Real.exp_pos (-x)).le
        have hrew : Real.exp ((4 / 5) * x) * Real.exp (-x) =
            Real.exp (-(1 / 5) * x) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have h1 : 24 * (Q : ℝ) * x ^ (B + 3 / 2) * Real.exp (-x) ≤
            Real.exp (-(1 / 5) * x) := by
          rw [← hrew]
          exact hstep
        have h2 : Real.exp (-(1 / 5) * x) ≤
            (1 / 2) * Real.exp (-(x / 10)) := by
          have hsplit : Real.exp (-(1 / 5) * x) =
              Real.exp (-(x / 10)) * Real.exp (-(x / 10)) := by
            rw [← Real.exp_add]
            congr 1
            ring
          have hexp10' : Real.exp (-(x / 10)) ≤ 1 / 2 := by
            simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hexpsmall10
          calc
            Real.exp (-(1 / 5) * x)
                = Real.exp (-(x / 10)) * Real.exp (-(x / 10)) := hsplit
            _ ≤ Real.exp (-(x / 10)) * (1 / 2) :=
                  mul_le_mul_of_nonneg_left hexp10' (Real.exp_pos _).le
            _ = (1 / 2) * Real.exp (-(x / 10)) := by ring
        linarith [hcoefC, h1, h2]
      have hterm2 : 6 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 / (p : ℝ) ≤
          (1 / 2) * Real.exp (-(x / 10)) := by
        have hp_inv : 1 / (p : ℝ) ≤ Real.exp (-(x / 3)) := by
          have h := one_div_le_one_div_of_le (Real.exp_pos (x / 3)) hpA
          have hEq : 1 / Real.exp (x / 3) = Real.exp (-(x / 3)) := by
            rw [one_div, ← Real.exp_neg]
          rwa [hEq] at h
        have hcoefA : 6 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 ≤
            6 * (2 * x) * (Q : ℝ) * x ^ ((1 : ℝ) / 2) := by
          calc
            6 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 =
                (6 * (Q : ℝ)) * ((m : ℝ) * (L x) ^ 2) := by ring
            _ ≤ (6 * (Q : ℝ)) * ((2 * x) * x ^ ((1 : ℝ) / 2)) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  exact mul_le_mul hm_le2x hL2half (by positivity) (by positivity)
            _ = 6 * (2 * x) * (Q : ℝ) * x ^ ((1 : ℝ) / 2) := by ring
        have hfrac_eq : 6 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 / (p : ℝ) =
            6 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 * (1 / (p : ℝ)) := by ring
        have hstep1 : 6 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 / (p : ℝ) ≤
            6 * (2 * x) * (Q : ℝ) * x ^ ((1 : ℝ) / 2) * Real.exp (-(x / 3)) := by
          rw [hfrac_eq]
          calc
            6 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 * (1 / (p : ℝ))
                ≤ 6 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 * Real.exp (-(x / 3)) :=
                  mul_le_mul_of_nonneg_left hp_inv (by positivity)
            _ ≤ 6 * (2 * x) * (Q : ℝ) * x ^ ((1 : ℝ) / 2) *
                  Real.exp (-(x / 3)) :=
                mul_le_mul_of_nonneg_right hcoefA (Real.exp_pos _).le
        have hstep2 : 6 * (2 * x) * (Q : ℝ) * x ^ ((1 : ℝ) / 2) *
              Real.exp (-(x / 3)) ≤ Real.exp (-(1 / 6) * x) := by
          have hbase_eq : 6 * (2 * x) * (Q : ℝ) * x ^ ((1 : ℝ) / 2) =
              12 * (Q : ℝ) * x ^ ((3 : ℝ) / 2) := by
            have hx35 : x * x ^ ((1 : ℝ) / 2) = x ^ ((3 : ℝ) / 2) := by
              calc
                x * x ^ ((1 : ℝ) / 2) = x ^ (1 : ℝ) * x ^ ((1 : ℝ) / 2) := by
                  rw [Real.rpow_one]
                _ = x ^ ((1 : ℝ) + (1 : ℝ) / 2) :=
                      (Real.rpow_add hxpos (1 : ℝ) ((1 : ℝ) / 2)).symm
                _ = x ^ ((3 : ℝ) / 2) := by congr 1; norm_num
            calc
              6 * (2 * x) * (Q : ℝ) * x ^ ((1 : ℝ) / 2) =
                  12 * (Q : ℝ) * (x * x ^ ((1 : ℝ) / 2)) := by ring
              _ = 12 * (Q : ℝ) * x ^ ((3 : ℝ) / 2) := by rw [hx35]
          rw [hbase_eq]
          have h := mul_le_mul_of_nonneg_right hexpbigterm2
            (Real.exp_pos (-(x / 3))).le
          have hrew : Real.exp ((1 / 6) * x) * Real.exp (-(x / 3)) =
              Real.exp (-(1 / 6) * x) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rwa [hrew] at h
        have hstep3 : Real.exp (-(1 / 6) * x) ≤
            (1 / 2) * Real.exp (-(x / 10)) := by
          have hsplit : Real.exp (-(1 / 6) * x) =
              Real.exp (-(x / 10)) * Real.exp (-(x / 15)) := by
            rw [← Real.exp_add]
            congr 1
            ring
          have hexp15' : Real.exp (-(x / 15)) ≤ 1 / 2 := by
            simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hexpsmall15
          calc
            Real.exp (-(1 / 6) * x)
                = Real.exp (-(x / 10)) * Real.exp (-(x / 15)) := hsplit
            _ ≤ Real.exp (-(x / 10)) * (1 / 2) :=
                  mul_le_mul_of_nonneg_left hexp15' (Real.exp_pos _).le
            _ = (1 / 2) * Real.exp (-(x / 10)) := by ring
        linarith [hstep1, hstep2, hstep3]
      calc
        3 * (2 * hsep * (p : ℝ) + 1) / (apStepCap x m Q p : ℝ)
            ≤ 12 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 * hsep +
                6 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2 / (p : ℝ) := by
              rw [← hfrac_expand]
              exact hfrac_le1
        _ ≤ (1 / 2) * Real.exp (-(x / 10)) +
              (1 / 2) * Real.exp (-(x / 10)) := add_le_add hterm1 hterm2
        _ = Real.exp (-(x / 10)) := by ring
    let K : ℕ := ⌊1 / (32 * hsep)⌋₊
    let Celig : ℝ := Real.exp ((1 - theta 0 + ε1) * x)
    let pTail : ℝ := Real.exp (-(10 * x))
    have hsep_le64 : hsep ≤ 1 / 64 := by
      have hxBs : x ^ B ≤ Real.exp ((1 / 2) * x) := by simpa using hexphsmall
      have h1 : hsep ≤ Real.exp ((1 / 2) * x) * Real.exp (-x) := by
        rw [hsep_eq]
        exact mul_le_mul_of_nonneg_right hxBs (Real.exp_pos (-x)).le
      have h2 : Real.exp ((1 / 2) * x) * Real.exp (-x) =
          Real.exp (-((1 / 2) * x)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h2] at h1
      exact h1.trans hexpsmall64
    have h32hpos : 0 < 32 * hsep := by positivity
    have hKge2_real : (2 : ℝ) ≤ 1 / (32 * hsep) := by
      rw [le_div_iff₀ h32hpos]
      nlinarith [hsep_le64]
    have hK_ge2 : 2 ≤ K := by
      dsimp [K]
      exact Nat.le_floor hKge2_real
    have hKpos : 0 < K := by omega
    have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
    have hKle : (K : ℝ) ≤ 1 / (32 * hsep) := by
      dsimp [K]
      exact Nat.floor_le (by positivity)
    have hKh : (K : ℝ) * hsep ≤ 1 / 32 := by
      have h := mul_le_mul_of_nonneg_right hKle hsep_pos.le
      have hEq : (1 / (32 * hsep)) * hsep = 1 / 32 := by
        field_simp [hsep_pos.ne']
      rwa [hEq] at h
    have hKexp : (K : ℝ) ≤ Real.exp x := by
      have hden : 32 * Real.exp (-x) ≤ 32 * hsep := by
        have := mul_le_mul_of_nonneg_left hsep_ge_expneg (by norm_num : (0 : ℝ) ≤ 32)
        linarith
      have hpos1 : 0 < 32 * Real.exp (-x) := by positivity
      have h1 : (K : ℝ) ≤ 1 / (32 * Real.exp (-x)) :=
        hKle.trans (one_div_le_one_div_of_le hpos1 hden)
      have hxmul : Real.exp x * Real.exp (-x) = 1 := by
        rw [← Real.exp_add]
        have hx0 : x + -x = 0 := by ring
        rw [hx0, Real.exp_zero]
      have h2 : 1 / (32 * Real.exp (-x)) = Real.exp x / 32 := by
        calc
          1 / (32 * Real.exp (-x))
              = (Real.exp x * Real.exp (-x)) / (32 * Real.exp (-x)) := by rw [hxmul]
          _ = Real.exp x / 32 := by
                field_simp [Real.exp_ne_zero]
      have h3 : Real.exp x / 32 ≤ Real.exp x := by
        nlinarith [Real.exp_pos x]
      linarith
    have hKinv : 1 / (K : ℝ) ≤ 64 * hsep := by
      have hfl := Nat.lt_floor_add_one (1 / (32 * hsep))
      have hfl' : 1 / (32 * hsep) < (K : ℝ) + 1 := by simpa [K] using hfl
      have hKadd : (K : ℝ) + 1 ≤ 2 * (K : ℝ) := by
        have hKge1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
        linarith
      have hlt : 1 / (32 * hsep) < 2 * (K : ℝ) := lt_of_lt_of_le hfl' hKadd
      have hmul := (div_lt_iff₀ h32hpos).mp hlt
      rw [div_le_iff₀ hKposR]
      nlinarith [hmul]
    have hTail : ∀ k : ℕ, m ≤ 200 * (Q - 1) * k →
        (2 * ρ) ^ k * 2 ^ m ≤ pTail := by
      intro k hk
      have hk_cast : (m : ℝ) ≤ 200 * ((Q - 1 : ℕ) : ℝ) * (k : ℝ) := by
        exact_mod_cast hk
      have hk_ge : (m : ℝ) / (200 * ((Q - 1 : ℕ) : ℝ)) ≤ (k : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hk_cast]
      have h2rho_pow : (2 * ρ) ^ k = Real.exp (-(20 / cQ) * (k : ℝ)) := by
        rw [htwoρ, ← Real.exp_nat_mul]
        congr 1
        ring
      have hc20pos : 0 < 20 / cQ := by positivity
      have hexp_k_le : -(20 / cQ) * (k : ℝ) ≤
          -(20 / cQ) * ((m : ℝ) / (200 * ((Q - 1 : ℕ) : ℝ))) := by
        have h := mul_le_mul_of_nonneg_left hk_ge hc20pos.le
        linarith
      have hcoeff_eq : (20 / cQ) / (200 * ((Q - 1 : ℕ) : ℝ)) =
          40 * Real.log (Q : ℝ) / b := by
        dsimp [cQ]
        field_simp [hb0.ne', hlogQpos.ne', hQm1posR.ne']
        ring
      have hrew_expr : -(20 / cQ) * ((m : ℝ) / (200 * ((Q - 1 : ℕ) : ℝ))) =
          -(40 * Real.log (Q : ℝ) / b) * (m : ℝ) := by
        rw [show -(20 / cQ) * ((m : ℝ) / (200 * ((Q - 1 : ℕ) : ℝ))) =
            -((20 / cQ) / (200 * ((Q - 1 : ℕ) : ℝ))) * (m : ℝ) by
              field_simp [hQm1posR.ne']]
        rw [hcoeff_eq]
      have hm_lower_m : (40 * Real.log (Q : ℝ) / b) * (m : ℝ) ≥ 20 * x := by
        have hcoefpos : 0 < 40 * Real.log (Q : ℝ) / b := by positivity
        have h := mul_le_mul_of_nonneg_left hm_lower hcoefpos.le
        have hEq : (40 * Real.log (Q : ℝ) / b) *
            ((b / (2 * Real.log (Q : ℝ))) * x) = 20 * x := by
          field_simp [hb0.ne', hlogQpos.ne']
          ring
        rw [hEq] at h
        exact h
      have hexp_le : -(20 / cQ) * (k : ℝ) ≤ -(20 * x) := by
        calc
          -(20 / cQ) * (k : ℝ)
              ≤ -(20 / cQ) * ((m : ℝ) / (200 * ((Q - 1 : ℕ) : ℝ))) := hexp_k_le
          _ = -(40 * Real.log (Q : ℝ) / b) * (m : ℝ) := hrew_expr
          _ = -((40 * Real.log (Q : ℝ) / b) * (m : ℝ)) := by ring
          _ ≤ -(20 * x) := by linarith [hm_lower_m]
      have h2rho_le : (2 * ρ) ^ k ≤ Real.exp (-(20 * x)) := by
        rw [h2rho_pow]
        exact Real.exp_le_exp.mpr hexp_le
      have hm_mul_logQ : (m : ℝ) * Real.log (Q : ℝ) ≤ b * x := by
        have h := mul_le_mul_of_nonneg_right hmlog_le hlogQpos.le
        have hEq : (b * x / Real.log (Q : ℝ)) * Real.log (Q : ℝ) = b * x := by
          field_simp [hlogQpos.ne']
        rwa [hEq] at h
      have h2m_le : (2 : ℝ) ^ m ≤ Real.exp x := by
        have h2exp : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        have h2pow : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
          calc
            (2 : ℝ) ^ m = (Real.exp (Real.log 2)) ^ m := by
              exact congrArg (fun t : ℝ => t ^ m) h2exp
            _ = Real.exp ((m : ℝ) * Real.log 2) := by
              rw [← Real.exp_nat_mul]
        rw [h2pow]
        apply Real.exp_le_exp.mpr
        have hlog2le : Real.log 2 ≤ Real.log (Q : ℝ) := by
          have h2Q : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
          exact Real.log_le_log (by norm_num) h2Q
        have hstep1 : (m : ℝ) * Real.log 2 ≤ (m : ℝ) * Real.log (Q : ℝ) :=
          mul_le_mul_of_nonneg_left hlog2le (by positivity)
        have hstep2 : (m : ℝ) * Real.log (Q : ℝ) ≤ x := by
          have hbx : b * x ≤ 1 * x := mul_le_mul_of_nonneg_right hb1.le hxpos.le
          linarith
        linarith
      calc
        (2 * ρ) ^ k * 2 ^ m
            ≤ Real.exp (-(20 * x)) * Real.exp x :=
              mul_le_mul h2rho_le h2m_le (by positivity) (Real.exp_pos _).le
        _ = Real.exp (-(19 * x)) := by
              rw [← Real.exp_add]
              congr 1
              ring
        _ ≤ Real.exp (-(10 * x)) := by
              apply Real.exp_le_exp.mpr
              nlinarith [hxpos]
    have helig :
        ((eligibleFin E ((m : ℝ) * (Q : ℝ) * (L x) ^ 2 / ρ)
          (((Q - 1 : ℕ) : ℝ) * Real.exp x) ρ).card : ℝ) ≤ Celig := by
      dsimp [Celig]
      have hHnonneg : 0 ≤ (m : ℝ) * (Q : ℝ) * (L x) ^ 2 / ρ := by positivity
      have hUnonneg : 0 ≤ ((Q - 1 : ℕ) : ℝ) * Real.exp x := by positivity
      have hHbound : (m : ℝ) * (Q : ℝ) * (L x) ^ 2 / ρ ≤
          CH * x ^ (1 + (0 : ℝ)) * (L x) ^ 2 := by
        have hxpow : x ^ (1 + (0 : ℝ)) = x := by
          rw [show (1 : ℝ) + 0 = 1 by norm_num, Real.rpow_one]
        have hnum : (m : ℝ) * (Q : ℝ) * (L x) ^ 2 ≤
            (2 * x) * (Q : ℝ) * (L x) ^ 2 := by
          have h := mul_le_mul_of_nonneg_right hm_le2x
            (by positivity : 0 ≤ (Q : ℝ) * (L x) ^ 2)
          nlinarith [h]
        calc
          (m : ℝ) * (Q : ℝ) * (L x) ^ 2 / ρ
              ≤ ((2 * x) * (Q : ℝ) * (L x) ^ 2) / ρ :=
                div_le_div_of_nonneg_right hnum hρ0.le
          _ = (2 * (Q : ℝ) / ρ) * x * (L x) ^ 2 := by
                field_simp [hρ0.ne']
          _ = CH * x ^ (1 + (0 : ℝ)) * (L x) ^ 2 := by
                rw [hxpow]
      have hUbound : ((Q - 1 : ℕ) : ℝ) * Real.exp x ≤
          CU * Real.exp x := by
        dsimp [CU]
        rfl
      exact hdfc x hxdfc E hE
        ((m : ℝ) * (Q : ℝ) * (L x) ^ 2 / ρ)
        (((Q - 1 : ℕ) : ℝ) * Real.exp x)
        hHnonneg hUnonneg hHbound hUbound
    have hcard_diffLarge_le : ((diffLarge m Q).card : ℝ) ≤ Real.exp (β * x) := by
      have hQ1le : 1 ≤ Q := by omega
      have hsub : diffLarge m Q ⊆ diffBox m Q := by
        intro d hd
        exact (Finset.mem_filter.mp hd).1
      have hcardNat : (diffLarge m Q).card ≤ (2 * Q - 1) ^ m := by
        calc
          (diffLarge m Q).card ≤ (diffBox m Q).card := Finset.card_le_card hsub
          _ = (2 * Q - 1) ^ m := card_diffBox m Q hQ1le
      have hcardReal : ((diffLarge m Q).card : ℝ) ≤ (((2 * Q - 1) ^ m : ℕ) : ℝ) := by
        exact_mod_cast hcardNat
      have hbasecast : ((2 * Q - 1 : ℕ) : ℝ) = 2 * (Q : ℝ) - 1 := by
        have hle : 1 ≤ 2 * Q := by omega
        rw [Nat.cast_sub hle]
        push_cast
        ring
      have hcastpow : (((2 * Q - 1) ^ m : ℕ) : ℝ) = (2 * (Q : ℝ) - 1) ^ m := by
        rw [Nat.cast_pow, hbasecast]
      have hQ2R : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
      have h2Q1_pos : 0 < 2 * (Q : ℝ) - 1 := by linarith
      have hlog2Q1pos : 0 < Real.log (2 * (Q : ℝ) - 1) := Real.log_pos (by linarith)
      have hmul_log_le : (m : ℝ) * Real.log (2 * (Q : ℝ) - 1) ≤ β * x := by
        have h := mul_le_mul_of_nonneg_right hmlog_le hlog2Q1pos.le
        have hβeq : β * x =
            (b * x / Real.log (Q : ℝ)) * Real.log (2 * (Q : ℝ) - 1) := by
          dsimp [β]
          field_simp [hlogQpos.ne']
        rw [hβeq]
        exact h
      have hpow_exp : (2 * (Q : ℝ) - 1) ^ m ≤ Real.exp (β * x) := by
        calc
          (2 * (Q : ℝ) - 1) ^ m
              = (2 * (Q : ℝ) - 1) ^ ((m : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
          _ = Real.exp (Real.log (2 * (Q : ℝ) - 1) * (m : ℝ)) :=
                Real.rpow_def_of_pos h2Q1_pos _
          _ = Real.exp ((m : ℝ) * Real.log (2 * (Q : ℝ) - 1)) := by
                rw [mul_comm]
          _ ≤ Real.exp (β * x) := Real.exp_le_exp.mpr hmul_log_le
      calc
        ((diffLarge m Q).card : ℝ) ≤ ((2 * (Q : ℝ) - 1) ^ m) := by
          rw [← hcastpow]
          exact hcardReal
        _ ≤ Real.exp (β * x) := hpow_exp
    have hcard_diffSmall_le : ((diffSmallNZ m Q).card : ℝ) ≤ Real.exp (βsmall * x) := by
      have hsub : diffSmallNZ m Q ⊆ (diffBox m Q).filter
          (fun d => 100 * (supportOf d).card < m) := by
        intro d hd
        exact (Finset.mem_erase.mp hd).2
      have hcardNat : (diffSmallNZ m Q).card ≤
          (((diffBox m Q).filter fun d => 100 * (supportOf d).card < m).card) :=
        Finset.card_le_card hsub
      have hsmallNat : (((diffBox m Q).filter fun d => 100 * (supportOf d).card < m).card) ≤
          2 ^ m * (2 * Q) ^ (m / 100) := card_small_support_le m Q hQ2
      have hcardNat' : (diffSmallNZ m Q).card ≤ 2 ^ m * (2 * Q) ^ (m / 100) :=
        hcardNat.trans hsmallNat
      have hcardReal : ((diffSmallNZ m Q).card : ℝ) ≤
          ((2 ^ m * (2 * Q) ^ (m / 100) : ℕ) : ℝ) := by exact_mod_cast hcardNat'
      have h2exp : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      have h2pow : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
        calc
          (2 : ℝ) ^ m = (Real.exp (Real.log 2)) ^ m := by
            exact congrArg (fun t : ℝ => t ^ m) h2exp
          _ = Real.exp ((m : ℝ) * Real.log 2) := by
            rw [← Real.exp_nat_mul]
      have hQ2pos : 0 < 2 * (Q : ℝ) := by positivity
      have h2Qpow : (2 * (Q : ℝ)) ^ (m / 100) =
          Real.exp (Real.log (2 * (Q : ℝ)) * ((m / 100 : ℕ) : ℝ)) := by
        calc
          (2 * (Q : ℝ)) ^ (m / 100)
              = (2 * (Q : ℝ)) ^ ((m / 100 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
          _ = Real.exp (Real.log (2 * (Q : ℝ)) * ((m / 100 : ℕ) : ℝ)) :=
                Real.rpow_def_of_pos hQ2pos _
      have hsmall_pow_le : (2 : ℝ) ^ m * (2 * (Q : ℝ)) ^ (m / 100) ≤
          Real.exp (βsmall * x) := by
        rw [h2pow, h2Qpow, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlog2Qpos : 0 < Real.log (2 * (Q : ℝ)) := by
          apply Real.log_pos
          have : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
          linarith
        have ht_le : ((m / 100 : ℕ) : ℝ) ≤ (m : ℝ) / 100 := by
          have hnat : 100 * (m / 100) ≤ m := Nat.mul_div_le m 100
          have hcast : (100 : ℝ) * ((m / 100 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
          linarith
        have hstep_t : Real.log (2 * (Q : ℝ)) * ((m / 100 : ℕ) : ℝ) ≤
            Real.log (2 * (Q : ℝ)) * ((m : ℝ) / 100) :=
          mul_le_mul_of_nonneg_left ht_le hlog2Qpos.le
        have hlog_sum_nonneg : 0 ≤ Real.log 2 + (1 / 100) * Real.log (2 * (Q : ℝ)) := by
          have hpos : 0 < (1 / 100 : ℝ) * Real.log (2 * (Q : ℝ)) :=
            mul_pos (by norm_num) hlog2Qpos
          linarith
        have hm_le_coef : (m : ℝ) *
              (Real.log 2 + (1 / 100) * Real.log (2 * (Q : ℝ))) ≤
            (b * x / Real.log (Q : ℝ)) *
              (Real.log 2 + (1 / 100) * Real.log (2 * (Q : ℝ))) :=
          mul_le_mul_of_nonneg_right hmlog_le hlog_sum_nonneg
        have hβsmall_eq : βsmall * x =
            (b * x / Real.log (Q : ℝ)) *
              (Real.log 2 + (1 / 100) * Real.log (2 * (Q : ℝ))) := by
          dsimp [βsmall]
          field_simp [hlogQpos.ne']
        calc
          (m : ℝ) * Real.log 2 +
              Real.log (2 * (Q : ℝ)) * ((m / 100 : ℕ) : ℝ)
              ≤ (m : ℝ) * Real.log 2 +
                  Real.log (2 * (Q : ℝ)) * ((m : ℝ) / 100) := by linarith [hstep_t]
          _ = (m : ℝ) * (Real.log 2 + (1 / 100) * Real.log (2 * (Q : ℝ))) := by ring
          _ ≤ (b * x / Real.log (Q : ℝ)) *
                (Real.log 2 + (1 / 100) * Real.log (2 * (Q : ℝ))) := hm_le_coef
          _ = βsmall * x := hβsmall_eq.symm
      have hcast_eq : ((2 ^ m * (2 * Q) ^ (m / 100) : ℕ) : ℝ) =
          (2 : ℝ) ^ m * (2 * (Q : ℝ)) ^ (m / 100) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
        have h2Qcast : ((2 * Q : ℕ) : ℝ) = 2 * (Q : ℝ) := by push_cast; ring
        rw [h2Qcast]
      calc
        ((diffSmallNZ m Q).card : ℝ)
            ≤ ((2 ^ m * (2 * Q) ^ (m / 100) : ℕ) : ℝ) := hcardReal
        _ = (2 : ℝ) ^ m * (2 * (Q : ℝ)) ^ (m / 100) := hcast_eq
        _ ≤ Real.exp (βsmall * x) := hsmall_pow_le
    have hlargeA : ((diffLarge m Q).card : ℝ) *
        ((4 / (K : ℝ)) * (2 * Celig)) ≤ 1 / 4 := by
      have hCelig_pos : 0 < Celig := by dsimp [Celig]; exact Real.exp_pos _
      have hcoef : 4 / (K : ℝ) ≤ 256 * hsep := by
        calc
          4 / (K : ℝ) = 4 * (1 / (K : ℝ)) := by ring
          _ ≤ 4 * (64 * hsep) := mul_le_mul_of_nonneg_left hKinv (by norm_num)
          _ = 256 * hsep := by ring
      have hcoef2 : (4 / (K : ℝ)) * (2 * Celig) ≤ 512 * hsep * Celig := by
        have h2C : 0 ≤ 2 * Celig := by linarith
        have h := mul_le_mul_of_nonneg_right hcoef h2C
        calc
          (4 / (K : ℝ)) * (2 * Celig) ≤ (256 * hsep) * (2 * Celig) := h
          _ = 512 * hsep * Celig := by ring
      have h4K_nonneg : 0 ≤ 4 / (K : ℝ) := div_nonneg (by norm_num) hKposR.le
      have h2C_nonneg : 0 ≤ 2 * Celig := by linarith
      have hsecond_nonneg : 0 ≤ (4 / (K : ℝ)) * (2 * Celig) :=
        mul_nonneg h4K_nonneg h2C_nonneg
      have hstep : ((diffLarge m Q).card : ℝ) * ((4 / (K : ℝ)) * (2 * Celig)) ≤
          Real.exp (β * x) * (512 * hsep * Celig) :=
        mul_le_mul hcard_diffLarge_le hcoef2 hsecond_nonneg (Real.exp_pos _).le
      have hRHS : Real.exp (β * x) * (512 * hsep * Celig) ≤ 1 / 4 := by
        have hcombine : Real.exp (β * x) * (512 * hsep * Celig) =
            512 * x ^ B * Real.exp (-(((theta 0 - β) / 2) * x)) := by
          rw [hsep_eq]
          dsimp [Celig]
          calc
            Real.exp (β * x) * (512 * (x ^ B * Real.exp (-x)) *
                Real.exp ((1 - theta 0 + ε1) * x))
                = 512 * x ^ B * (Real.exp (β * x) * Real.exp (-x) *
                    Real.exp ((1 - theta 0 + ε1) * x)) := by ring
            _ = 512 * x ^ B * Real.exp (β * x + -x + (1 - theta 0 + ε1) * x) := by
                  rw [← Real.exp_add, ← Real.exp_add]
            _ = 512 * x ^ B * Real.exp (-(((theta 0 - β) / 2) * x)) := by
                  congr 2
                  dsimp [ε1]
                  ring
        rw [hcombine]
        have hc : 0 ≤ Real.exp (-(((theta 0 - β) / 2) * x)) := (Real.exp_pos _).le
        have h512 := mul_le_mul_of_nonneg_right hexptailpow hc
        have hprod : Real.exp (((theta 0 - β) / 4) * x) *
              Real.exp (-(((theta 0 - β) / 2) * x)) =
            Real.exp (-(((theta 0 - β) / 4) * x)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc
          512 * x ^ B * Real.exp (-(((theta 0 - β) / 2) * x))
              ≤ Real.exp (((theta 0 - β) / 4) * x) *
                  Real.exp (-(((theta 0 - β) / 2) * x)) := h512
          _ = Real.exp (-(((theta 0 - β) / 4) * x)) := hprod
          _ ≤ 1 / 4 := hexptailExp
      calc
        ((diffLarge m Q).card : ℝ) * ((4 / (K : ℝ)) * (2 * Celig))
            ≤ Real.exp (β * x) * (512 * hsep * Celig) := hstep
        _ ≤ 1 / 4 := hRHS
    have hlargeB : ((diffLarge m Q).card : ℝ) *
        ((4 / (K : ℝ)) * ((2 * (K : ℝ) + 1) * pTail)) ≤ 1 / 4 := by
      have hpTail_pos : 0 < pTail := by dsimp [pTail]; exact Real.exp_pos _
      have hcoefB : (4 / (K : ℝ)) * (2 * (K : ℝ) + 1) ≤ 12 := by
        have hsplit : (4 / (K : ℝ)) * (2 * (K : ℝ) + 1) = 8 + 4 / (K : ℝ) := by
          field_simp [hKposR.ne']
          ring
        have h4le : 4 / (K : ℝ) ≤ 4 := by
          have h1 : 4 * (1 / (K : ℝ)) ≤ 4 * (64 * hsep) :=
            mul_le_mul_of_nonneg_left hKinv (by norm_num)
          have h2 : 4 * (64 * hsep) = 256 * hsep := by ring
          have h3 : 256 * hsep ≤ 4 := by nlinarith [hsep_le64]
          have hrew : 4 / (K : ℝ) = 4 * (1 / (K : ℝ)) := by ring
          linarith
        rw [hsplit]
        linarith
      have hstep1 : ((4 / (K : ℝ)) * (2 * (K : ℝ) + 1)) * pTail ≤ 12 * pTail :=
        mul_le_mul_of_nonneg_right hcoefB hpTail_pos.le
      have hstep2 : ((diffLarge m Q).card : ℝ) *
            ((4 / (K : ℝ)) * ((2 * (K : ℝ) + 1) * pTail)) ≤
          Real.exp (β * x) * (12 * pTail) := by
        have hrew : (4 / (K : ℝ)) * ((2 * (K : ℝ) + 1) * pTail) =
            ((4 / (K : ℝ)) * (2 * (K : ℝ) + 1)) * pTail := by ring
        rw [hrew]
        have h4K_nonneg : 0 ≤ 4 / (K : ℝ) := div_nonneg (by norm_num) hKposR.le
        have h2K1_nonneg : 0 ≤ 2 * (K : ℝ) + 1 := by linarith
        have hsecond_nonneg : 0 ≤ ((4 / (K : ℝ)) * (2 * (K : ℝ) + 1)) * pTail :=
          mul_nonneg (mul_nonneg h4K_nonneg h2K1_nonneg) hpTail_pos.le
        exact mul_le_mul hcard_diffLarge_le hstep1 hsecond_nonneg (Real.exp_pos _).le
      have hRHSB : Real.exp (β * x) * (12 * pTail) ≤ 1 / 4 := by
        have hpTail_eq : pTail = Real.exp (-(10 * x)) := rfl
        have hcombine : Real.exp (β * x) * (12 * pTail) =
            12 * Real.exp (-((10 - β) * x)) := by
          rw [hpTail_eq]
          calc
            Real.exp (β * x) * (12 * Real.exp (-(10 * x)))
                = 12 * (Real.exp (β * x) * Real.exp (-(10 * x))) := by ring
            _ = 12 * Real.exp (β * x + -(10 * x)) := by rw [← Real.exp_add]
            _ = 12 * Real.exp (-((10 - β) * x)) := by
                  congr 2
                  ring
        rw [hcombine]
        have hmul := mul_le_mul_of_nonneg_left hexptailSecond (by norm_num : (0 : ℝ) ≤ 12)
        calc
          12 * Real.exp (-((10 - β) * x)) ≤ 12 * (1 / 48) := hmul
          _ = 1 / 4 := by norm_num
      calc
        ((diffLarge m Q).card : ℝ) *
            ((4 / (K : ℝ)) * ((2 * (K : ℝ) + 1) * pTail))
            ≤ Real.exp (β * x) * (12 * pTail) := hstep2
        _ ≤ 1 / 4 := hRHSB
    have hlarge : ((diffLarge m Q).card : ℝ) *
        ((4 / (K : ℝ)) * (2 * Celig + (2 * (K : ℝ) + 1) * pTail)) ≤ 1 / 2 := by
      have hsplit : ((diffLarge m Q).card : ℝ) *
            ((4 / (K : ℝ)) * (2 * Celig + (2 * (K : ℝ) + 1) * pTail)) =
          ((diffLarge m Q).card : ℝ) * ((4 / (K : ℝ)) * (2 * Celig)) +
          ((diffLarge m Q).card : ℝ) *
            ((4 / (K : ℝ)) * ((2 * (K : ℝ) + 1) * pTail)) := by ring
      rw [hsplit]
      linarith [hlargeA, hlargeB]
    have hsmallTerm : ((diffSmallNZ m Q).card : ℝ) * Real.exp (-(x / 10)) ≤ 1 / 4 := by
      have hexp_pos : 0 < Real.exp (-(x / 10)) := Real.exp_pos _
      have h1 := mul_le_mul_of_nonneg_right hcard_diffSmall_le hexp_pos.le
      have hcombine : Real.exp (βsmall * x) * Real.exp (-(x / 10)) =
          Real.exp (-((1 / 10 - βsmall) * x)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        ((diffSmallNZ m Q).card : ℝ) * Real.exp (-(x / 10))
            ≤ Real.exp (βsmall * x) * Real.exp (-(x / 10)) := h1
        _ = Real.exp (-((1 / 10 - βsmall) * x)) := hcombine
        _ ≤ 1 / 4 := hexpsmallTail
    have hTotal : ((diffLarge m Q).card : ℝ) *
        ((4 / (K : ℝ)) * (2 * Celig + (2 * (K : ℝ) + 1) * pTail)) +
      ((diffSmallNZ m Q).card : ℝ) * Real.exp (-(x / 10)) < 1 := by
      linarith [hlarge, hsmallTerm]
    obtain ⟨f, u, hf_mem, hu_mem, hgood⟩ := exists_good_ap_data
      (x := x) (m := m) (Q := Q) (K := K) (E := E)
      (h := hsep) (ρ := ρ) (Celig := Celig) (pTail := pTail)
      hE hQ2 hm_pos h2mE hLpos hxpos hsep_pos hρ0 hρhalf hKpos hKexp
      hsep_pos.le hKh hUbigCond hstep_pos hmL2ge1 helig hTail hAlower hspace
      hbigfrac hprefixE hTotal
    classical
    let S : Finset ℕ := Finset.univ.image f
    have hS_def : S = Finset.univ.image f := rfl
    have hf_inj : Function.Injective f := (mem_injSamples_iff.mp hf_mem).2
    have hfE : ∀ i, f i ∈ E := (mem_injSamples_iff.mp hf_mem).1
    have hS_sub : S ⊆ E := by
      intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨i, _, rfl⟩ := hp
      exact hfE i
    have hS_card : S.card = m := by
      dsimp [S]
      rw [Finset.card_image_of_injective (s := Finset.univ) (f := f) hf_inj]
      simp
    let w : ℕ → ℕ := fun p =>
      if h : ∃ i : Fin m, f i = p then u (Classical.choose h) + 1 else 1
    have hw_f : ∀ i, w (f i) = u i + 1 := by
      intro i
      have hex : ∃ j : Fin m, f j = f i := ⟨i, rfl⟩
      dsimp [w]
      rw [dite_eq_left hex]
      have hchoose : Classical.choose hex = i := hf_inj (Classical.choose_spec hex)
      rw [hchoose]
    have hw_prop : ∀ p ∈ S, 1 ≤ w p ∧ w p ≤ apStepCap x m Q p := by
      intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨i, _, rfl⟩ := hp
      rw [hw_f i]
      have hu_lt : u i < apStepCap x m Q (f i) := (mem_wBox_iff.mp hu_mem) i
      constructor
      · omega
      · exact Nat.succ_le_of_lt hu_lt
    have hsep_pair : ∀ j j' : ℕ → ℕ,
        (∀ p ∈ S, j p < Q) → (∀ p ∈ S, j' p < Q) →
        (∃ p ∈ S, j p ≠ j' p) →
        hsep < |apSum S w j - apSum S w j'| := by
      intro j j' hj hj' hdiff
      let d : Fin m → ℤ := fun i =>
        ((j (f i) : ℕ) : ℤ) - ((j' (f i) : ℕ) : ℤ)
      have hfiS : ∀ i, f i ∈ S := by
        intro i
        dsimp [S]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      have hdBox : d ∈ diffBox m Q := by
        rw [mem_diffBox_iff]
        intro i
        have hjlt : j (f i) < Q := hj (f i) (hfiS i)
        have hj'lt : j' (f i) < Q := hj' (f i) (hfiS i)
        have hjle : (j (f i) : ℤ) ≤ ((Q - 1 : ℕ) : ℤ) := by
          exact_mod_cast (show j (f i) ≤ Q - 1 by omega)
        have hj'le : (j' (f i) : ℤ) ≤ ((Q - 1 : ℕ) : ℤ) := by
          exact_mod_cast (show j' (f i) ≤ Q - 1 by omega)
        have hjn : (0 : ℤ) ≤ (j (f i) : ℕ) := by exact_mod_cast Nat.zero_le _
        have hj'n : (0 : ℤ) ≤ (j' (f i) : ℕ) := by exact_mod_cast Nat.zero_le _
        dsimp [d]
        rw [abs_le]
        constructor <;> omega
      have hdne : d ≠ 0 := by
        intro hd0
        obtain ⟨p, hpS, hpne⟩ := hdiff
        rw [Finset.mem_image] at hpS
        obtain ⟨i, _, rfl⟩ := hpS
        have hid : d i = 0 := by rw [hd0]; rfl
        dsimp [d] at hid
        have hcast : (j (f i) : ℤ) = (j' (f i) : ℤ) := by omega
        have hnat : j (f i) = j' (f i) := by exact_mod_cast hcast
        exact hpne hnat
      have hgood_d := hgood d hdBox hdne
      have hgood_d' : hsep < |apDiffSum f
          (fun i => ((j (f i) : ℕ) : ℤ) - ((j' (f i) : ℕ) : ℤ)) u| := by
        simpa [d] using hgood_d
      rwa [apDiffSum_eq_apSum_sub f hf_inj hS_def u j j' w hw_f] at hgood_d'
    have hmass : ∀ j : ℕ → ℕ, (∀ p ∈ S, j p < Q) →
        apSum S w j ≤ (L x) ^ (-(2 : ℝ)) := by
      intro j hj
      apply apSum_mass_le (m := m) (Q := Q) (S := S) (x := x) (w := w) (j := j)
        hS_card hm_pos hQ2 hLpos ?_ ?_ hj
      · intro p hp
        exact hprime p (hS_sub hp)
      · intro p hp
        exact (hw_prop p hp).2
    constructor
    · dsimp [APProductGood]
      refine ⟨S, hS_sub, hS_card, w, hw_prop, hsep_pair, hmass⟩
    · exact apLogCount_of_Q hb_nonneg hxpos.le hQ2
  rw [Filter.eventually_atTop] at hev
  exact hev

end

end P312III
