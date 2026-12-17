import P312III.Thm2Aux
import P312III.Discrete41Main
import P312III.Statements

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

@[expose] public section

namespace P312III

open Filter Finset

noncomputable section

/-! ### Auxiliary elementary estimates -/

lemma theta_lt_one {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1 / 2 - delta) : theta a < 1 := by
  unfold theta
  have hden := theta_denominator_pos ha
  have hnum : 0 < delta + a := by linarith [delta_pos]
  have hfrac : 0 < (delta + a) / (1 / 2 - delta - a) := div_pos hnum hden
  linarith

lemma eventually_log_le_mul_rpow {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, L x ≤ c * x ^ s := by
  have h := (isLittleO_log_rpow_atTop hs).def hc
  filter_upwards [h, eventually_L_pos, eventually_x_pos] with x hx hL hxpos
  have hx' : |Real.log x| ≤ c * |x ^ s| := by
    simpa [Real.norm_eq_abs] using hx
  have hleft : |Real.log x| = L x := abs_of_pos hL
  have hright : |x ^ s| = x ^ s := abs_of_nonneg (Real.rpow_nonneg hxpos.le s)
  calc
    L x = |Real.log x| := hleft.symm
    _ ≤ c * |x ^ s| := hx'
    _ = c * x ^ s := by rw [hright]

lemma m2_le_101_mul {x : ℝ} (hx1 : 1 ≤ x) : (m2 x : ℝ) ≤ 101 * x := by
  have hx0 : 0 ≤ x := by linarith
  unfold m2
  have h1 : ((⌈100 * x⌉₊ : ℕ) : ℝ) ≤ ((⌊100 * x⌋₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.ceil_le_floor_add_one (100 * x)
  have h2 : ((⌊100 * x⌋₊ : ℝ)) ≤ 100 * x := Nat.floor_le (by nlinarith)
  have h1' : ((⌈100 * x⌉₊ : ℕ) : ℝ) ≤ 100 * x + 1 := by
    push_cast at h1
    linarith
  nlinarith

lemma eventually_two_mul_m2_le_N : ∀ᶠ x : ℝ in atTop, 2 * m2 x ≤ N x := by
  have hlog := eventually_log_le_mul_rpow (s := 1 - delta) (c := 1 / 202)
    (by norm_num [delta]) (by norm_num)
  filter_upwards [hlog, eventually_one_le_x, eventually_L_pos] with x hlogx hx1 hLpos
  have hxpos : 0 < x := by linarith
  have hmm := m2_le_101_mul hx1
  have hNge : x ^ (2 - delta) / L x ≤ (N x : ℝ) := by
    unfold N
    have hceil1 : x ^ (2 - delta) ≤ (⌈x ^ (2 - delta)⌉₊ : ℝ) := Nat.le_ceil _
    have hceil2 : ((⌈x ^ (2 - delta)⌉₊ : ℝ) / L x) ≤
        (⌈((⌈x ^ (2 - delta)⌉₊ : ℝ) / L x)⌉₊ : ℝ) := Nat.le_ceil _
    exact (div_le_div_of_nonneg_right hceil1 hLpos.le).trans hceil2
  have h202L : 202 * L x ≤ x ^ (1 - delta) := by
    have h := mul_le_mul_of_nonneg_left hlogx (by norm_num : (0 : ℝ) ≤ 202)
    have hEq : 202 * ((1 / 202) * x ^ (1 - delta)) = x ^ (1 - delta) := by
      field_simp
    linarith
  have hxpow : x * x ^ (1 - delta) = x ^ (2 - delta) := by
    calc
      x * x ^ (1 - delta) = x ^ (1 : ℝ) * x ^ (1 - delta) := by rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) + (1 - delta)) := by rw [Real.rpow_add hxpos]
      _ = x ^ (2 - delta) := by congr 1; ring
  have h1 : 202 * x ≤ x ^ (2 - delta) / L x := by
    rw [le_div_iff₀ hLpos]
    calc
      202 * x * L x = x * (202 * L x) := by ring
      _ ≤ x * x ^ (1 - delta) := mul_le_mul_of_nonneg_left h202L hxpos.le
      _ = x ^ (2 - delta) := hxpow
  have hm22 : ((2 * m2 x : ℕ) : ℝ) ≤ 202 * x := by
    have h2 := mul_le_mul_of_nonneg_left hmm (by norm_num : (0 : ℝ) ≤ 2)
    push_cast
    linarith
  have hfinal : ((2 * m2 x : ℕ) : ℝ) ≤ (N x : ℝ) := by
    calc
      ((2 * m2 x : ℕ) : ℝ) ≤ 202 * x := hm22
      _ ≤ x ^ (2 - delta) / L x := h1
      _ ≤ (N x : ℝ) := hNge
  exact_mod_cast hfinal

lemma eventually_exp_ge {c K : ℝ} (hc : 0 < c) (hK : 1 < K) :
    ∀ᶠ x : ℝ in atTop, K ≤ Real.exp (c * x) := by
  have hlogpos : 0 < Real.log K := Real.log_pos hK
  filter_upwards [eventually_ge_atTop (Real.log K / c)] with x hx
  have hlog : Real.log K ≤ c * x := by
    have h := mul_le_mul_of_nonneg_left hx hc.le
    have hEq : c * (Real.log K / c) = Real.log K := by
      field_simp [hc.ne']
    linarith
  have h := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log (by linarith : (0 : ℝ) < K)] at h

lemma eventually_const_mul_self_mul_exp_neg_le (K c : ℝ) (hK : 0 ≤ K) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, K * x * Real.exp (-c * x) ≤ 1 / 2 := by
  have hhalf : 0 < c / 2 := by positivity
  have hpoly := eventually_const_mul_pow_le_exp_mul K 1 (c := c / 2) hhalf
  have hpoly' : ∀ᶠ x : ℝ in atTop, K * x ≤ Real.exp ((c / 2) * x) := by
    simpa using hpoly
  have hexp2 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ Real.exp ((c / 2) * x) :=
    eventually_exp_ge hhalf (by norm_num)
  filter_upwards [hpoly', hexp2] with x hpolyx hexp2x
  have hstep1 : K * x * Real.exp (-(c / 2) * x) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hpolyx (Real.exp_pos (-(c / 2) * x)).le
    have hmul : Real.exp ((c / 2) * x) * Real.exp (-(c / 2) * x) = 1 := by
      rw [← Real.exp_add]
      have harg : (c / 2) * x + -(c / 2) * x = 0 := by ring
      rw [harg, Real.exp_zero]
    calc
      K * x * Real.exp (-(c / 2) * x)
          ≤ Real.exp ((c / 2) * x) * Real.exp (-(c / 2) * x) := h
      _ = 1 := hmul
  have hstep2 : Real.exp (-(c / 2) * x) ≤ 1 / 2 := by
    have hinv : Real.exp (-(c / 2) * x) = (Real.exp ((c / 2) * x))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [hinv]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hexp2x
    simpa [one_div] using h
  have hdec : Real.exp (-c * x) =
      Real.exp (-(c / 2) * x) * Real.exp (-(c / 2) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hdec]
  calc
    K * x * (Real.exp (-(c / 2) * x) * Real.exp (-(c / 2) * x))
        = (K * x * Real.exp (-(c / 2) * x)) * Real.exp (-(c / 2) * x) := by ring
    _ ≤ 1 * (1 / 2) :=
          mul_le_mul hstep1 hstep2 (Real.exp_pos _).le (by norm_num)
    _ = 1 / 2 := by norm_num

lemma pow_two_floor_le_exp {x : ℝ} (hx : 0 ≤ x) :
    (2 : ℝ) ^ (Nat.floor x) ≤ Real.exp x := by
  have hJ : ((Nat.floor x : ℕ) : ℝ) ≤ x := Nat.floor_le hx
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)]
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h
    exact h
  calc
    (2 : ℝ) ^ (Nat.floor x) = (2 : ℝ) ^ ((Nat.floor x : ℕ) : ℝ) :=
      (Real.rpow_natCast 2 (Nat.floor x)).symm
    _ ≤ (2 : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le (by norm_num) hJ
    _ = Real.exp (x * Real.log 2) := by
      rw [Real.rpow_def_of_pos (x := (2 : ℝ)) (by norm_num) x, mul_comm (Real.log 2) x]
    _ ≤ Real.exp x := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hlog2_le1 hx
      nlinarith

lemma half_pow_m2_le_exp_neg {x : ℝ} (hx1 : 1 ≤ x) :
    ((1 / 2 : ℝ) ^ (m2 x)) ≤ Real.exp (-x) := by
  have hx0 : 0 ≤ x := by linarith
  have h100x_le : 100 * x ≤ (m2 x : ℝ) := by
    unfold m2
    exact Nat.le_ceil _
  have hlog2 : (1 : ℝ) ≤ 100 * Real.log 2 := by
    nlinarith [Real.log_two_gt_d9]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m2 x) := by positivity
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.mpr
  have hloghalf : Real.log ((1 / 2 : ℝ) ^ (m2 x)) =
      -((m2 x : ℝ)) * Real.log 2 := by
    rw [Real.log_pow]
    have hhalf : Real.log ((1 / 2 : ℝ)) = - Real.log 2 := by
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
    rw [hhalf]
    ring
  rw [hloghalf]
  have hmul : 100 * x * Real.log 2 ≤ (m2 x : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right h100x_le (by positivity : 0 ≤ Real.log 2)
  have hxlog2 : x ≤ 100 * x * Real.log 2 := by
    have hx0' : 0 ≤ x := hx0
    have hstep := mul_le_mul_of_nonneg_left hlog2 hx0'
    nlinarith
  linarith

/-- Main theorem 2: uniform concentration bound on a single support `S`. -/
theorem thm2 (a : ℝ) : Thm2 a := by
  intro ha0 ha ε hε
  have hθ1 : theta a < 1 := theta_lt_one ha0 ha
  -- Trivial case: the exponent `theta a - ε` is nonpositive.
  by_cases hθε : theta a ≤ ε
  · have hev : ∀ᶠ x : ℝ in atTop, ∀ E : Finset ℕ, Config x E →
        ∃ S : Finset ℕ, S ⊆ E ∧ S.card = m2 x ∧
          ∀ B : ℝ, 0 ≤ B → ∀ z : ℝ,
            boxProb x a S (x ^ B * eta x) z ≤
              2 * x ^ B * Real.exp (-(theta a - ε) * x) := by
      filter_upwards [eventually_two_mul_m2_le_N, eventually_one_le_x] with x h2N hx1
      intro E hE
      have hcard_le : m2 x ≤ E.card := by
        rw [Config.card_eq hE]
        omega
      obtain ⟨S, hSE, hScard⟩ := Finset.exists_subset_card_eq hcard_le
      refine ⟨S, hSE, hScard, ?_⟩
      intro B hB z
      have hprob : boxProb x a S (x ^ B * eta x) z ≤ 1 := by
        unfold boxProb
        have hcardpos : 0 < (box x a S).card := box_card_pos_fourier x a S
        have hcardR : (0 : ℝ) < ((box x a S).card : ℝ) := by exact_mod_cast hcardpos
        rw [div_le_one hcardR]
        exact_mod_cast Finset.card_filter_le _ _
      have hxpos : 0 < x := by linarith
      have hpow : (1 : ℝ) ≤ x ^ B := by
        have := Real.rpow_le_rpow (zero_le_one) hx1 hB
        simpa using this
      have hexp : (1 : ℝ) ≤ Real.exp (-(theta a - ε) * x) := by
        apply Real.one_le_exp
        have hdiff : 0 ≤ -(theta a - ε) := by linarith
        exact mul_nonneg hdiff hxpos.le
      have hrhs : (1 : ℝ) ≤ 2 * x ^ B * Real.exp (-(theta a - ε) * x) := by
        have hxpos' : 0 < Real.exp (-(theta a - ε) * x) := Real.exp_pos _
        nlinarith
      exact hprob.trans hrhs
    rw [Filter.eventually_atTop] at hev
    exact hev
  · push Not at hθε
    have hθpos : 0 < theta a := lt_trans hε hθε
    have ha4 : a < 1 / 4 - delta := (theta_pos_iff ha).mp hθpos
    let ρ : ℝ := 1 / 1000
    let ε1 : ℝ := ε / 4
    have hρ0 : (0 : ℝ) < ρ := by dsimp [ρ]; norm_num
    have hε1pos : 0 < ε1 := by dsimp [ε1]; positivity
    have hc1 : 2 * (ρ + 1 / 200) ≤ 1 := by dsimp [ρ]; norm_num
    obtain ⟨xdfc, hdfc⟩ := discrete_frequency_count (a := a) (ρ := ρ)
      (CH := 10100) (CU := 1) ha0 ha hρ0 (by norm_num) (by norm_num) ε1 hε1pos
    have hev16 : ∀ᶠ x : ℝ in atTop, (16 : ℝ) ≤ Real.exp ((1 - theta a + ε) * x) :=
      eventually_exp_ge (c := 1 - theta a + ε) (K := 16)
        (by linarith) (by norm_num)
    have hev128 : ∀ᶠ x : ℝ in atTop, (128 : ℝ) ≤ Real.exp ((ε / 2) * x) :=
      eventually_exp_ge (c := ε / 2) (K := 128) (by positivity) (by norm_num)
    have hevunion : ∀ᶠ x : ℝ in atTop,
        20 * x * Real.exp (-(ε / 4) * x) ≤ 1 / 2 :=
      eventually_const_mul_self_mul_exp_neg_le (K := 20) (c := ε / 4)
        (by norm_num) (by positivity)
    have hev : ∀ᶠ x : ℝ in atTop,
        ∀ E : Finset ℕ, Config x E →
          ∃ S : Finset ℕ, S ⊆ E ∧ S.card = m2 x ∧
            ∀ B : ℝ, 0 ≤ B → ∀ z : ℝ,
              boxProb x a S (x ^ B * eta x) z ≤
                2 * x ^ B * Real.exp (-(theta a - ε) * x) := by
      filter_upwards [eventually_ge_atTop xdfc, eventually_two_mul_m2_le_N,
        eventually_gt_atTop (1 : ℝ), eventually_L_pos, eventually_x_pos,
        hev16, hev128, hevunion] with x hxdfc h2N hxgt1 hLpos hxpos h16 h128 hunion
      intro E hE
      have hEcard : E.card = N x := Config.card_eq hE
      have hEpos : 0 < E.card := by
        rw [hEcard]
        exact N_pos hxgt1
      have h2m : 2 * m2 x ≤ E.card := by
        rw [hEcard]
        exact h2N
      have hmpos : 0 < m2 x := m2_pos hxgt1
      have hlam : 0 < lam x a := lam_pos hxgt1
      have hprime : ∀ p ∈ E, p.Prime := Config.primes hE
      have hx1 : (1 : ℝ) ≤ x := le_of_lt hxgt1
      -- Scale bound for H = 100 m / λ.
      have hlam_inv : (lam x a)⁻¹ = x ^ a * (L x) ^ 2 := by
        unfold lam
        have hxpowpos : 0 < x ^ a := Real.rpow_pos_of_pos hxpos a
        rw [Real.rpow_neg hxpos.le a, inv_div]
        field_simp [hxpowpos.ne', hLpos.ne']
      have hHnonneg : 0 ≤ 100 * (m2 x : ℝ) / lam x a := by positivity
      have hHbound : 100 * (m2 x : ℝ) / lam x a ≤
          10100 * x ^ (1 + a) * (L x) ^ 2 := by
        have hmm := m2_le_101_mul hx1
        have hxapos : 0 ≤ x ^ a := Real.rpow_nonneg hxpos.le a
        have hL2 : 0 ≤ (L x) ^ 2 := sq_nonneg _
        have h100m : 100 * (m2 x : ℝ) ≤ 100 * (101 * x) := by nlinarith
        calc
          100 * (m2 x : ℝ) / lam x a = 100 * (m2 x : ℝ) * (lam x a)⁻¹ := by
            rw [div_eq_mul_inv]
          _ = 100 * (m2 x : ℝ) * (x ^ a * (L x) ^ 2) := by rw [hlam_inv]
          _ ≤ (100 * (101 * x)) * (x ^ a * (L x) ^ 2) := by
                exact mul_le_mul_of_nonneg_right h100m (mul_nonneg hxapos hL2)
          _ = 10100 * (x * x ^ a) * (L x) ^ 2 := by ring
          _ = 10100 * x ^ (1 + a) * (L x) ^ 2 := by
                rw [Real.rpow_add hxpos (1 : ℝ) a, Real.rpow_one]
      let E1 : ℝ := Real.exp ((1 - theta a + ε1) * x)
      let T : ℝ := Real.exp ((1 - theta a + ε / 2) * x)
      have hTpos : 0 < T := Real.exp_pos _
      have hE1_ge_one : (1 : ℝ) ≤ E1 := by
        apply Real.one_le_exp
        apply mul_nonneg
        · have : theta a < 1 := hθ1
          have : 0 < 1 - theta a := by linarith
          linarith [hε1pos]
        · exact hxpos.le
      have helig :
          ((eligibleFin E (100 * (m2 x : ℝ) / lam x a) (Real.exp x) ρ).card : ℝ) ≤ E1 := by
        have h := hdfc x hxdfc E hE (100 * (m2 x : ℝ) / lam x a) (Real.exp x)
          hHnonneg (Real.exp_pos x).le hHbound (by simp)
        simpa [E1] using h
      -- Good tuple from averaging over injective samples.
      let J : ℕ := Nat.floor (x / Real.log 2)
      have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hJle_div : (J : ℝ) ≤ x / Real.log 2 := Nat.floor_le (by positivity)
      have htwo_pow_exp : (2 : ℝ) ^ (x / Real.log 2) = Real.exp x := by
        rw [Real.rpow_def_of_pos (x := (2 : ℝ)) (by norm_num)]
        have hcancel : Real.log 2 * (x / Real.log 2) = x := by
          field_simp [hlog2pos.ne']
        rw [hcancel]
      have hp2floor : (2 : ℝ) ^ J ≤ Real.exp x := by
        calc
          (2 : ℝ) ^ J = (2 : ℝ) ^ ((J : ℝ)) := (Real.rpow_natCast 2 J).symm
          _ ≤ (2 : ℝ) ^ (x / Real.log 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hJle_div
          _ = Real.exp x := htwo_pow_exp
      have hp2floor_ge : Real.exp x / 2 ≤ (2 : ℝ) ^ J := by
        have hpow_ge : (2 : ℝ) ^ (x / Real.log 2 - 1) ≤ (2 : ℝ) ^ (J : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) ?_
          have hlt := Nat.lt_floor_add_one (x / Real.log 2)
          have hlt' : x / Real.log 2 < (J : ℝ) + 1 := by simpa [J] using hlt
          linarith
        have hrew : (2 : ℝ) ^ (x / Real.log 2 - 1) = Real.exp x / 2 := by
          rw [Real.rpow_sub (x := (2 : ℝ)) (by norm_num) (x / Real.log 2) 1,
            htwo_pow_exp, Real.rpow_one]
        rw [hrew, Real.rpow_natCast] at hpow_ge
        exact hpow_ge
      have hKcast : ((((2 : ℕ) ^ J : ℕ)) : ℝ) = (2 : ℝ) ^ J := by
        push_cast; ring
      have hJle2x : (J : ℝ) ≤ 2 * x := by
        have hlog2half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hdiv_le : x / Real.log 2 ≤ 2 * x := by
          rw [div_le_iff₀ hlog2pos]
          nlinarith
        exact hJle_div.trans hdiv_le
      let Ω : Finset (Fin (m2 x) → ℕ) := injSamples E (m2 x)
      have hΩcardpos : 0 < Ω.card :=
        injSamples_card_pos_of_two_mul_le E (m2 x) hEpos h2m
      have hΩcardRpos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hΩcardpos
      have havg_j (j : ℕ) (hj : j ≤ J) :
          (1 / (Ω.card : ℝ)) *
            (∑ n ∈ Finset.Icc (-((((2 : ℕ) ^ j : ℕ)) : ℤ)) ((((2 : ℕ) ^ j : ℕ)) : ℤ),
              ∑ f ∈ Ω, ‖tupleChar x a f n‖) ≤ 5 * E1 := by
        have hKjle : ((((2 : ℕ) ^ j : ℕ)) : ℝ) ≤ Real.exp x := by
          have hcast : ((((2 : ℕ) ^ j : ℕ)) : ℝ) = (2 : ℝ) ^ j := by push_cast; ring
          rw [hcast]
          have hjJ : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) hj
          exact hjJ.trans hp2floor
        have hKpos : 0 < (2 : ℕ) ^ j := pow_pos (by norm_num) j
        have hsum := sum_avg_tupleChar_le (x := x) (a := a) (m := m2 x)
          (K := (2 : ℕ) ^ j) (E := E) (U := Real.exp x) (ρ := ρ) (Celig := E1)
          hEpos h2m hprime hlam hmpos rfl hρ0.le hKpos hKjle hc1 helig
        have hpow_le : (2 * (ρ + 1 / 200)) ^ (m2 x) ≤ Real.exp (-x) := by
          have hbase : 2 * (ρ + 1 / 200) ≤ (1 / 2 : ℝ) := by dsimp [ρ]; norm_num
          have hnonneg : 0 ≤ 2 * (ρ + 1 / 200) := by dsimp [ρ]; norm_num
          calc
            (2 * (ρ + 1 / 200)) ^ (m2 x) ≤ (1 / 2 : ℝ) ^ (m2 x) :=
              pow_le_pow_left₀ hnonneg hbase _
            _ ≤ Real.exp (-x) := half_pow_m2_le_exp_neg hx1
        have hKj1 : (1 : ℝ) ≤ ((((2 : ℕ) ^ j : ℕ)) : ℝ) := by
          have hposnat : 0 < (2 : ℕ) ^ j := pow_pos (by norm_num) j
          have hnat : 1 ≤ (2 : ℕ) ^ j := hposnat
          exact_mod_cast hnat
        have htail2 : (2 * ((((2 : ℕ) ^ j : ℕ)) : ℝ) + 1) *
            (2 * (ρ + 1 / 200)) ^ (m2 x) ≤ 3 := by
          have hc_nonneg : 0 ≤ (2 * (ρ + 1 / 200)) ^ (m2 x) := by
            apply pow_nonneg; dsimp [ρ]; norm_num
          have hlin : 2 * ((((2 : ℕ) ^ j : ℕ)) : ℝ) + 1 ≤
              3 * ((((2 : ℕ) ^ j : ℕ)) : ℝ) := by linarith
          have hlin2 : 3 * ((((2 : ℕ) ^ j : ℕ)) : ℝ) ≤ 3 * Real.exp x := by
            linarith
          calc
            (2 * ((((2 : ℕ) ^ j : ℕ)) : ℝ) + 1) *
                (2 * (ρ + 1 / 200)) ^ (m2 x)
                ≤ (3 * ((((2 : ℕ) ^ j : ℕ)) : ℝ)) * Real.exp (-x) := by
                  exact mul_le_mul hlin hpow_le hc_nonneg (by positivity)
            _ = 3 * (((((2 : ℕ) ^ j : ℕ)) : ℝ) * Real.exp (-x)) := by ring
            _ ≤ 3 * (Real.exp x * Real.exp (-x)) := by
                  apply mul_le_mul_of_nonneg_left _ (by norm_num)
                  exact mul_le_mul_of_nonneg_right hKjle (Real.exp_pos _).le
            _ = 3 := by
                  rw [← Real.exp_add]
                  have harg : x + -x = 0 := by ring
                  rw [harg, Real.exp_zero]
                  norm_num
        have h5 : 2 * E1 + (2 * ((((2 : ℕ) ^ j : ℕ)) : ℝ) + 1) *
            (2 * (ρ + 1 / 200)) ^ (m2 x) ≤ 5 * E1 := by
          nlinarith [hE1_ge_one, htail2]
        exact hsum.trans h5
      let Aj : ℕ → (Fin (m2 x) → ℕ) → ℝ := fun j f =>
        ∑ n ∈ Finset.Icc (-((((2 : ℕ) ^ j : ℕ)) : ℤ)) ((((2 : ℕ) ^ j : ℕ)) : ℤ),
          ‖tupleChar x a f n‖
      let Badj : ℕ → Finset (Fin (m2 x) → ℕ) := fun j =>
        Ω.filter fun f => T < Aj j f
      have hE1_div_T : E1 / T = Real.exp (-(ε / 4) * x) := by
        dsimp [E1, T, ε1]
        rw [← Real.exp_sub]
        congr 1
        ring
      have hbad_j (j : ℕ) (hj : j ≤ J) :
          ((Badj j).card : ℝ) ≤ Ω.card * (5 * Real.exp (-(ε / 4) * x)) := by
        have hsumf := havg_j j hj
        have hcomm : (∑ n ∈ Finset.Icc (-((((2 : ℕ) ^ j : ℕ)) : ℤ))
              ((((2 : ℕ) ^ j : ℕ)) : ℤ), ∑ f ∈ Ω, ‖tupleChar x a f n‖)
            = ∑ f ∈ Ω, Aj j f := by
          dsimp [Aj]
          rw [Finset.sum_comm]
        have hdiv : (∑ f ∈ Ω, Aj j f) / (Ω.card : ℝ) ≤ 5 * E1 := by
          rw [← hcomm, div_eq_mul_inv, mul_comm]
          simpa using hsumf
        have hsum_le : (∑ f ∈ Ω, Aj j f) ≤ (Ω.card : ℝ) * (5 * E1) := by
          have := (div_le_iff₀ hΩcardRpos).mp hdiv
          linarith
        have hmarkov : ((Badj j).card : ℝ) * T ≤ ∑ f ∈ Ω, Aj j f := by
          calc
            ((Badj j).card : ℝ) * T = ∑ _f ∈ Badj j, T := by
              rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ f ∈ Badj j, Aj j f := by
                apply Finset.sum_le_sum
                intro f hf
                exact le_of_lt (Finset.mem_filter.mp hf).2
            _ ≤ ∑ f ∈ Ω, Aj j f := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.filter_subset _ _)
                intro f hf _
                exact Finset.sum_nonneg (fun n hn => norm_nonneg _)
        have hmarkov2 : ((Badj j).card : ℝ) * T ≤
            (Ω.card : ℝ) * (5 * E1) := hmarkov.trans hsum_le
        have hle := (le_div_iff₀ hTpos).mpr hmarkov2
        calc
          ((Badj j).card : ℝ) ≤ ((Ω.card : ℝ) * (5 * E1)) / T := hle
          _ = Ω.card * (5 * (E1 / T)) := by
                field_simp [hTpos.ne']
          _ = Ω.card * (5 * Real.exp (-(ε / 4) * x)) := by rw [hE1_div_T]
      let Bad : Finset (Fin (m2 x) → ℕ) := (Finset.range (J + 1)).biUnion Badj
      have hBad_card_le : (Bad.card : ℝ) ≤
          ((J + 1 : ℕ) : ℝ) * (Ω.card * (5 * Real.exp (-(ε / 4) * x))) := by
        have h1 : Bad.card ≤ ∑ j ∈ Finset.range (J + 1), (Badj j).card :=
          Finset.card_biUnion_le
        have h2 : (∑ j ∈ Finset.range (J + 1), ((Badj j).card : ℝ)) ≤
            ∑ _j ∈ Finset.range (J + 1),
              (Ω.card * (5 * Real.exp (-(ε / 4) * x))) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjle : j ≤ J := by
            have := Finset.mem_range.mp hj
            omega
          exact hbad_j j hjle
        calc
          (Bad.card : ℝ) ≤
              (∑ j ∈ Finset.range (J + 1), (Badj j).card : ℝ) := by
                exact_mod_cast h1
          _ = ∑ j ∈ Finset.range (J + 1), ((Badj j).card : ℝ) := by simp
          _ ≤ ∑ _j ∈ Finset.range (J + 1),
                (Ω.card * (5 * Real.exp (-(ε / 4) * x))) := h2
          _ = ((J + 1 : ℕ) : ℝ) * (Ω.card * (5 * Real.exp (-(ε / 4) * x))) := by
                simp
      have hBad_half : (Bad.card : ℝ) ≤ (Ω.card : ℝ) * (1 / 2) := by
        have hJ1 : ((J + 1 : ℕ) : ℝ) ≤ 3 * x := by
          push_cast
          nlinarith [hJle2x, hx1]
        have hcoef : ((J + 1 : ℕ) : ℝ) * (5 * Real.exp (-(ε / 4) * x)) ≤ 1 / 2 := by
          have hexp_nn : 0 ≤ 5 * Real.exp (-(ε / 4) * x) := by positivity
          have h1 := mul_le_mul_of_nonneg_right hJ1 hexp_nn
          have h2 : (3 * x) * (5 * Real.exp (-(ε / 4) * x)) =
              15 * x * Real.exp (-(ε / 4) * x) := by ring
          have h3 : 15 * x * Real.exp (-(ε / 4) * x) ≤
              20 * x * Real.exp (-(ε / 4) * x) := by
            have hnonneg : 0 ≤ 5 * x * Real.exp (-(ε / 4) * x) := by positivity
            nlinarith
          linarith
        calc
          (Bad.card : ℝ) ≤
              ((J + 1 : ℕ) : ℝ) * (Ω.card * (5 * Real.exp (-(ε / 4) * x))) :=
                hBad_card_le
          _ = Ω.card * (((J + 1 : ℕ) : ℝ) * (5 * Real.exp (-(ε / 4) * x))) := by
                ring
          _ ≤ Ω.card * (1 / 2) := mul_le_mul_of_nonneg_left hcoef hΩcardRpos.le
      have hBad_lt : Bad.card < Ω.card := by
        have hR : (Bad.card : ℝ) < (Ω.card : ℝ) := by
          nlinarith [hBad_half, hΩcardRpos]
        exact_mod_cast hR
      have hex : ∃ f ∈ Ω, f ∉ Bad := by
        by_contra h
        have hsub : Ω ⊆ Bad := by
          intro f hf
          by_contra hfb
          exact h ⟨f, hf, hfb⟩
        have hle : Ω.card ≤ Bad.card := Finset.card_le_card hsub
        omega
      obtain ⟨f, hfΩ, hfBad⟩ := hex
      have hf_mem := mem_injSamples_iff.mp hfΩ
      have hfE : ∀ i, f i ∈ E := hf_mem.1
      have hf_inj : Function.Injective f := hf_mem.2
      have hf_good (j : ℕ) (hj : j ≤ J) : Aj j f ≤ T := by
        have hnot_bad : f ∉ Badj j := by
          intro hfb
          apply hfBad
          dsimp [Bad]
          exact Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hfb⟩
        have hnot_lt : ¬ T < Aj j f := by
          intro hgt
          exact hnot_bad (Finset.mem_filter.mpr ⟨hfΩ, hgt⟩)
        exact le_of_not_gt hnot_lt
      let S : Finset ℕ := Finset.univ.image f
      have hSsub : S ⊆ E := by
        intro p hp
        dsimp [S] at hp
        rw [Finset.mem_image] at hp
        obtain ⟨i, hi, rfl⟩ := hp
        exact hfE i
      have hScard : S.card = m2 x := by
        dsimp [S]
        rw [Finset.card_image_of_injective (s := Finset.univ) (f := f) hf_inj]
        simp
      refine ⟨S, hSsub, hScard, ?_⟩
      intro B hB z
      let hsep : ℝ := x ^ B * eta x
      have hsep_pos : 0 < hsep := by
        dsimp [hsep, eta]
        exact mul_pos (Real.rpow_pos_of_pos hxpos B) (Real.exp_pos _)
      have htarget_eq : 2 * x ^ B * Real.exp (-(theta a - ε) * x) =
          2 * hsep * Real.exp ((1 - theta a + ε) * x) := by
        have hE2_eq : Real.exp (-(theta a - ε) * x) =
            Real.exp (-x) * Real.exp ((1 - theta a + ε) * x) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hE2_eq]
        dsimp [hsep, eta]
        ring
      have hT_expand : Real.exp ((1 - theta a + ε) * x) =
          T * Real.exp ((ε / 2) * x) := by
        dsimp [T]
        rw [← Real.exp_add]
        congr 1
        ring
      have hE2_ge : 128 * T ≤ Real.exp ((1 - theta a + ε) * x) := by
        rw [hT_expand]
        have h := mul_le_mul_of_nonneg_left h128 (le_of_lt hTpos)
        nlinarith
      have hboxchar_sum_eq (j : ℕ) :
          (∑ n ∈ Finset.Icc (-((((2 : ℕ) ^ j : ℕ)) : ℤ))
              ((((2 : ℕ) ^ j : ℕ)) : ℤ), ‖boxChar x a S n‖) = Aj j f := by
        dsimp [Aj]
        apply Finset.sum_congr rfl
        intro n hn
        have hbc := boxChar_image_eq_tupleChar x a f hf_inj n
        simpa [S] using congrArg norm hbc
      have hprob1 : boxProb x a S hsep z ≤ 1 := by
        unfold boxProb
        have hcardpos : 0 < (box x a S).card := box_card_pos_fourier x a S
        have hcardR : (0 : ℝ) < ((box x a S).card : ℝ) := by exact_mod_cast hcardpos
        rw [div_le_one hcardR]
        exact_mod_cast Finset.card_filter_le _ _
      by_cases hcaseA : 1 / 32 < hsep
      · have htarget_ge1 : (1 : ℝ) ≤
            2 * x ^ B * Real.exp (-(theta a - ε) * x) := by
          rw [htarget_eq]
          have hcoef : (1 / 16 : ℝ) ≤ 2 * hsep := by linarith
          have h1 := mul_le_mul_of_nonneg_right hcoef
            (Real.exp_pos ((1 - theta a + ε) * x)).le
          have h2 : (1 : ℝ) ≤
              (1 / 16) * Real.exp ((1 - theta a + ε) * x) := by linarith
          exact h2.trans h1
        exact hprob1.trans htarget_ge1
      · have hsep_le32 : hsep ≤ 1 / 32 := le_of_not_gt hcaseA
        -- Choose a power of two just below 1/(32 hsep).
        have hKtarget_ge1 : (1 : ℝ) ≤ 1 / (32 * hsep) := by
          rw [le_div_iff₀ (by positivity : 0 < 32 * hsep)]
          nlinarith
        have hpowB : (1 : ℝ) ≤ x ^ B := by
          have := Real.rpow_le_rpow (zero_le_one) hx1 hB
          simpa using this
        have hsep_ge : Real.exp (-x) ≤ hsep := by
          dsimp [hsep, eta]
          have h := mul_le_mul_of_nonneg_right hpowB (Real.exp_pos (-x)).le
          simpa using h
        have hKtarget_le_etop : 1 / (32 * hsep) ≤ Real.exp x / 32 := by
          have hden_le : 32 * Real.exp (-x) ≤ 32 * hsep := by linarith
          have hrec := one_div_le_one_div_of_le
            (by positivity : (0 : ℝ) < 32 * Real.exp (-x)) hden_le
          calc
            1 / (32 * hsep) ≤ 1 / (32 * Real.exp (-x)) := hrec
            _ = Real.exp x / 32 := by
                  have hinv : (Real.exp (-x))⁻¹ = Real.exp x := by
                    rw [Real.exp_neg, inv_inv]
                  rw [one_div, mul_inv, hinv]
                  ring
        have htarget_lt_Ktest : 1 / (32 * hsep) < (2 : ℝ) ^ J := by
          have h1 : Real.exp x / 32 < Real.exp x / 2 := by
            have := Real.exp_pos x
            nlinarith
          exact lt_of_le_of_lt hKtarget_le_etop (lt_of_lt_of_le h1 hp2floor_ge)
        let nfloor : ℕ := Nat.floor (1 / (32 * hsep))
        have hnfloor_pos : 0 < nfloor := (Nat.floor_pos).mpr hKtarget_ge1
        let j : ℕ := Nat.log 2 nfloor
        have h2j_le_floor : (2 : ℕ) ^ j ≤ nfloor :=
          Nat.pow_log_le_self 2 (by omega)
        have hfloor_le_target : (nfloor : ℝ) ≤ 1 / (32 * hsep) :=
          Nat.floor_le (by positivity)
        have h2j_le_target : ((((2 : ℕ) ^ j : ℕ)) : ℝ) ≤ 1 / (32 * hsep) := by
          have h2jR : (((2 : ℕ) ^ j : ℕ) : ℝ) ≤ (nfloor : ℝ) := by
            exact_mod_cast h2j_le_floor
          exact h2jR.trans hfloor_le_target
        have h2j_lt_Ktest : ((((2 : ℕ) ^ j : ℕ)) : ℝ) < (2 : ℝ) ^ J :=
          lt_of_le_of_lt h2j_le_target htarget_lt_Ktest
        have hcastj : ((((2 : ℕ) ^ j : ℕ)) : ℝ) = (2 : ℝ) ^ j := by push_cast; ring
        have hjJ_nat : j < J := by
          have hreal : (2 : ℝ) ^ j < (2 : ℝ) ^ J := by
            rwa [hcastj] at h2j_lt_Ktest
          have hnat : (2 : ℕ) ^ j < (2 : ℕ) ^ J := by
            have hcast2 : ((((2 : ℕ) ^ j : ℕ)) : ℝ) <
                ((((2 : ℕ) ^ J : ℕ)) : ℝ) := by
              rw [hcastj, hKcast]
              exact hreal
            exact_mod_cast hcast2
          exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hnat
        have hjJ : j ≤ J := le_of_lt hjJ_nat
        have hKpos : 0 < (2 : ℕ) ^ j := pow_pos (by norm_num) j
        have hKh : ((((2 : ℕ) ^ j : ℕ)) : ℝ) * hsep ≤ 1 / 32 := by
          have hpos32 : 0 < 32 * hsep := by positivity
          have h1 := (le_div_iff₀ hpos32).mp h2j_le_target
          nlinarith
        have hfej := boxProb_le_fourierSum (x := x) (a := a) (h := hsep) (z := z)
          (S := S) (K := (2 : ℕ) ^ j) hKpos hsep_pos.le hKh
        have hfej2 : boxProb x a S hsep z ≤
            (4 / ((((2 : ℕ) ^ j : ℕ)) : ℝ)) * T := by
          calc
            boxProb x a S hsep z ≤
                (4 / ((((2 : ℕ) ^ j : ℕ)) : ℝ)) *
                  (∑ n ∈ Finset.Icc (-((((2 : ℕ) ^ j : ℕ)) : ℤ))
                    ((((2 : ℕ) ^ j : ℕ)) : ℤ), ‖boxChar x a S n‖) := hfej
            _ = (4 / ((((2 : ℕ) ^ j : ℕ)) : ℝ)) * Aj j f := by
                  rw [hboxchar_sum_eq j]
            _ ≤ (4 / ((((2 : ℕ) ^ j : ℕ)) : ℝ)) * T :=
                  mul_le_mul_of_nonneg_left (hf_good j hjJ) (by positivity)
        have hfloor_add_le_pow : (nfloor : ℝ) + 1 ≤ (2 : ℝ) ^ (j + 1) := by
          have hnat : nfloor < 2 ^ (j + 1) := by
            have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num : 1 < 2) nfloor
            simpa [j] using this
          have hle : nfloor + 1 ≤ 2 ^ (j + 1) := by omega
          have hcast : ((2 : ℕ) ^ (j + 1) : ℝ) = (2 : ℝ) ^ (j + 1) := by
            push_cast; ring
          rw [← hcast]
          exact_mod_cast hle
        have hKtarget_lt_pow : 1 / (32 * hsep) < (2 : ℝ) ^ (j + 1) := by
          have h := Nat.lt_floor_add_one (1 / (32 * hsep))
          have h' : 1 / (32 * hsep) < (nfloor : ℝ) + 1 := by
            simpa [nfloor] using h
          linarith
        have hpow2jpos : 0 < (2 : ℝ) ^ j := by positivity
        have hwrong : (1 : ℝ) < 64 * hsep * (2 : ℝ) ^ j := by
          have hpos32 : 0 < 32 * hsep := by positivity
          have h1 := (div_lt_iff₀ hpos32).mp hKtarget_lt_pow
          have hpow_eq : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by
            rw [pow_succ]
            ring
          nlinarith
        have hKinv : 1 / (2 : ℝ) ^ j ≤ 64 * hsep := by
          rw [div_le_iff₀ hpow2jpos]
          linarith
        have hbound_le_target : (4 / (2 : ℝ) ^ j) * T ≤
            2 * x ^ B * Real.exp (-(theta a - ε) * x) := by
          rw [htarget_eq]
          have hKcoef : 4 / (2 : ℝ) ^ j ≤ 256 * hsep := by
            have h := mul_le_mul_of_nonneg_left hKinv (by norm_num : (0 : ℝ) ≤ 4)
            calc
              4 / (2 : ℝ) ^ j = 4 * (1 / (2 : ℝ) ^ j) := by ring
              _ ≤ 4 * (64 * hsep) := h
              _ = 256 * hsep := by ring
          calc
            (4 / (2 : ℝ) ^ j) * T ≤ (256 * hsep) * T :=
              mul_le_mul_of_nonneg_right hKcoef hTpos.le
            _ = 2 * hsep * (128 * T) := by ring
            _ ≤ 2 * hsep * Real.exp ((1 - theta a + ε) * x) :=
              mul_le_mul_of_nonneg_left hE2_ge (by positivity)
        calc
          boxProb x a S hsep z ≤ (4 / ((((2 : ℕ) ^ j : ℕ)) : ℝ)) * T := hfej2
          _ ≤ 2 * x ^ B * Real.exp (-(theta a - ε) * x) := by
                have hcastj' : ((((2 : ℕ) ^ j : ℕ)) : ℝ) = (2 : ℝ) ^ j := by
                  push_cast; ring
                rw [hcastj']
                exact hbound_le_target
    rw [Filter.eventually_atTop] at hev
    exact hev

end

end P312III
