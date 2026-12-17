import P312III.Thm1Small

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

@[expose] public section

namespace P312III

open Filter Finset

noncomputable section

lemma eventually_nat_log_ge (c : ℝ) :
    ∀ᶠ m : ℕ in atTop, c ≤ Real.log (m : ℝ) := by
  have h : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact h.eventually_ge_atTop c

lemma eventually_nat_cast_ge (a : ℝ) :
    ∀ᶠ m : ℕ in atTop, a ≤ (m : ℝ) := by
  filter_upwards [eventually_ge_atTop (Nat.ceil a)] with m hm
  have h1 : a ≤ (Nat.ceil a : ℝ) := Nat.le_ceil a
  have h2 : (Nat.ceil a : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact h1.trans h2

/-- Eventual prime-divisor bound needed for Lemma 2.3 on all small scales. -/
lemma small_hdiv_eventually (C0 Λ : ℝ) (hC0 : 1 ≤ C0)
    (hΛ : 10 ^ 30 * C0 ^ 2 ≤ Λ) :
    ∀ᶠ m : ℕ in atTop,
      (m : ℝ) ≥ Λ ∧ (m : ℝ) ≥ 2 ∧
      ∀ P : ℕ, 2 ≤ P → (m : ℝ) ^ 2 / C0 ^ 2 ≤ (P : ℝ) →
      ∀ E : Finset ℕ, (∀ p ∈ E, p.Prime) → (∀ p ∈ E, P ≤ p) →
      ∀ j : ℕ, (2 : ℝ) ^ j ≤ (m : ℝ) ^ ((1 : ℝ) / 100) →
        ∀ n : ℤ, n ≠ 0 →
          |(n : ℝ)| ≤ Usmall Λ P m + ssmall m j →
          (E.filter fun (p : ℕ) => (p : ℤ) ∣ n).card ≤
            ⌈4 * ((m : ℝ) / Λ)⌉₊ := by
  have hΛpos : 0 < Λ := by nlinarith
  have hlogC : ∀ᶠ m : ℕ in atTop, max 1 (2 * Real.log C0) ≤ Real.log (m : ℝ) :=
    eventually_nat_log_ge _
  have hmΛ : ∀ᶠ m : ℕ in atTop, Λ ≤ (m : ℝ) := eventually_nat_cast_ge Λ
  have hm2 : ∀ᶠ m : ℕ in atTop, (2 : ℝ) ≤ (m : ℝ) := eventually_nat_cast_ge 2
  rw [Filter.eventually_atTop] at hlogC hmΛ hm2 ⊢
  obtain ⟨N1, hN1⟩ := hlogC
  obtain ⟨N2, hN2⟩ := hmΛ
  obtain ⟨N3, hN3⟩ := hm2
  refine ⟨max N1 (max N2 N3), ?_⟩
  intro m hm
  have hlog : max 1 (2 * Real.log C0) ≤ Real.log (m : ℝ) :=
    hN1 m (le_trans (le_max_left _ _) hm)
  have hmΛ' : Λ ≤ (m : ℝ) :=
    hN2 m (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm)
  have hm2' : (2 : ℝ) ≤ (m : ℝ) :=
    hN3 m (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm)
  refine ⟨hmΛ', hm2', ?_⟩
  intro P hP2 hPbig E hprime hPle j hzm n hn hnbound
  have hmpos : 0 < (m : ℝ) := by nlinarith
  have hu_ge1 : 1 ≤ (m : ℝ) / Λ := by
    rw [le_div_iff₀ hΛpos]
    simpa using hmΛ'
  have hu_pos : 0 < (m : ℝ) / Λ := by linarith
  have hC0pos : 0 < C0 := by linarith
  have hPpos : 0 < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hm64 : 64 * C0 ≤ (m : ℝ) := by nlinarith [hC0, hmΛ', hΛ]
  have hP_ge32 : (32 : ℝ) ≤ (P : ℝ) := by
    have hbase : 4096 ≤ (m : ℝ) ^ 2 / C0 ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hC0pos)]
      nlinarith [hm64, hC0pos]
    linarith [hPbig, hbase]
  have hP2R : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP2
  have hlogm_ge1 : 1 ≤ Real.log (m : ℝ) := (le_max_left _ _).trans hlog
  have hlogm_geC : 2 * Real.log C0 ≤ Real.log (m : ℝ) := (le_max_right _ _).trans hlog
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlog2_nonneg : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  let u : ℝ := (m : ℝ) / Λ
  have hu_def : u = (m : ℝ) / Λ := rfl
  let U : ℝ := Usmall Λ P m
  have hU_eq : U = (P : ℝ) ^ (3 * u) := rfl
  have hbase_pos : 0 < (m : ℝ) ^ 2 / C0 ^ 2 := by positivity
  have hPbig' : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (P : ℝ) := hPbig
  have hU_ge_base : ((m : ℝ) ^ 2 / C0 ^ 2) ^ (3 * u) ≤ U := by
    rw [hU_eq]
    apply Real.rpow_le_rpow hbase_pos.le hPbig' (by positivity)
  have hlogs : Real.log ((m : ℝ) ^ 2 / C0 ^ 2) =
      2 * Real.log (m : ℝ) - 2 * Real.log C0 := by
    rw [Real.log_div (by positivity) (by positivity)]
    have h1 : Real.log ((m : ℝ) ^ 2) = 2 * Real.log (m : ℝ) := by
      rw [Real.log_pow]
      norm_num
    have h2 : Real.log (C0 ^ 2) = 2 * Real.log C0 := by
      rw [Real.log_pow]
      norm_num
    rw [h1, h2]
  have hlogbase_ge : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) ^ 2 / C0 ^ 2) := by
    rw [hlogs]
    linarith
  have hlogbase_nonneg : 0 ≤ Real.log ((m : ℝ) ^ 2 / C0 ^ 2) :=
    le_trans (by linarith) hlogbase_ge
  have hlog2m_le : Real.log (2 * (m : ℝ)) ≤ 3 * u * Real.log ((m : ℝ) ^ 2 / C0 ^ 2) := by
    have hlog2m : Real.log (2 * (m : ℝ)) = Real.log 2 + Real.log (m : ℝ) := by
      rw [Real.log_mul (by norm_num) hmpos.ne']
    rw [hlog2m]
    have h3u : 2 ≤ 3 * u := by linarith
    have h3u_log : Real.log (m : ℝ) ≤ 3 * u * Real.log (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h3u
        (by linarith : (0 : ℝ) ≤ Real.log (m : ℝ))
      have hle : Real.log (m : ℝ) ≤ 2 * Real.log (m : ℝ) := by linarith [hlogm_ge1]
      exact hle.trans hmul
    have hstep : Real.log 2 + Real.log (m : ℝ) ≤ 3 * u * Real.log (m : ℝ) := by
      have h2logm : 2 * Real.log (m : ℝ) ≤ 3 * u * Real.log (m : ℝ) :=
        mul_le_mul_of_nonneg_right h3u (by linarith : (0 : ℝ) ≤ Real.log (m : ℝ))
      linarith [hlog2_le1, hlogm_ge1, h2logm]
    calc
      Real.log 2 + Real.log (m : ℝ) ≤ 3 * u * Real.log (m : ℝ) := hstep
      _ ≤ 3 * u * Real.log ((m : ℝ) ^ 2 / C0 ^ 2) := by
            exact mul_le_mul_of_nonneg_left hlogbase_ge (by positivity)
  have hbase_rpow_ge : 2 * (m : ℝ) ≤ ((m : ℝ) ^ 2 / C0 ^ 2) ^ (3 * u) := by
    have h2mpos : 0 < 2 * (m : ℝ) := by positivity
    calc
      2 * (m : ℝ) = Real.exp (Real.log (2 * (m : ℝ))) := (Real.exp_log h2mpos).symm
      _ ≤ Real.exp (3 * u * Real.log ((m : ℝ) ^ 2 / C0 ^ 2)) :=
            Real.exp_le_exp.mpr hlog2m_le
      _ = ((m : ℝ) ^ 2 / C0 ^ 2) ^ (3 * u) := by
            rw [Real.rpow_def_of_pos hbase_pos]
            congr 1
            ring
  have hU_ge_2m : 2 * (m : ℝ) ≤ U := hbase_rpow_ge.trans hU_ge_base
  have hU_pos : 0 < U := by nlinarith
  have hz1 : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hzpos : 0 < (2 : ℝ) ^ j := by positivity
  have hsm : ssmall m j ≤ (m : ℝ) := by
    dsimp [ssmall]
    rw [div_le_iff₀ (by positivity)]
    have h1024 : (1 : ℝ) ≤ 1024 * (2 : ℝ) ^ j := by nlinarith [hz1]
    nlinarith [hmpos]
  have hsm_le_U : ssmall m j ≤ U := by nlinarith [hsm, hU_ge_2m]
  let hc : ℕ := ⌈4 * ((m : ℝ) / Λ)⌉₊
  have hhc_ge : 4 * u ≤ (hc : ℝ) := Nat.le_ceil (4 * u)
  have hPpow_u_ge2 : (2 : ℝ) ≤ (P : ℝ) ^ u := by
    have hmono : (P : ℝ) ^ (1 : ℝ) ≤ (P : ℝ) ^ u :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (P : ℝ)) hu_ge1
    have hmono' : (P : ℝ) ≤ (P : ℝ) ^ u := by simpa using hmono
    exact hP2R.trans hmono'
  have hP4 : (P : ℝ) ^ (4 * u) = (P : ℝ) ^ u * U := by
    rw [hU_eq]
    rw [show (4 : ℝ) * u = u + 3 * u by ring]
    rw [Real.rpow_add hPpos]
  have hB_le_P4 : U + ssmall m j ≤ (P : ℝ) ^ (4 * u) := by
    have hs_half : ssmall m j ≤ U / 2 := by nlinarith [hsm_le_U, hU_ge_2m]
    have hsum : U + ssmall m j ≤ 2 * U := by linarith
    have h2U : 2 * U ≤ (P : ℝ) ^ u * U :=
      mul_le_mul_of_nonneg_right hPpow_u_ge2 hU_pos.le
    calc
      U + ssmall m j ≤ 2 * U := hsum
      _ ≤ (P : ℝ) ^ u * U := h2U
      _ = (P : ℝ) ^ (4 * u) := hP4.symm
  have hB_exp : U + ssmall m j ≤ Real.exp ((hc : ℝ) * Real.log (P : ℝ)) := by
    have h4exp : (P : ℝ) ^ (4 * u) = Real.exp ((4 * u) * Real.log (P : ℝ)) := by
      rw [Real.rpow_def_of_pos hPpos]
      congr 1
      ring
    have hlogPpos : 0 < Real.log (P : ℝ) := by
      apply Real.log_pos
      linarith
    have hcoef : (4 * u) * Real.log (P : ℝ) ≤ (hc : ℝ) * Real.log (P : ℝ) :=
      mul_le_mul_of_nonneg_right hhc_ge hlogPpos.le
    calc
      U + ssmall m j ≤ (P : ℝ) ^ (4 * u) := hB_le_P4
      _ = Real.exp ((4 * u) * Real.log (P : ℝ)) := h4exp
      _ ≤ Real.exp ((hc : ℝ) * Real.log (P : ℝ)) := Real.exp_le_exp.mpr hcoef
  exact prime_divisor_card_le hP2 hprime hPle hn hnbound hB_exp

/-- `M = ⌊P^{1/5}⌋`. -/
def Msmall (P : ℕ) : ℕ := ⌊(P : ℝ) ^ ((1 : ℝ) / 5)⌋₊

lemma eventually_nat_log_le_mul_rpow (s c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, Real.log (m : ℝ) ≤ c * (m : ℝ) ^ s := by
  have h := eventually_log_pow_le_mul_rpow (n := 1) hs hc
  have ht : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h' := ht.eventually h
  filter_upwards [h'] with m hm
  simpa [L] using hm

lemma rpow_fifth_ge_two {P : ℕ} (hP : (32 : ℝ) ≤ (P : ℝ)) :
    (2 : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 5) := by
  have h32eq : (32 : ℝ) ^ ((1 : ℝ) / 5) = 2 := by
    have h := Real.rpow_natCast_mul (x := (2 : ℝ)) (by norm_num) 5 ((1 : ℝ) / 5)
    have harg : ((5 : ℕ) : ℝ) * ((1 : ℝ) / 5) = 1 := by norm_num
    rw [harg, Real.rpow_one] at h
    have h32 : (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
    rw [h32]
    exact h.symm
  calc
    (2 : ℝ) = (32 : ℝ) ^ ((1 : ℝ) / 5) := h32eq.symm
    _ ≤ (P : ℝ) ^ ((1 : ℝ) / 5) :=
          Real.rpow_le_rpow (by norm_num) hP (by norm_num)

lemma Msmall_le_rpow (P : ℕ) :
    (Msmall P : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 5) := by
  dsimp [Msmall]
  exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg P) _)

lemma half_rpow_le_Msmall {P : ℕ} (hP : (32 : ℝ) ≤ (P : ℝ)) :
    (P : ℝ) ^ ((1 : ℝ) / 5) / 2 ≤ (Msmall P : ℝ) := by
  let x : ℝ := (P : ℝ) ^ ((1 : ℝ) / 5)
  have hx2 : (2 : ℝ) ≤ x := rpow_fifth_ge_two hP
  have hlt : x < (Msmall P : ℝ) + 1 := by
    dsimp [Msmall, x]
    exact Nat.lt_floor_add_one _
  dsimp [x] at hx2 hlt
  linarith

/-- Eventual condition (2.5) for all small scales. -/
lemma small_h25_eventually (C0 Λ : ℝ) (hC0 : 1 ≤ C0)
    (hΛ : 10 ^ 30 * C0 ^ 2 ≤ Λ) :
    ∀ᶠ m : ℕ in atTop,
      (m : ℝ) ≥ Λ ∧ ∀ P : ℕ, 32 ≤ (P : ℝ) →
        (m : ℝ) ^ 2 / C0 ^ 2 ≤ (P : ℝ) →
        ∀ j : ℕ, (2 : ℝ) ^ j ≤ (m : ℝ) ^ ((1 : ℝ) / 100) →
          2 * ((⌈24 * ((m : ℝ) / Λ)⌉₊ : ℕ) : ℝ) *
              (Msmall P : ℝ) * Usmall Λ P m + 1 <
            (((2 * Msmall P + 1 : ℕ) : ℝ) ^
              (⌈24 * ((m : ℝ) / Λ)⌉₊)) / 2 := by
  have hΛpos : 0 < Λ := by nlinarith
  have hlogC : ∀ᶠ m : ℕ in atTop, max 180 (2 * Real.log C0) ≤ Real.log (m : ℝ) :=
    eventually_nat_log_ge _
  have hmΛ : ∀ᶠ m : ℕ in atTop, Λ ≤ (m : ℝ) := eventually_nat_cast_ge Λ
  have hm1 : ∀ᶠ m : ℕ in atTop, (1 : ℝ) ≤ (m : ℝ) := eventually_nat_cast_ge 1
  rw [Filter.eventually_atTop] at hlogC hmΛ hm1 ⊢
  obtain ⟨N1, hN1⟩ := hlogC
  obtain ⟨N2, hN2⟩ := hmΛ
  obtain ⟨N3, hN3⟩ := hm1
  refine ⟨max N1 (max N2 N3), ?_⟩
  intro m hm
  have hlog : max 180 (2 * Real.log C0) ≤ Real.log (m : ℝ) :=
    hN1 m (le_trans (le_max_left _ _) hm)
  have hmΛ' : Λ ≤ (m : ℝ) :=
    hN2 m (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm)
  have hm1' : (1 : ℝ) ≤ (m : ℝ) :=
    hN3 m (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm)
  refine ⟨hmΛ', ?_⟩
  intro P hP32 hPbig j hzm
  have hmpos : 0 < (m : ℝ) := by linarith
  have hC0pos : 0 < C0 := by linarith
  have hPpos : 0 < (P : ℝ) := by linarith
  have hu_ge1 : 1 ≤ (m : ℝ) / Λ := by
    rw [le_div_iff₀ hΛpos]; simpa using hmΛ'
  let u : ℝ := (m : ℝ) / Λ
  let d : ℕ := ⌈24 * u⌉₊
  have hd_ge : 24 * u ≤ (d : ℝ) := Nat.le_ceil (24 * u)
  have hd_lt : (d : ℝ) < 24 * u + 1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 24 * u)
  have hd_le : (d : ℝ) ≤ 25 * u := by
    have hu1 : 1 ≤ u := hu_ge1
    linarith
  have hu1 : 1 ≤ u := hu_ge1
  let x : ℝ := (P : ℝ) ^ ((1 : ℝ) / 5)
  have hx2 : 2 ≤ x := rpow_fifth_ge_two hP32
  have hMle : (Msmall P : ℝ) ≤ x := Msmall_le_rpow P
  have hMge : x / 2 ≤ (Msmall P : ℝ) := half_rpow_le_Msmall hP32
  have htwoM : x ≤ ((2 * Msmall P + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  let U : ℝ := Usmall Λ P m
  have hU_eq : U = (P : ℝ) ^ (3 * u) := rfl
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by linarith
  have hU_ge1 : 1 ≤ U := by
    dsimp [U, Usmall]
    have hmono : (P : ℝ) ^ (0 : ℝ) ≤ (P : ℝ) ^ (3 * ((m : ℝ) / Λ)) :=
      Real.rpow_le_rpow_of_exponent_le hP1 (by positivity)
    simpa using hmono
  have hMnonneg : 0 ≤ (Msmall P : ℝ) := Nat.cast_nonneg _
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one hU_ge1
  have hpow_nat : (((2 * Msmall P + 1 : ℕ) : ℝ) ^ d) ≥ x ^ d := by
    have hnonneg : 0 ≤ x := by linarith
    have h := pow_le_pow_left₀ hnonneg htwoM d
    exact h
  have hxd : x ^ d = (P : ℝ) ^ (((1 : ℝ) / 5) * (d : ℝ)) := by
    dsimp [x]
    rw [← Real.rpow_natCast ((P : ℝ) ^ ((1 : ℝ) / 5)) d]
    rw [← Real.rpow_mul hPpos.le ((1 : ℝ) / 5) (d : ℝ)]
  have hPpow_ge : (P : ℝ) ^ ((24 * u) / 5) ≤ (P : ℝ) ^ (((1 : ℝ) / 5) * (d : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le hP1
    have := mul_le_mul_of_nonneg_left hd_ge (by norm_num : (0 : ℝ) ≤ 1 / 5)
    nlinarith
  have hPpow_split : (P : ℝ) ^ (((1 : ℝ) / 5) * (d : ℝ)) =
      U * (P : ℝ) ^ (((1 : ℝ) / 5) * (d : ℝ) - 3 * u) := by
    rw [hU_eq, ← Real.rpow_add hPpos]
    congr 1
    ring
  have halpha_ge : (9 : ℝ) / 5 ≤ ((1 : ℝ) / 5) * (d : ℝ) - 3 * u := by
    have := mul_le_mul_of_nonneg_left hd_ge (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [show (1 / 5 : ℝ) * (24 * u) = (24 / 5 : ℝ) * u by ring] at this
    nlinarith [hu1]
  -- Show `50 u + 1 < P^(8/5)/2` via logarithms.
  have hlogm_ge12 : 180 ≤ Real.log (m : ℝ) := (le_max_left _ _).trans hlog
  have hlogm_geC : 2 * Real.log C0 ≤ Real.log (m : ℝ) := (le_max_right _ _).trans hlog
  have hlogm_pos : 0 < Real.log (m : ℝ) := by linarith
  have hlog_sq : Real.log ((m : ℝ) ^ 2 / C0 ^ 2) =
      2 * Real.log (m : ℝ) - 2 * Real.log C0 := by
    rw [Real.log_div (by positivity) (by positivity)]
    have h1 : Real.log ((m : ℝ) ^ 2) = 2 * Real.log (m : ℝ) := by
      rw [Real.log_pow]; norm_num
    have h2 : Real.log (C0 ^ 2) = 2 * Real.log C0 := by
      rw [Real.log_pow]; norm_num
    rw [h1, h2]
  have hlogP_ge_logm : Real.log (m : ℝ) ≤ Real.log (P : ℝ) := by
    have h := Real.log_le_log (by positivity : 0 < (m : ℝ) ^ 2 / C0 ^ 2) hPbig
    rw [hlog_sq] at h
    linarith [hlogm_geC]
  have hu_le_m : u ≤ (m : ℝ) := by
    dsimp [u]
    rw [div_le_iff₀ hΛpos]
    have h1 : (1 : ℝ) ≤ Λ := by nlinarith
    nlinarith [hmΛ']
  have hlog_50u : Real.log (50 * u + 1) ≤ Real.log (100 * (m : ℝ)) := by
    apply Real.log_le_log
    · positivity
    · nlinarith [hu_le_m, hm1']
  have hlog100m : Real.log (100 * (m : ℝ)) = Real.log 100 + Real.log (m : ℝ) := by
    rw [Real.log_mul (by norm_num) hmpos.ne']
  have hlog100_le : Real.log 100 ≤ 99 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)
    norm_num at h
    exact h
  have hlog_target : Real.log (50 * u + 1) < (8 / 5 : ℝ) * Real.log (P : ℝ) - Real.log 2 := by
    rw [hlog100m] at hlog_50u
    have hlogPbig : (8 / 5 : ℝ) * Real.log (m : ℝ) ≤
        (8 / 5 : ℝ) * Real.log (P : ℝ) :=
      mul_le_mul_of_nonneg_left hlogP_ge_logm (by norm_num)
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h; exact h
    linarith [hlog_50u, hlog100_le, hlog2_le1, hlogm_ge12, hlogPbig]
  have hgoal_50u : 50 * u + 1 < (P : ℝ) ^ ((8 : ℝ) / 5) / 2 := by
    have hpos : 0 < 50 * u + 1 := by positivity
    have hexp : (50 * u + 1) < Real.exp ((8 / 5 : ℝ) * Real.log (P : ℝ) - Real.log 2) := by
      rw [← Real.log_lt_iff_lt_exp hpos]
      exact hlog_target
    have hrhs : Real.exp ((8 / 5 : ℝ) * Real.log (P : ℝ) - Real.log 2) =
        (P : ℝ) ^ ((8 : ℝ) / 5) / 2 := by
      have h8 : (P : ℝ) ^ ((8 : ℝ) / 5) =
          Real.exp ((8 : ℝ) / 5 * Real.log (P : ℝ)) := by
        rw [Real.rpow_def_of_pos hPpos]
        congr 1
        ring
      rw [h8, sub_eq_add_neg, Real.exp_add, Real.exp_neg]
      have h2exp : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
      rw [h2exp]
      field_simp
    rw [hrhs] at hexp
    exact hexp
  have hPalpha_ge : (P : ℝ) ^ ((9 : ℝ) / 5) ≤
      (P : ℝ) ^ (((1 : ℝ) / 5) * (d : ℝ) - 3 * u) := by
    apply Real.rpow_le_rpow_of_exponent_le hP1 halpha_ge
  have hxge1 : (1 : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 5) := by
    dsimp [x] at hx2
    linarith
  have hP15_pos : 0 < (P : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos hPpos _
  have h50u_ineq : 50 * u * (P : ℝ) ^ ((1 : ℝ) / 5) + 1 <
      (P : ℝ) ^ ((8 : ℝ) / 5) / 2 * (P : ℝ) ^ ((1 : ℝ) / 5) := by
    calc
      50 * u * (P : ℝ) ^ ((1 : ℝ) / 5) + 1
          ≤ 50 * u * (P : ℝ) ^ ((1 : ℝ) / 5) + (P : ℝ) ^ ((1 : ℝ) / 5) := by
            linarith [hxge1]
      _ = (50 * u + 1) * (P : ℝ) ^ ((1 : ℝ) / 5) := by ring
      _ < ((P : ℝ) ^ ((8 : ℝ) / 5) / 2) * (P : ℝ) ^ ((1 : ℝ) / 5) :=
            mul_lt_mul_of_pos_right hgoal_50u hP15_pos
  have halpha_ge_95 : (9 : ℝ) / 5 ≤ ((1 : ℝ) / 5) * (d : ℝ) - 3 * u := halpha_ge
  have hPadd : (P : ℝ) ^ ((8 : ℝ) / 5) * (P : ℝ) ^ ((1 : ℝ) / 5) =
      (P : ℝ) ^ ((9 : ℝ) / 5) := by
    rw [← Real.rpow_add hPpos]
    congr 1
    norm_num
  have h50u_alpha : 50 * u * (P : ℝ) ^ ((1 : ℝ) / 5) + 1 <
      (P : ℝ) ^ (((1 : ℝ) / 5) * (d : ℝ) - 3 * u) / 2 := by
    have hstep : (P : ℝ) ^ ((8 : ℝ) / 5) / 2 * (P : ℝ) ^ ((1 : ℝ) / 5) =
        (P : ℝ) ^ ((9 : ℝ) / 5) / 2 := by
      rw [← hPadd]; ring
    have hle : (P : ℝ) ^ ((9 : ℝ) / 5) / 2 ≤
        (P : ℝ) ^ (((1 : ℝ) / 5) * (d : ℝ) - 3 * u) / 2 :=
      div_le_div_of_nonneg_right hPalpha_ge (by norm_num)
    linarith
  have hmain : 2 * (d : ℝ) * (Msmall P : ℝ) * U + 1 <
      (P : ℝ) ^ (((1 : ℝ) / 5) * (d : ℝ)) / 2 := by
    have hMd : (d : ℝ) * (Msmall P : ℝ) ≤ (25 * u) * x := by
      apply mul_le_mul hd_le hMle hMnonneg (by positivity)
    have h2dM : 2 * (d : ℝ) * (Msmall P : ℝ) ≤ 50 * u * x := by nlinarith
    have hR1 : 2 * (d : ℝ) * (Msmall P : ℝ) * U ≤
        U * (50 * u * (P : ℝ) ^ ((1 : ℝ) / 5)) := by
      have h := mul_le_mul_of_nonneg_right h2dM hU_pos.le
      dsimp [x] at h
      nlinarith [h]
    have h1leU : 1 ≤ U := hU_ge1
    have hLHS_le : 2 * (d : ℝ) * (Msmall P : ℝ) * U + 1 ≤
        U * (50 * u * (P : ℝ) ^ ((1 : ℝ) / 5) + 1) := by
      have hU1 : U * 1 = U := mul_one U
      nlinarith [hR1, h1leU, hU_pos]
    have hRHS_lt : U * (50 * u * (P : ℝ) ^ ((1 : ℝ) / 5) + 1) <
        U * ((P : ℝ) ^ (((1 : ℝ) / 5) * (d : ℝ) - 3 * u) / 2) :=
      mul_lt_mul_of_pos_left h50u_alpha hU_pos
    have hdecomp : (P : ℝ) ^ (((1 : ℝ) / 5) * (d : ℝ)) =
        U * (P : ℝ) ^ (((1 : ℝ) / 5) * (d : ℝ) - 3 * u) := hPpow_split
    rw [hdecomp]
    have hRHS_eq : U * ((P : ℝ) ^ (((1 : ℝ) / 5) * (d : ℝ) - 3 * u) / 2) =
        U * (P : ℝ) ^ (((1 : ℝ) / 5) * (d : ℝ) - 3 * u) / 2 := by ring
    linarith [hLHS_le, hRHS_lt, hRHS_eq]
  calc
    2 * (d : ℝ) * (Msmall P : ℝ) * U + 1 <
        (P : ℝ) ^ (((1 : ℝ) / 5) * (d : ℝ)) / 2 := hmain
    _ = x ^ d / 2 := by rw [hxd]
    _ ≤ (((2 * Msmall P + 1 : ℕ) : ℝ) ^ d) / 2 := by
          exact div_le_div_of_nonneg_right hpow_nat (by norm_num)

/-- Eventual condition (2.4) for all small scales. -/
lemma small_h24_eventually (C0 Λ : ℝ) (hC0 : 1 ≤ C0)
    (hΛ : 10 ^ 30 * C0 ^ 2 ≤ Λ) :
    ∀ᶠ m : ℕ in atTop,
      (m : ℝ) ≥ Λ ∧
      ∀ P : ℕ, 32 ≤ (P : ℝ) → (m : ℝ) ^ 2 / C0 ^ 2 ≤ (P : ℝ) →
      ∀ j : ℕ, (2 : ℝ) ^ j ≤ (m : ℝ) ^ ((1 : ℝ) / 100) →
        2 * ((⌈200 * ((m : ℝ) / Λ)⌉₊ : ℕ) : ℝ) *
          Real.exp (-((P : ℝ) ^ 2 /
            (8 * ((⌈24 * ((m : ℝ) / Λ)⌉₊ : ℕ) : ℝ) *
              (Msmall P : ℝ) ^ 2 * (Hsmall m j + 1) ^ 2))) < 1 / 2 := by
  have hΛpos : 0 < Λ := by nlinarith
  have hC0pos : 0 < C0 := by linarith
  let A : ℝ := Λ / (1000000 * C0 ^ 5)
  have hApos : 0 < A := by dsimp [A]; positivity
  have hlogC : ∀ᶠ m : ℕ in atTop, max 200 (2 * Real.log C0) ≤ Real.log (m : ℝ) :=
    eventually_nat_log_ge _
  have hmΛ : ∀ᶠ m : ℕ in atTop, Λ ≤ (m : ℝ) := eventually_nat_cast_ge Λ
  have hlogr : ∀ᶠ m : ℕ in atTop, Real.log (m : ℝ) ≤ (A / 16) * (m : ℝ) ^ ((1 : ℝ) / 10) :=
    eventually_nat_log_le_mul_rpow (s := (1 : ℝ) / 10) (c := A / 16)
      (by norm_num) (by positivity)
  rw [Filter.eventually_atTop] at hlogC hmΛ hlogr ⊢
  obtain ⟨N1, hN1⟩ := hlogC
  obtain ⟨N2, hN2⟩ := hmΛ
  obtain ⟨N3, hN3⟩ := hlogr
  refine ⟨max N1 (max N2 N3), ?_⟩
  intro m hm
  have hlog : max 200 (2 * Real.log C0) ≤ Real.log (m : ℝ) :=
    hN1 m (le_trans (le_max_left _ _) hm)
  have hmΛ' : Λ ≤ (m : ℝ) :=
    hN2 m (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm)
  have hlogr' : Real.log (m : ℝ) ≤ (A / 16) * (m : ℝ) ^ ((1 : ℝ) / 10) :=
    hN3 m (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm)
  refine ⟨hmΛ', ?_⟩
  intro P hP32 hPbig j hzm
  have hmpos : 0 < (m : ℝ) := by linarith
  have hΛ1 : (1 : ℝ) ≤ Λ := by nlinarith [hC0, hΛ]
  have hm1 : 1 ≤ (m : ℝ) := le_trans hΛ1 hmΛ'
  have hPpos : 0 < (P : ℝ) := by linarith
  have hu_ge1 : 1 ≤ (m : ℝ) / Λ := by
    rw [le_div_iff₀ hΛpos]; simpa using hmΛ'
  let u : ℝ := (m : ℝ) / Λ
  let k : ℕ := ⌈200 * u⌉₊
  let d : ℕ := ⌈24 * u⌉₊
  let z : ℝ := (2 : ℝ) ^ j
  have hz1 : 1 ≤ z := by dsimp [z]; exact one_le_pow₀ (by norm_num)
  have hzpos : 0 < z := by linarith
  have hH_eq : Hsmall m j = 16 * (m : ℝ) * z := by
    dsimp [Hsmall, z]
    push_cast
    ring
  have hk_ge : 0 < k := by
    dsimp [k]
    exact Nat.ceil_pos.mpr (by positivity)
  have hk_le : (k : ℝ) ≤ 201 * u := by
    dsimp [k]
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 200 * u by positivity)
    have h1 : (⌈200 * u⌉₊ : ℝ) < 200 * u + 1 := hceil
    have hu1 : 1 ≤ u := hu_ge1
    linarith
  have hd_le : (d : ℝ) ≤ 25 * u := by
    dsimp [d]
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 24 * u by positivity)
    have h1 : (⌈24 * u⌉₊ : ℝ) < 24 * u + 1 := hceil
    have hu1 : 1 ≤ u := hu_ge1
    linarith
  have hd_pos : 0 < d := by
    dsimp [d]
    exact Nat.ceil_pos.mpr (by positivity)
  -- `M^2 ≤ P^{2/5}`.
  have hMsq : (Msmall P : ℝ) ^ 2 ≤ (P : ℝ) ^ ((2 : ℝ) / 5) := by
    calc
      (Msmall P : ℝ) ^ 2 ≤ ((P : ℝ) ^ ((1 : ℝ) / 5)) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity) (Msmall_le_rpow P) 2
      _ = (P : ℝ) ^ ((2 : ℝ) / 5) := by
        rw [← Real.rpow_natCast ((P : ℝ) ^ ((1 : ℝ) / 5)) 2]
        rw [← Real.rpow_mul hPpos.le ((1 : ℝ) / 5) ((2 : ℕ) : ℝ)]
        congr 1
        norm_num
  -- `z^2 ≤ m^{1/50}`.
  have hzsq : z ^ 2 ≤ (m : ℝ) ^ ((1 : ℝ) / 50) := by
    have h := pow_le_pow_left₀ (by positivity) hzm 2
    have hpow : ((m : ℝ) ^ ((1 : ℝ) / 100)) ^ 2 = (m : ℝ) ^ ((1 : ℝ) / 50) := by
      rw [← Real.rpow_natCast ((m : ℝ) ^ ((1 : ℝ) / 100)) 2]
      rw [← Real.rpow_mul hmpos.le ((1 : ℝ) / 100) ((2 : ℕ) : ℝ)]
      congr 1
      norm_num
    rw [hpow] at h
    simpa [z] using h
  -- `m ≤ C0 P^{1/2}`.
  have hsqrt_sq : ((P : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (P : ℝ) := by
    rw [← Real.rpow_natCast ((P : ℝ) ^ ((1 : ℝ) / 2)) 2]
    rw [← Real.rpow_mul hPpos.le ((1 : ℝ) / 2) ((2 : ℕ) : ℝ)]
    norm_num
  have hm_sq_le : (m : ℝ) ^ 2 ≤ (C0 * (P : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
    have hm2 : (m : ℝ) ^ 2 ≤ C0 ^ 2 * (P : ℝ) := by
      have h := hPbig
      rw [div_le_iff₀ (sq_pos_of_pos hC0pos)] at h
      nlinarith [h]
    calc
      (m : ℝ) ^ 2 ≤ C0 ^ 2 * (P : ℝ) := hm2
      _ = (C0 * (P : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
            rw [mul_pow, hsqrt_sq]
  have hm_le_sqrt : (m : ℝ) ≤ C0 * (P : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : 0 ≤ (m : ℝ) := hmpos.le
    have h2 : 0 ≤ C0 * (P : ℝ) ^ ((1 : ℝ) / 2) := by positivity
    have habs : |(m : ℝ)| ≤ |C0 * (P : ℝ) ^ ((1 : ℝ) / 2)| := sq_le_sq.mp hm_sq_le
    rw [abs_of_nonneg h1, abs_of_nonneg h2] at habs
    exact habs
  -- Bound `m^3 z^2`.
  have hm3z2_le : (m : ℝ) ^ 3 * z ^ 2 ≤
      C0 ^ 4 * (P : ℝ) ^ ((151 : ℝ) / 100) := by
    have hm3z2_1 : (m : ℝ) ^ 3 * z ^ 2 ≤ (m : ℝ) ^ ((151 : ℝ) / 50) := by
      calc
        (m : ℝ) ^ 3 * z ^ 2 ≤ (m : ℝ) ^ 3 * (m : ℝ) ^ ((1 : ℝ) / 50) :=
          mul_le_mul_of_nonneg_left hzsq (by positivity)
        _ = (m : ℝ) ^ ((3 : ℝ)) * (m : ℝ) ^ ((1 : ℝ) / 50) := by
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        _ = (m : ℝ) ^ ((3 : ℝ) + (1 : ℝ) / 50) :=
              (Real.rpow_add hmpos _ _).symm
        _ = (m : ℝ) ^ ((151 : ℝ) / 50) := by
              congr 1
              norm_num
    have hm_pow_le : (m : ℝ) ^ ((151 : ℝ) / 50) ≤
        (C0 * (P : ℝ) ^ ((1 : ℝ) / 2)) ^ ((151 : ℝ) / 50) :=
      Real.rpow_le_rpow hmpos.le hm_le_sqrt (by norm_num)
    have hmul : (C0 * (P : ℝ) ^ ((1 : ℝ) / 2)) ^ ((151 : ℝ) / 50) =
        C0 ^ ((151 : ℝ) / 50) * (P : ℝ) ^ ((151 : ℝ) / 100) := by
      rw [Real.mul_rpow (by linarith) (by positivity)]
      congr 1
      calc
        ((P : ℝ) ^ ((1 : ℝ) / 2)) ^ ((151 : ℝ) / 50) =
            (P : ℝ) ^ (((1 : ℝ) / 2) * ((151 : ℝ) / 50)) := by
              rw [← Real.rpow_mul hPpos.le]
        _ = (P : ℝ) ^ ((151 : ℝ) / 100) := by
              congr 1
              norm_num
    have hCpow_le : C0 ^ ((151 : ℝ) / 50) ≤ C0 ^ (4 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hC0
      norm_num
    calc
      (m : ℝ) ^ 3 * z ^ 2 ≤ (m : ℝ) ^ ((151 : ℝ) / 50) := hm3z2_1
      _ ≤ (C0 * (P : ℝ) ^ ((1 : ℝ) / 2)) ^ ((151 : ℝ) / 50) := hm_pow_le
      _ = C0 ^ ((151 : ℝ) / 50) * (P : ℝ) ^ ((151 : ℝ) / 100) := hmul
      _ ≤ C0 ^ (4 : ℝ) * (P : ℝ) ^ ((151 : ℝ) / 100) := by
            apply mul_le_mul_of_nonneg_right hCpow_le (by positivity)
      _ = C0 ^ 4 * (P : ℝ) ^ ((151 : ℝ) / 100) := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  -- H + 1 ≤ 17 m z.
  have hH1_le : Hsmall m j + 1 ≤ 17 * (m : ℝ) * z := by
    rw [hH_eq]
    have hmz1 : 1 ≤ (m : ℝ) * z := by nlinarith [hm1, hz1]
    nlinarith
  -- Denominator comparison.
  have hMpos : 0 < (Msmall P : ℝ) := by
    have h1 := half_rpow_le_Msmall hP32
    have h2 := rpow_fifth_ge_two hP32
    linarith
  have hHnonneg : 0 ≤ Hsmall m j := by
    rw [hH_eq]
    positivity
  have hdenom_pos : 0 < 8 * (d : ℝ) * (Msmall P : ℝ) ^ 2 * (Hsmall m j + 1) ^ 2 := by
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hd_pos
    have hM2 : 0 < (Msmall P : ℝ) ^ 2 := sq_pos_of_pos hMpos
    have hH2 : 0 < (Hsmall m j + 1) ^ 2 := by
      have : 0 < Hsmall m j + 1 := by linarith
      positivity
    have hposProd : 0 < (d : ℝ) * (Msmall P : ℝ) ^ 2 * (Hsmall m j + 1) ^ 2 :=
      mul_pos (mul_pos hdR hM2) hH2
    have h8 : 0 < (8 : ℝ) := by norm_num
    have := mul_pos h8 hposProd
    nlinarith [this]
  have hdenom_le : 8 * (d : ℝ) * (Msmall P : ℝ) ^ 2 * (Hsmall m j + 1) ^ 2 ≤
      (100000 / Λ) * C0 ^ 4 * (P : ℝ) ^ ((191 : ℝ) / 100) := by
    have hstep1 : 8 * (d : ℝ) * (Msmall P : ℝ) ^ 2 * (Hsmall m j + 1) ^ 2 ≤
        8 * (25 * u) * ((P : ℝ) ^ ((2 : ℝ) / 5)) *
          (17 * (m : ℝ) * z) ^ 2 := by
      have hfirst : 8 * (d : ℝ) * (Msmall P : ℝ) ^ 2 ≤
          8 * (25 * u) * ((P : ℝ) ^ ((2 : ℝ) / 5)) := by
        have h1 : (8 : ℝ) * (d : ℝ) ≤ 8 * (25 * u) := by
          exact mul_le_mul_of_nonneg_left hd_le (by norm_num)
        calc
          8 * (d : ℝ) * (Msmall P : ℝ) ^ 2
              ≤ (8 * (25 * u)) * ((P : ℝ) ^ ((2 : ℝ) / 5)) := by
                apply mul_le_mul h1 hMsq (by positivity) (by positivity)
          _ = 8 * (25 * u) * ((P : ℝ) ^ ((2 : ℝ) / 5)) := by ring
      have hsecond : (Hsmall m j + 1) ^ 2 ≤ (17 * (m : ℝ) * z) ^ 2 := by
        have hHpos : 0 ≤ Hsmall m j + 1 := by linarith
        exact pow_le_pow_left₀ hHpos hH1_le 2
      have hu_nonneg : 0 ≤ u := le_trans zero_le_one hu_ge1
      have hP25pos : 0 ≤ (P : ℝ) ^ ((2 : ℝ) / 5) := Real.rpow_nonneg hPpos.le _
      have hright_nonneg : 0 ≤ 8 * (25 * u) * ((P : ℝ) ^ ((2 : ℝ) / 5)) := by positivity
      exact mul_le_mul hfirst hsecond (sq_nonneg _) hright_nonneg
    have hrew : 8 * (25 * u) * ((P : ℝ) ^ ((2 : ℝ) / 5)) *
          (17 * (m : ℝ) * z) ^ 2 =
        (57800 / Λ) * (P : ℝ) ^ ((2 : ℝ) / 5) * ((m : ℝ) ^ 3 * z ^ 2) := by
      dsimp [u]
      field_simp [hΛpos.ne']
      ring
    have hstep2 : 8 * (25 * u) * ((P : ℝ) ^ ((2 : ℝ) / 5)) *
          (17 * (m : ℝ) * z) ^ 2 ≤
        (57800 / Λ) * (P : ℝ) ^ ((2 : ℝ) / 5) *
          (C0 ^ 4 * (P : ℝ) ^ ((151 : ℝ) / 100)) := by
      rw [hrew]
      apply mul_le_mul_of_nonneg_left hm3z2_le
      positivity
    have hcombine : (57800 / Λ) * (P : ℝ) ^ ((2 : ℝ) / 5) *
          (C0 ^ 4 * (P : ℝ) ^ ((151 : ℝ) / 100)) =
        (57800 / Λ) * C0 ^ 4 *
          ((P : ℝ) ^ ((2 : ℝ) / 5) * (P : ℝ) ^ ((151 : ℝ) / 100)) := by ring
    rw [hcombine] at hstep2
    have hPadd : (P : ℝ) ^ ((2 : ℝ) / 5) * (P : ℝ) ^ ((151 : ℝ) / 100) =
        (P : ℝ) ^ ((191 : ℝ) / 100) := by
      rw [← Real.rpow_add hPpos]
      congr 1
      norm_num
    rw [hPadd] at hstep2
    have hcoef : (57800 / Λ) * C0 ^ 4 ≤ (100000 / Λ) * C0 ^ 4 := by
      have h1 : (57800 : ℝ) / Λ ≤ (100000 : ℝ) / Λ :=
        div_le_div_of_nonneg_right (by norm_num) hΛpos.le
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    exact hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_right hcoef (by positivity)))
  -- Lower bound on exponent `E`.
  let E : ℝ := (P : ℝ) ^ 2 /
      (8 * (d : ℝ) * (Msmall P : ℝ) ^ 2 * (Hsmall m j + 1) ^ 2)
  have hE_ge_P : (Λ / (100000 * C0 ^ 4)) * (P : ℝ) ^ ((9 : ℝ) / 100) ≤ E := by
    dsimp [E]
    rw [div_eq_mul_inv]
    have hle := div_le_div_of_nonneg_right hdenom_le hdenom_pos.le
    -- Instead directly invert denominator bound:
    have hinv : (8 * (d : ℝ) * (Msmall P : ℝ) ^ 2 * (Hsmall m j + 1) ^ 2)⁻¹ ≥
        ((100000 / Λ) * C0 ^ 4 * (P : ℝ) ^ ((191 : ℝ) / 100))⁻¹ :=
      inv_anti₀ (by positivity) hdenom_le
    have hPinv : (P : ℝ) ^ ((9 : ℝ) / 100) =
        (P : ℝ) ^ 2 * ((P : ℝ) ^ ((191 : ℝ) / 100))⁻¹ := by
      have hP191pos : 0 < (P : ℝ) ^ ((191 : ℝ) / 100) := Real.rpow_pos_of_pos hPpos _
      have hprod_rpow : (P : ℝ) ^ ((9 : ℝ) / 100) * (P : ℝ) ^ ((191 : ℝ) / 100) =
          (P : ℝ) ^ ((2 : ℝ)) := by
        rw [← Real.rpow_add hPpos]
        congr 1
        norm_num
      have hprod : (P : ℝ) ^ ((9 : ℝ) / 100) * (P : ℝ) ^ ((191 : ℝ) / 100) =
          (P : ℝ) ^ 2 := by
        rw [hprod_rpow, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hdiv_eq : (P : ℝ) ^ ((9 : ℝ) / 100) =
          ((P : ℝ) ^ ((9 : ℝ) / 100) * (P : ℝ) ^ ((191 : ℝ) / 100)) *
            ((P : ℝ) ^ ((191 : ℝ) / 100))⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hP191pos.ne', mul_one]
      calc
        (P : ℝ) ^ ((9 : ℝ) / 100) =
            ((P : ℝ) ^ ((9 : ℝ) / 100) * (P : ℝ) ^ ((191 : ℝ) / 100)) *
              ((P : ℝ) ^ ((191 : ℝ) / 100))⁻¹ := hdiv_eq
        _ = (P : ℝ) ^ 2 * ((P : ℝ) ^ ((191 : ℝ) / 100))⁻¹ := by rw [hprod]
    have hinv_eq : ((100000 / Λ) * C0 ^ 4 * (P : ℝ) ^ ((191 : ℝ) / 100))⁻¹ =
        (Λ / (100000 * C0 ^ 4)) * ((P : ℝ) ^ ((191 : ℝ) / 100))⁻¹ := by
      field_simp [hΛpos.ne', hC0pos.ne']
    calc
      (Λ / (100000 * C0 ^ 4)) * (P : ℝ) ^ ((9 : ℝ) / 100)
          = (Λ / (100000 * C0 ^ 4)) *
              ((P : ℝ) ^ 2 * ((P : ℝ) ^ ((191 : ℝ) / 100))⁻¹) := by rw [hPinv]
      _ = (P : ℝ) ^ 2 * ((Λ / (100000 * C0 ^ 4)) *
              ((P : ℝ) ^ ((191 : ℝ) / 100))⁻¹) := by ring
      _ ≤ (P : ℝ) ^ 2 *
            (8 * (d : ℝ) * (Msmall P : ℝ) ^ 2 * (Hsmall m j + 1) ^ 2)⁻¹ := by
            have h2 : (Λ / (100000 * C0 ^ 4)) * ((P : ℝ) ^ ((191 : ℝ) / 100))⁻¹ ≤
                (8 * (d : ℝ) * (Msmall P : ℝ) ^ 2 * (Hsmall m j + 1) ^ 2)⁻¹ := by
              rw [← hinv_eq]
              exact hinv
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hE_ge_m : (Λ / (1000000 * C0 ^ 5)) * (m : ℝ) ^ ((9 : ℝ) / 50) ≤ E := by
    have hPpow : (m : ℝ) ^ ((9 : ℝ) / 50) / C0 ^ ((9 : ℝ) / 50) ≤
        (P : ℝ) ^ ((9 : ℝ) / 100) := by
      have hbase : ((m : ℝ) ^ 2 / C0 ^ 2) ^ ((9 : ℝ) / 100) ≤
          (P : ℝ) ^ ((9 : ℝ) / 100) :=
        Real.rpow_le_rpow (by positivity) hPbig (by norm_num)
      have hleft : ((m : ℝ) ^ 2 / C0 ^ 2) ^ ((9 : ℝ) / 100) =
          (m : ℝ) ^ ((9 : ℝ) / 50) / C0 ^ ((9 : ℝ) / 50) := by
        rw [Real.div_rpow (by positivity) (by positivity)]
        congr 1
        · rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hmpos.le]
          congr 1
          norm_num
        · rw [← Real.rpow_natCast C0 2, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ C0)]
          congr 1
          norm_num
      rwa [hleft] at hbase
    have hCcoef : (Λ / (1000000 * C0 ^ 5)) * (m : ℝ) ^ ((9 : ℝ) / 50) ≤
        (Λ / (100000 * C0 ^ 4)) * ((m : ℝ) ^ ((9 : ℝ) / 50) / C0 ^ ((9 : ℝ) / 50)) := by
      have hCpow : C0 ^ ((9 : ℝ) / 50) ≤ C0 := by
        have h := Real.rpow_le_rpow_of_exponent_le hC0 (by norm_num : ((9 : ℝ) / 50) ≤ 1)
        simpa [Real.rpow_one] using h
      have hCpowpos : 0 < C0 ^ ((9 : ℝ) / 50) := Real.rpow_pos_of_pos hC0pos _
      have hdiv1 : (Λ / (100000 * C0 ^ 4)) / C0 ^ ((9 : ℝ) / 50) ≥
          (Λ / (100000 * C0 ^ 4)) / C0 := by
        exact div_le_div_of_nonneg_left (by positivity) hCpowpos hCpow
      have hdiv2 : (Λ / (100000 * C0 ^ 4)) / C0 ≥
          Λ / (1000000 * C0 ^ 5) := by
        have hEq : (Λ / (100000 * C0 ^ 4)) / C0 = Λ / (100000 * C0 ^ 5) := by
          field_simp [hC0pos.ne', hΛpos.ne']
        rw [hEq]
        have h100 : (100000 : ℝ) * C0 ^ 5 ≤ 1000000 * C0 ^ 5 := by
          have hpos5 : 0 < C0 ^ 5 := pow_pos hC0pos 5
          nlinarith
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) h100
      have hdiv : Λ / (1000000 * C0 ^ 5) ≤
          (Λ / (100000 * C0 ^ 4)) / C0 ^ ((9 : ℝ) / 50) := hdiv2.trans hdiv1
      calc
        (Λ / (1000000 * C0 ^ 5)) * (m : ℝ) ^ ((9 : ℝ) / 50)
            = ((Λ / (1000000 * C0 ^ 5))) * (m : ℝ) ^ ((9 : ℝ) / 50) := rfl
        _ ≤ ((Λ / (100000 * C0 ^ 4)) / C0 ^ ((9 : ℝ) / 50)) *
              (m : ℝ) ^ ((9 : ℝ) / 50) :=
              mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = (Λ / (100000 * C0 ^ 4)) *
              ((m : ℝ) ^ ((9 : ℝ) / 50) / C0 ^ ((9 : ℝ) / 50)) := by
              field_simp
    have hPpow2 := hPpow
    have hcomb : (Λ / (100000 * C0 ^ 4)) * ((m : ℝ) ^ ((9 : ℝ) / 50) / C0 ^ ((9 : ℝ) / 50)) ≤
        (Λ / (100000 * C0 ^ 4)) * (P : ℝ) ^ ((9 : ℝ) / 100) :=
      mul_le_mul_of_nonneg_left hPpow (by positivity)
    exact hCcoef.trans (hcomb.trans hE_ge_P)
  have hE_ge_A : A * (m : ℝ) ^ ((1 : ℝ) / 10) ≤ E := by
    have hm_rpow_le : (m : ℝ) ^ ((1 : ℝ) / 10) ≤ (m : ℝ) ^ ((9 : ℝ) / 50) := by
      apply Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
    have hAeq : A = Λ / (1000000 * C0 ^ 5) := rfl
    calc
      A * (m : ℝ) ^ ((1 : ℝ) / 10) = (Λ / (1000000 * C0 ^ 5)) * (m : ℝ) ^ ((1 : ℝ) / 10) := by
        rw [hAeq]
      _ ≤ (Λ / (1000000 * C0 ^ 5)) * (m : ℝ) ^ ((9 : ℝ) / 50) :=
            mul_le_mul_of_nonneg_left hm_rpow_le (by positivity)
      _ ≤ E := hE_ge_m
  -- Bound log(4k) by E.
  have hlogm_ge : 200 ≤ Real.log (m : ℝ) := (le_max_left _ _).trans hlog
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h; exact h
  have hlog1000 : Real.log 1000 ≤ 999 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000)
    norm_num at h; exact h
  have hk_le_m : (k : ℝ) ≤ 201 * (m : ℝ) := by
    have h1 : (k : ℝ) ≤ 201 * u := hk_le
    have hu_le_m : u ≤ (m : ℝ) := by
      dsimp [u]
      rw [div_le_iff₀ hΛpos]
      have hΛ1 : (1 : ℝ) ≤ Λ := by nlinarith
      nlinarith [hmΛ']
    nlinarith [h1, hu_le_m]
  have h4k_pos : 0 < 4 * (k : ℝ) := by positivity
  have h4k_le : 4 * (k : ℝ) ≤ 1000 * (m : ℝ) := by linarith
  have hlog4k_le : Real.log (4 * (k : ℝ)) ≤ Real.log (1000 * (m : ℝ)) :=
    Real.log_le_log h4k_pos h4k_le
  have hlog1000m : Real.log (1000 * (m : ℝ)) = Real.log 1000 + Real.log (m : ℝ) := by
    rw [Real.log_mul (by norm_num) hmpos.ne']
  have hlog4k_lt : Real.log (4 * (k : ℝ)) < A * (m : ℝ) ^ ((1 : ℝ) / 10) := by
    rw [hlog1000m] at hlog4k_le
    have hlogr2 := hlogr'
    have hlogm_pos : 0 < Real.log (m : ℝ) := by linarith
    have hm_rpow_pos : 0 < (m : ℝ) ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos hmpos _
    have hlog_le_6log : Real.log 1000 + Real.log (m : ℝ) ≤ 6 * Real.log (m : ℝ) := by
      nlinarith [hlogm_ge]
    have h6 : 6 * Real.log (m : ℝ) ≤ 6 * ((A / 16) * (m : ℝ) ^ ((1 : ℝ) / 10)) := by
      exact mul_le_mul_of_nonneg_left hlogr2 (by norm_num)
    have hlt : (6 * (A / 16)) * (m : ℝ) ^ ((1 : ℝ) / 10) <
        A * (m : ℝ) ^ ((1 : ℝ) / 10) := by
      have hcoef : (6 * (A / 16) : ℝ) < A := by nlinarith [hApos]
      exact mul_lt_mul_of_pos_right hcoef hm_rpow_pos
    nlinarith [hlog4k_le, hlog_le_6log, h6, hlt]
  have hE_gt_log : Real.log (4 * (k : ℝ)) < E := lt_of_lt_of_le hlog4k_lt hE_ge_A
  -- Conclude the exponential inequality.
  have hexp_lt : Real.exp (-E) < (4 * (k : ℝ))⁻¹ := by
    have h1 : -E < -Real.log (4 * (k : ℝ)) := by linarith
    have h2 := Real.exp_lt_exp.mpr h1
    have h3 : Real.exp (-Real.log (4 * (k : ℝ))) = (4 * (k : ℝ))⁻¹ := by
      rw [Real.exp_neg, Real.exp_log h4k_pos]
    rw [h3] at h2
    exact h2
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge
  calc
    2 * (k : ℝ) * Real.exp (-E)
        < (2 * (k : ℝ)) * (4 * (k : ℝ))⁻¹ := by
          exact mul_lt_mul_of_pos_left hexp_lt (by positivity)
    _ = 1 / 2 := by
          field_simp [hkposR.ne']
          ring

/-- Eventual dimension bound from Lemma 2.2 on all small scales. -/
lemma small_hdim_eventually (C0 Λ : ℝ) (hC0 : 1 ≤ C0)
    (hΛ : 10 ^ 30 * C0 ^ 2 ≤ Λ) :
    ∀ᶠ m : ℕ in atTop,
      ∀ P : ℕ, 32 ≤ (P : ℝ) → (m : ℝ) ^ 2 / C0 ^ 2 ≤ (P : ℝ) →
      ∀ E : Finset ℕ, (∀ p ∈ E, p.Prime) → (∀ p ∈ E, P ≤ p) →
      ∀ j : ℕ, (2 : ℝ) ^ j ≤ (m : ℝ) ^ ((1 : ℝ) / 100) →
        ∀ f ∈ samples E (⌈200 * ((m : ℝ) / Λ)⌉₊),
          Module.finrank ℝ (Submodule.span ℝ
            {v : Fin (⌈200 * ((m : ℝ) / Λ)⌉₊) → ℝ |
              ∃ q : ℤ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ Usmall Λ P m ∧
                (∀ i, |(cres (f i) q : ℝ)| ≤ Hsmall m j + 1) ∧
                v = fun i => (cres (f i) q : ℝ)}) ≤
            ⌈24 * ((m : ℝ) / Λ)⌉₊ := by
  have h24 := small_h24_eventually C0 Λ hC0 hΛ
  have h25 := small_h25_eventually C0 Λ hC0 hΛ
  rw [Filter.eventually_atTop] at h24 h25 ⊢
  obtain ⟨N24, hN24⟩ := h24
  obtain ⟨N25, hN25⟩ := h25
  refine ⟨max N24 N25, ?_⟩
  intro m hm
  have h24m := hN24 m (le_trans (le_max_left _ _) hm)
  have h25m := hN25 m (le_trans (le_max_right _ _) hm)
  have hmΛ : Λ ≤ (m : ℝ) := h24m.1
  have hΛpos : 0 < Λ := by nlinarith
  have hΛ1 : (1 : ℝ) ≤ Λ := by nlinarith [hC0, hΛ]
  have hm1 : 1 ≤ (m : ℝ) := le_trans hΛ1 hmΛ
  intro P hP32 hPbig E hprime hPle j hzm f hf
  let u : ℝ := (m : ℝ) / Λ
  let k : ℕ := ⌈200 * u⌉₊
  let d : ℕ := ⌈24 * u⌉₊
  have hk_pos : 0 < k := by
    dsimp [k]
    exact Nat.ceil_pos.mpr (by positivity)
  have hd_pos : 0 < d := by
    dsimp [d]
    exact Nat.ceil_pos.mpr (by positivity)
  have hPpos : 0 < (P : ℝ) := by linarith
  have hu_ge1 : 1 ≤ u := by
    dsimp [u]
    rw [le_div_iff₀ hΛpos]
    simpa using hmΛ
  have hH_nonneg : 0 ≤ Hsmall m j := by
    dsimp [Hsmall]
    positivity
  have hU_nonneg : 0 ≤ Usmall Λ P m := by
    dsimp [Usmall]
    positivity
  have hM_pos : 0 < Msmall P := by
    have hx := rpow_fifth_ge_two hP32
    have hMge := half_rpow_le_Msmall hP32
    have hx2 : 0 < (P : ℝ) ^ ((1 : ℝ) / 5) := by linarith
    have hMgeR : 0 < (Msmall P : ℝ) := by linarith
    exact_mod_cast hMgeR
  have hfE : ∀ i, f i ∈ E := by
    intro i
    have hmem := hf
    rw [samples] at hmem
    exact (Fintype.mem_piFinset.mp hmem) i
  have hfp : ∀ i, (P : ℝ) ≤ (f i : ℝ) := by
    intro i
    exact_mod_cast hPle (f i) (hfE i)
  have h24' : 2 * (k : ℝ) *
      Real.exp (-((P : ℝ) ^ 2) /
        (8 * (d : ℝ) * (Msmall P : ℝ) ^ 2 * (Hsmall m j + 1) ^ 2)) < 1 / 2 := by
    have hh := h24m.2 P hP32 hPbig j hzm
    simpa [k, d, u, neg_div] using hh
  have h25' : ((2 * Msmall P + 1 : ℕ) : ℝ) ^ d / 2 >
      2 * (d : ℝ) * (Msmall P : ℝ) * Usmall Λ P m + 1 := by
    simpa [k, d, u] using h25m.2 P hP32 hPbig j hzm
  have hdimlt := lemma22 (p := f) (P := (P : ℝ)) (H := Hsmall m j)
    (U := Usmall Λ P m) (k := k) (d := d) (M := Msmall P)
    hk_pos hd_pos hM_pos hPpos hH_nonneg hU_nonneg hfp h24' h25'
  have hdimle : Module.finrank ℝ (Submodule.span ℝ (residueVectors f (Hsmall m j) (Usmall Λ P m))) ≤ d :=
    le_of_lt hdimlt
  dsimp only [k, d] at hdimle
  rw [residueVectors] at hdimle
  exact hdimle

/-- `ssmall m j ≥ 1` when `2^j ≤ m^{1/100}` and `m` is large. -/
lemma one_le_ssmall_of_rpow {m j : ℕ} (hm : (1024 : ℝ) ^ 2 ≤ (m : ℝ))
    (hzm : (2 : ℝ) ^ j ≤ (m : ℝ) ^ ((1 : ℝ) / 100)) :
    1 ≤ ssmall m j := by
  have hm1 : 1 ≤ (m : ℝ) := by norm_num at hm ⊢; linarith
  have hmpos : 0 < (m : ℝ) := by linarith
  have hz1 : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hzpos : 0 < (2 : ℝ) ^ j := by linarith
  have hsqrt_sq : ((m : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (m : ℝ) := by
    rw [← Real.rpow_natCast ((m : ℝ) ^ ((1 : ℝ) / 2)) 2]
    rw [← Real.rpow_mul hmpos.le ((1 : ℝ) / 2) ((2 : ℕ) : ℝ)]
    norm_num
  have hsqrt_ge : (1024 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : 0 ≤ (1024 : ℝ) := by norm_num
    have h2 : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hmpos.le _
    have hs : (1024 : ℝ) ^ 2 ≤ ((m : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
      rw [hsqrt_sq]
      exact hm
    have habs : |(1024 : ℝ)| ≤ |(m : ℝ) ^ ((1 : ℝ) / 2)| := sq_le_sq.mp hs
    rw [abs_of_nonneg h1, abs_of_nonneg h2] at habs
    exact habs
  have hhalf_le : (m : ℝ) ^ ((1 : ℝ) / 2) ≤ (m : ℝ) / 1024 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1024)]
    have hmul := mul_le_mul_of_nonneg_right hsqrt_ge
      (Real.rpow_nonneg hmpos.le ((1 : ℝ) / 2))
    -- `1024 * sqrt m ≤ (sqrt m)^2 = m`
    have hmul' : (1024 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 2) ≤ (m : ℝ) := by
      calc
        (1024 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 2)
            ≤ (m : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hsqrt_ge (Real.rpow_nonneg hmpos.le _)
        _ = ((m : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by ring
        _ = (m : ℝ) := hsqrt_sq
    nlinarith [hmul']
  have hz_le_sqrt : (2 : ℝ) ^ j ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := by
    exact hzm.trans (Real.rpow_le_rpow_of_exponent_le hm1
      (by norm_num : ((1 : ℝ) / 100) ≤ (1 : ℝ) / 2))
  have h1024z_le : 1024 * (2 : ℝ) ^ j ≤ (m : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hz_le_sqrt (by norm_num : (0 : ℝ) ≤ 1024)
    have h2 := mul_le_mul_of_nonneg_left hhalf_le (by norm_num : (0 : ℝ) ≤ 1024)
    have h3 : (1024 : ℝ) * ((m : ℝ) / 1024) = (m : ℝ) := by field_simp
    linarith
  dsimp [ssmall]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1024 * (2 : ℝ) ^ j)]
  nlinarith [h1024z_le]

/-- Eventual Lemma 2.3 inequality `(2.3-ish)` on small scales. -/
lemma small_hineq_eventually (C0 Λ : ℝ) (hC0 : 1 ≤ C0)
    (hΛ : 10 ^ 30 * C0 ^ 2 ≤ Λ) :
    ∀ᶠ m : ℕ in atTop,
      (m : ℝ) ≥ Λ ∧ (1024 : ℝ) ^ 2 ≤ (m : ℝ) ∧
      ∀ E : Finset ℕ, (m : ℝ) ^ 2 / C0 ^ 2 ≤ (E.card : ℝ) →
      ∀ j : ℕ, (2 : ℝ) ^ j ≤ (m : ℝ) ^ ((1 : ℝ) / 100) →
        5 * (1 + 2 * (Hsmall m j + 1) / ssmall m j) ^
            (⌈24 * ((m : ℝ) / Λ)⌉₊) *
          (((2 * ssmall m j + 1) * (⌈4 * ((m : ℝ) / Λ)⌉₊ : ℝ) /
            (E.card : ℝ)) / rhoSmall j ^ 2) ^
            (⌈200 * ((m : ℝ) / Λ)⌉₊) ≤ 1 / 2 := by
  have hΛpos : 0 < Λ := by nlinarith
  have hΛ1 : (1 : ℝ) ≤ Λ := by nlinarith [hC0, hΛ]
  have hlogC : ∀ᶠ m : ℕ in atTop, max 1 (2 * Real.log C0) ≤ Real.log (m : ℝ) :=
    eventually_nat_log_ge _
  have hmΛ : ∀ᶠ m : ℕ in atTop, Λ ≤ (m : ℝ) := eventually_nat_cast_ge Λ
  have hm1024 : ∀ᶠ m : ℕ in atTop, (1024 : ℝ) ^ 2 ≤ (m : ℝ) :=
    eventually_nat_cast_ge _
  rw [Filter.eventually_atTop] at hlogC hmΛ hm1024 ⊢
  obtain ⟨N1, hN1⟩ := hlogC
  obtain ⟨N2, hN2⟩ := hmΛ
  obtain ⟨N3, hN3⟩ := hm1024
  refine ⟨max N1 (max N2 N3), ?_⟩
  intro m hm
  have hlog := hN1 m (le_trans (le_max_left _ _) hm)
  have hmΛ' := hN2 m (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm)
  have hm1024' := hN3 m (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm)
  refine ⟨hmΛ', hm1024', ?_⟩
  intro E hNbig j hzm
  have hmpos : 0 < (m : ℝ) := by linarith
  have hm1 : 1 ≤ (m : ℝ) := by linarith
  have hu_ge1 : 1 ≤ (m : ℝ) / Λ := by
    rw [le_div_iff₀ hΛpos]; simpa using hmΛ'
  let u : ℝ := (m : ℝ) / Λ
  let hc : ℕ := ⌈4 * u⌉₊
  let d : ℕ := ⌈24 * u⌉₊
  let k : ℕ := ⌈200 * u⌉₊
  have hc_ge : 4 * u ≤ (hc : ℝ) := Nat.le_ceil (4 * u)
  have hc_le : (hc : ℝ) ≤ 5 * u := by
    dsimp [hc]
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 4 * u by positivity)
    linarith [hu_ge1]
  have hd_le : (d : ℝ) ≤ 25 * u := by
    dsimp [d]
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 24 * u by positivity)
    linarith [hu_ge1]
  have hk_ge : 200 * u ≤ (k : ℝ) := by
    dsimp [k]
    exact Nat.le_ceil (200 * u)
  have hu1 : 1 ≤ u := hu_ge1
  have hz1 : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hzpos : 0 < (2 : ℝ) ^ j := by linarith
  have hs1 : 1 ≤ ssmall m j := one_le_ssmall_of_rpow hm1024' hzm
  have hs_pos : 0 < ssmall m j := lt_of_lt_of_le zero_lt_one hs1
  let H : ℝ := Hsmall m j
  let s : ℝ := ssmall m j
  let ρ : ℝ := rhoSmall j
  let F : ℝ := 1 + 2 * (H + 1) / s
  let q : ℝ := ((2 * s + 1) * (hc : ℝ) / (E.card : ℝ)) / ρ ^ 2
  have hρ_pos : 0 < ρ := by
    dsimp [ρ, rhoSmall]
    positivity
  have hN_pos : 0 < (E.card : ℝ) := by
    have hm2pos : 0 < (m : ℝ) ^ 2 / C0 ^ 2 := by
      have hC0pos : 0 < C0 := by linarith
      positivity
    exact lt_of_lt_of_le hm2pos hNbig
  have hH_nonneg : 0 ≤ H := by
    dsimp [H, Hsmall]
    positivity
  -- Bound F `(16+2j)` as before.
  have hF_le : F ≤ (2 : ℝ) ^ (16 + 2 * j) := by
    dsimp [F]
    have hH_eq : H = 16 * (m : ℝ) * (2 : ℝ) ^ j := by
      dsimp [H, Hsmall]
      push_cast
      ring
    have hs_eq : s = (m : ℝ) / (1024 * (2 : ℝ) ^ j) := rfl
    have hmR : 0 < (m : ℝ) := hmpos
    have hratio : 2 * (H + 1) / s =
        32768 * ((2 : ℝ) ^ j) ^ 2 + 2048 * (2 : ℝ) ^ j / (m : ℝ) := by
      have hH1 : H + 1 = 16 * (m : ℝ) * (2 : ℝ) ^ j + 1 := by rw [hH_eq]
      calc
        2 * (H + 1) / s = (2 * (H + 1)) / s := by ring
        _ = 2 * (16 * (m : ℝ) * (2 : ℝ) ^ j) / s + 2 * 1 / s := by
              rw [hH1]; ring
        _ = 32768 * ((2 : ℝ) ^ j) ^ 2 + 2048 * (2 : ℝ) ^ j / (m : ℝ) := by
              rw [hs_eq]
              field_simp [hmR.ne', hzpos.ne']
              ring
    have hz_le_m : (2 : ℝ) ^ j ≤ (m : ℝ) := by
      have h := hzm.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : ((1 : ℝ) / 100) ≤ 1))
      simpa using h
    have hdiv_le : 2048 * (2 : ℝ) ^ j / (m : ℝ) ≤
        2048 * ((2 : ℝ) ^ j) ^ 2 := by
      rw [div_le_iff₀ hmR]
      have hz2 : (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ j) ^ 2 := by
        have := mul_le_mul hz1 hz_le_m (by positivity) (by positivity)
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hz2 (by norm_num : (0 : ℝ) ≤ 2048)]
    have hratio_le : 2 * (H + 1) / s ≤ 34816 * ((2 : ℝ) ^ j) ^ 2 := by
      rw [hratio]; nlinarith
    have hz2_ge1 : 1 ≤ ((2 : ℝ) ^ j) ^ 2 := one_le_pow₀ hz1
    have hbase : 1 + 2 * (H + 1) / s ≤ 65536 * ((2 : ℝ) ^ j) ^ 2 := by nlinarith
    have hpoweq : ((2 : ℝ) ^ j) ^ 2 = (2 : ℝ) ^ (2 * j) := by
      rw [← pow_mul]; congr 1; ring
    have h65536 : (65536 : ℝ) = (2 : ℝ) ^ 16 := by norm_num
    calc
      1 + 2 * (H + 1) / s ≤ 65536 * ((2 : ℝ) ^ j) ^ 2 := hbase
      _ = (2 : ℝ) ^ (16 + 2 * j) := by rw [h65536, hpoweq, pow_add]
  -- Bound `hc` term in ν.
  have h2s1 : 2 * s + 1 ≤ (m : ℝ) / (256 * (2 : ℝ) ^ j) := by
    have hs_eq : s = (m : ℝ) / (1024 * (2 : ℝ) ^ j) := rfl
    have h3 : 2 * s + 1 ≤ 3 * s := by linarith [hs1]
    rw [hs_eq] at h3
    have hcoef : (3 : ℝ) / 1024 ≤ 1 / 256 := by norm_num
    have hmz_nonneg : 0 ≤ (m : ℝ) / (2 : ℝ) ^ j := by positivity
    calc
      2 * s + 1 ≤ 3 * ((m : ℝ) / (1024 * (2 : ℝ) ^ j)) := h3
      _ = ((3 : ℝ) / 1024) * ((m : ℝ) / (2 : ℝ) ^ j) := by field_simp
      _ ≤ (1 / 256 : ℝ) * ((m : ℝ) / (2 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_right hcoef hmz_nonneg
      _ = (m : ℝ) / (256 * (2 : ℝ) ^ j) := by field_simp
  have hnu_le : ((2 * s + 1) * (hc : ℝ) / (E.card : ℝ)) ≤
      1 / ((2 : ℝ) ^ 20 * (2 : ℝ) ^ j) := by
    have hnum_le : (2 * s + 1) * (hc : ℝ) ≤
        ((m : ℝ) / (256 * (2 : ℝ) ^ j)) * (5 * u) := by
      have hhc_nonneg : 0 ≤ (hc : ℝ) := by
        have hpos : 0 < 4 * u := by positivity
        linarith [hc_ge]
      have hrhs_nonneg : 0 ≤ (m : ℝ) / (256 * (2 : ℝ) ^ j) := by positivity
      exact mul_le_mul h2s1 hc_le hhc_nonneg (by positivity)
    have hstep1 : ((2 * s + 1) * (hc : ℝ) / (E.card : ℝ)) ≤
        (((m : ℝ) / (256 * (2 : ℝ) ^ j)) * (5 * u)) / (E.card : ℝ) :=
      div_le_div_of_nonneg_right hnum_le hN_pos.le
    have hrew : (((m : ℝ) / (256 * (2 : ℝ) ^ j)) * (5 * u)) / (E.card : ℝ) =
        (5 * (m : ℝ) ^ 2) / (256 * Λ * (2 : ℝ) ^ j * (E.card : ℝ)) := by
      dsimp [u]
      field_simp [hΛpos.ne', hzpos.ne', hN_pos.ne']
    have hstep2 : (5 * (m : ℝ) ^ 2) / (256 * Λ * (2 : ℝ) ^ j * (E.card : ℝ)) ≤
        (5 * C0 ^ 2) / (256 * Λ * (2 : ℝ) ^ j) := by
      have hNbig' : (m : ℝ) ^ 2 ≤ C0 ^ 2 * (E.card : ℝ) := by
        have hC0pos : 0 < C0 := by linarith
        have h := hNbig
        rw [div_le_iff₀ (sq_pos_of_pos hC0pos)] at h
        nlinarith [h]
      have hdenpos : 0 < 256 * Λ * (2 : ℝ) ^ j * (E.card : ℝ) := by positivity
      have hdenpos2 : 0 < 256 * Λ * (2 : ℝ) ^ j := by positivity
      rw [div_le_div_iff₀ hdenpos hdenpos2]
      have hmul := mul_le_mul_of_nonneg_left hNbig'
        (by positivity : (0 : ℝ) ≤ 5 * (256 * Λ * (2 : ℝ) ^ j))
      calc
        (5 * (m : ℝ) ^ 2) * (256 * Λ * (2 : ℝ) ^ j)
            = (5 * (256 * Λ * (2 : ℝ) ^ j)) * (m : ℝ) ^ 2 := by ring
        _ ≤ (5 * (256 * Λ * (2 : ℝ) ^ j)) * (C0 ^ 2 * (E.card : ℝ)) := hmul
        _ = (5 * C0 ^ 2) * (256 * Λ * (2 : ℝ) ^ j * (E.card : ℝ)) := by ring
    have hconst : (5 * C0 ^ 2) / (256 * Λ * (2 : ℝ) ^ j) ≤
        1 / ((2 : ℝ) ^ 20 * (2 : ℝ) ^ j) := by
      have hdenpos : 0 < 256 * Λ * (2 : ℝ) ^ j := by positivity
      rw [div_le_div_iff₀ hdenpos (by positivity)]
      have hc_le_const : (5 * C0 ^ 2) * ((2 : ℝ) ^ 20 * (2 : ℝ) ^ j) ≤
          256 * Λ * (2 : ℝ) ^ j := by
        have hbase : (5 * C0 ^ 2) * (2 : ℝ) ^ 20 ≤ 256 * Λ := by
          have hconst1 : (5 : ℝ) * (2 : ℝ) ^ 20 ≤ 256 * 10 ^ 30 := by norm_num
          have hC0sq : 0 ≤ C0 ^ 2 := sq_nonneg C0
          nlinarith [hΛ, hconst1, hC0sq]
        calc
          (5 * C0 ^ 2) * ((2 : ℝ) ^ 20 * (2 : ℝ) ^ j)
              = ((5 * C0 ^ 2) * (2 : ℝ) ^ 20) * (2 : ℝ) ^ j := by ring
          _ ≤ (256 * Λ) * (2 : ℝ) ^ j :=
                mul_le_mul_of_nonneg_right hbase (by positivity)
          _ = 256 * Λ * (2 : ℝ) ^ j := by ring
      simpa using hc_le_const
    calc
      ((2 * s + 1) * (hc : ℝ) / (E.card : ℝ))
          ≤ (((m : ℝ) / (256 * (2 : ℝ) ^ j)) * (5 * u)) / (E.card : ℝ) := hstep1
      _ = (5 * (m : ℝ) ^ 2) / (256 * Λ * (2 : ℝ) ^ j * (E.card : ℝ)) := hrew
      _ ≤ (5 * C0 ^ 2) / (256 * Λ * (2 : ℝ) ^ j) := hstep2
      _ ≤ 1 / ((2 : ℝ) ^ 20 * (2 : ℝ) ^ j) := hconst
  -- Bound `q = ν / ρ^2`.
  let a : ℕ := (j + 3) / 4
  have hρ_eq : ρ = 1 / (4 * (2 : ℝ) ^ a) := rfl
  have hρ_inv_sq : (1 / ρ) ^ 2 = 16 * (2 : ℝ) ^ (2 * a) := by
    rw [hρ_eq, one_div_one_div]
    calc
      (4 * (2 : ℝ) ^ a) ^ 2 = 16 * ((2 : ℝ) ^ a) ^ 2 := by ring
      _ = 16 * (2 : ℝ) ^ (2 * a) := by
            congr 1
            rw [← pow_mul]; congr 1; ring
  have hq_nonneg : 0 ≤ ((2 * s + 1) * (hc : ℝ) / (E.card : ℝ)) / ρ ^ 2 := by positivity
  have hq_le : ((2 * s + 1) * (hc : ℝ) / (E.card : ℝ)) / ρ ^ 2 ≤
      (2 : ℝ) ^ (2 * a) / ((2 : ℝ) ^ 16 * (2 : ℝ) ^ j) := by
    have hdiv : ((2 * s + 1) * (hc : ℝ) / (E.card : ℝ)) / ρ ^ 2 =
        ((2 * s + 1) * (hc : ℝ) / (E.card : ℝ)) * (1 / ρ) ^ 2 := by
      field_simp [hρ_pos.ne']
    rw [hdiv, hρ_inv_sq]
    have h1 : ((2 * s + 1) * (hc : ℝ) / (E.card : ℝ)) * (16 * (2 : ℝ) ^ (2 * a)) ≤
        (1 / ((2 : ℝ) ^ 20 * (2 : ℝ) ^ j)) * (16 * (2 : ℝ) ^ (2 * a)) :=
      mul_le_mul_of_nonneg_right hnu_le (by positivity)
    have hEq : (1 / ((2 : ℝ) ^ 20 * (2 : ℝ) ^ j)) * (16 * (2 : ℝ) ^ (2 * a)) =
        (2 : ℝ) ^ (2 * a) / ((2 : ℝ) ^ 16 * (2 : ℝ) ^ j) := by
      have h20 : (2 : ℝ) ^ 20 = (2 : ℝ) ^ 16 * (2 : ℝ) ^ 4 := by
        rw [show (20 : ℕ) = 16 + 4 by norm_num, pow_add]
      have h4 : (2 : ℝ) ^ 4 = 16 := by norm_num
      rw [h20, h4]
      field_simp [hzpos.ne']
      try ring
    linarith [h1, hEq]
  have hq_sq_le : (((2 * s + 1) * (hc : ℝ) / (E.card : ℝ)) / ρ ^ 2) ^ 2 ≤
      1 / (2 : ℝ) ^ (29 + j) := by
    have hq_le_nonneg : 0 ≤ (2 : ℝ) ^ (2 * a) / ((2 : ℝ) ^ 16 * (2 : ℝ) ^ j) := by positivity
    have hsq1 := pow_le_pow_left₀ hq_nonneg hq_le 2
    have h4a : 4 * a ≤ j + 3 := by
      dsimp [a]
      have h := Nat.div_mul_le_self (j + 3) 4
      omega
    have hpow_num : ((2 : ℝ) ^ (2 * a)) ^ 2 = (2 : ℝ) ^ (4 * a) := by
      rw [← pow_mul]; congr 1; ring
    have hpow_den : (((2 : ℝ) ^ 16) * (2 : ℝ) ^ j) ^ 2 =
        (2 : ℝ) ^ (32 + 2 * j) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      rw [← pow_add]
      congr 1
      ring
    have hsq2 : ((2 : ℝ) ^ (2 * a) / ((2 : ℝ) ^ 16 * (2 : ℝ) ^ j)) ^ 2 =
        (2 : ℝ) ^ (4 * a) / (2 : ℝ) ^ (32 + 2 * j) := by
      rw [div_pow, hpow_num, hpow_den]
    have hsq3 : (2 : ℝ) ^ (4 * a) / (2 : ℝ) ^ (32 + 2 * j) ≤
        (2 : ℝ) ^ (j + 3) / (2 : ℝ) ^ (32 + 2 * j) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h4a
    have hEq : (2 : ℝ) ^ (j + 3) / (2 : ℝ) ^ (32 + 2 * j) =
        1 / (2 : ℝ) ^ (29 + j) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      rw [one_mul]
      have h1 : (2 : ℝ) ^ (j + 3) * (2 : ℝ) ^ (29 + j) =
          (2 : ℝ) ^ (32 + 2 * j) := by
        rw [← pow_add]; congr 1; ring
      rw [h1]
    calc
      (((2 * s + 1) * (hc : ℝ) / (E.card : ℝ)) / ρ ^ 2) ^ 2
          ≤ ((2 : ℝ) ^ (2 * a) / ((2 : ℝ) ^ 16 * (2 : ℝ) ^ j)) ^ 2 := hsq1
      _ = (2 : ℝ) ^ (4 * a) / (2 : ℝ) ^ (32 + 2 * j) := hsq2
      _ ≤ (2 : ℝ) ^ (j + 3) / (2 : ℝ) ^ (32 + 2 * j) := hsq3
      _ = 1 / (2 : ℝ) ^ (29 + j) := hEq
  -- Bound `(ν/ρ²)^k ≤ 2^(-99 u (29+j))`.
  let hk2 : ℕ := k / 2
  have hk2_le : k ≤ 2 * hk2 + 1 := by
    dsimp [hk2]
    have h := Nat.div_add_mod k 2
    have hmod : k % 2 < 2 := Nat.mod_lt _ (by norm_num)
    omega
  have hk2_ge : 99 * u ≤ (hk2 : ℝ) := by
    have hkR : 200 * u ≤ (k : ℝ) := hk_ge
    have hk_le_R : (k : ℝ) ≤ 2 * (hk2 : ℝ) + 1 := by exact_mod_cast hk2_le
    dsimp [u] at hu_ge1 ⊢
    linarith
  have hq_le1 : q ≤ 1 := by
    have hq_le_one : ((2 * s + 1) * (hc : ℝ) / (E.card : ℝ)) / ρ ^ 2 ≤ 1 := by
      have hq2_le_one : (((2 * s + 1) * (hc : ℝ) / (E.card : ℝ)) / ρ ^ 2) ^ 2 ≤ 1 := by
        have hden_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (29 + j) := one_le_pow₀ (by norm_num)
        have hpos : 0 < (2 : ℝ) ^ (29 + j) := by positivity
        have hle : 1 / (2 : ℝ) ^ (29 + j) ≤ 1 := by
          rw [div_le_one hpos]; exact hden_ge1
        exact hq_sq_le.trans hle
      have hsq : ((1 : ℝ) - ((2 * s + 1) * (hc : ℝ) / (E.card : ℝ)) / ρ ^ 2) *
          (1 + ((2 * s + 1) * (hc : ℝ) / (E.card : ℝ)) / ρ ^ 2) ≥ 0 := by
        apply mul_nonneg
        · nlinarith [hq_sq_le, hq_nonneg]
        · linarith [hq_nonneg]
      nlinarith [hsq]
    simpa [q] using hq_le_one
  have hqk_le : q ^ k ≤ (2 : ℝ) ^ (-(99 * u * ((29 + j : ℕ) : ℝ))) := by
    have hq_nonneg_q : 0 ≤ q := by simpa [q] using hq_nonneg
    have hq_sq_le_q : q ^ 2 ≤ 1 / (2 : ℝ) ^ (29 + j) := by simpa [q] using hq_sq_le
    have hq2_pos : 0 < q ^ 2 := by
      have hnum_pos : 0 < (2 * s + 1) * (hc : ℝ) / (E.card : ℝ) := by
        have h2s : 0 < 2 * s + 1 := by linarith [hs_pos]
        have hhc : 0 < (hc : ℝ) := by
          have hpos : 0 < 4 * u := by positivity
          linarith [hc_ge]
        have h2s_nonneg : 0 ≤ 2 * s + 1 := by linarith
        have hprod : 0 < (2 * s + 1) * (hc : ℝ) := mul_pos h2s hhc
        exact div_pos hprod hN_pos
      have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
      have hqpos : 0 < q := by
        dsimp [q]
        exact div_pos hnum_pos hρ2
      exact sq_pos_of_pos hqpos
    have hpow_step1 : q ^ k ≤ (q ^ 2) ^ hk2 := by
      have hk2_le_k : 2 * hk2 ≤ k := by
        have := Nat.div_mul_le_self k 2
        omega
      calc
        q ^ k = q ^ (2 * hk2) * q ^ (k - 2 * hk2) := by
          rw [← pow_add]
          congr 1
          omega
        _ ≤ q ^ (2 * hk2) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq_nonneg_q _)
          exact pow_le_one₀ hq_nonneg_q hq_le1
        _ = (q ^ 2) ^ hk2 := by
          rw [mul_one, pow_mul]
    have hq2_le1 : q ^ 2 ≤ 1 := by
      have hle : 1 / (2 : ℝ) ^ (29 + j) ≤ 1 := by
        have hden_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (29 + j) := one_le_pow₀ (by norm_num)
        have hpos : 0 < (2 : ℝ) ^ (29 + j) := by positivity
        rw [div_le_one hpos]; exact hden_ge1
      exact hq_sq_le_q.trans hle
    have hpow_step2 : (q ^ 2) ^ hk2 ≤ (q ^ 2) ^ (99 * u) := by
      have hL : (q ^ 2) ^ hk2 = (q ^ 2) ^ ((hk2 : ℕ) : ℝ) :=
        (Real.rpow_natCast (q ^ 2) hk2).symm
      rw [hL]
      exact Real.rpow_le_rpow_of_exponent_ge hq2_pos hq2_le1 hk2_ge
    have hpow_step3 : (q ^ 2) ^ (99 * u) ≤
        (1 / (2 : ℝ) ^ (29 + j)) ^ (99 * u) :=
      Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ q ^ 2) hq_sq_le_q (by positivity)
    have hpow_step4 : (1 / (2 : ℝ) ^ (29 + j)) ^ (99 * u) =
        (2 : ℝ) ^ (-(99 * u * ((29 + j : ℕ) : ℝ))) := by
      have hbase : (1 / (2 : ℝ) ^ (29 + j)) =
          (2 : ℝ) ^ (-((29 + j : ℕ) : ℝ)) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div]
      rw [hbase, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    calc
      q ^ k ≤ (q ^ 2) ^ hk2 := hpow_step1
      _ ≤ (q ^ 2) ^ (99 * u) := hpow_step2
      _ ≤ (1 / (2 : ℝ) ^ (29 + j)) ^ (99 * u) := hpow_step3
      _ = (2 : ℝ) ^ (-(99 * u * ((29 + j : ℕ) : ℝ))) := hpow_step4
  -- Combine.
  have hF_nonneg : 0 ≤ F := by
    have hH_nonneg' : 0 ≤ H + 1 := by linarith [hH_nonneg]
    have hdiv_nonneg : 0 ≤ 2 * (H + 1) / s :=
      div_nonneg (by positivity) hs_pos.le
    dsimp [F]
    linarith
  have hFd_le : F ^ d ≤ (2 : ℝ) ^ ((16 + 2 * j) * d) := by
    have h1 := pow_le_pow_left₀ hF_nonneg hF_le d
    have h2 : ((2 : ℝ) ^ (16 + 2 * j)) ^ d = (2 : ℝ) ^ ((16 + 2 * j) * d) := by
      rw [← pow_mul]
    exact h1.trans_eq h2
  have hFd_exp : (2 : ℝ) ^ ((16 + 2 * j) * d) ≤
      (2 : ℝ) ^ (((16 + 2 * j : ℕ) : ℝ) * (25 * u)) := by
    have hL : (2 : ℝ) ^ ((16 + 2 * j) * d) =
        (2 : ℝ) ^ (((16 + 2 * j) * d : ℕ) : ℝ) :=
      (Real.rpow_natCast 2 ((16 + 2 * j) * d)).symm
    rw [hL]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    have hdR : ((d : ℝ)) ≤ 25 * u := hd_le
    have hcast : (((16 + 2 * j) * d : ℕ) : ℝ) =
        ((16 + 2 * j : ℕ) : ℝ) * (d : ℝ) := by push_cast; ring
    rw [hcast]
    have hcoef_nonneg : 0 ≤ ((16 + 2 * j : ℕ) : ℝ) := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left hdR hcoef_nonneg
  have hprod_le : F ^ d * q ^ k ≤ (2 : ℝ) ^ (-(2471 * u)) := by
    have hq_nonneg_q : 0 ≤ q := by simpa [q] using hq_nonneg
    have hFd_rpow : F ^ d ≤ (2 : ℝ) ^ (((16 + 2 * j : ℕ) : ℝ) * (25 * u)) :=
      hFd_le.trans hFd_exp
    have h1 : F ^ d * q ^ k ≤
        (2 : ℝ) ^ (((16 + 2 * j : ℕ) : ℝ) * (25 * u)) *
          (2 : ℝ) ^ (-(99 * u * ((29 + j : ℕ) : ℝ))) :=
      mul_le_mul hFd_rpow hqk_le (pow_nonneg hq_nonneg_q k)
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
    have hsum_exp : (((16 + 2 * j : ℕ) : ℝ) * (25 * u)) +
        (-(99 * u * ((29 + j : ℕ) : ℝ))) =
        ((((16 + 2 * j : ℕ) : ℝ) * 25 - 99 * ((29 + j : ℕ) : ℝ)) * u) := by ring
    have hcombine : (2 : ℝ) ^ (((16 + 2 * j : ℕ) : ℝ) * (25 * u)) *
        (2 : ℝ) ^ (-(99 * u * ((29 + j : ℕ) : ℝ))) =
        (2 : ℝ) ^ ((((16 + 2 * j : ℕ) : ℝ) * 25 - 99 * ((29 + j : ℕ) : ℝ)) * u) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hsum_exp]
    have hcoef : (((16 + 2 * j : ℕ) : ℝ) * 25 - 99 * ((29 + j : ℕ) : ℝ)) ≤ -2471 := by
      push_cast
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      nlinarith
    have hexp_le : ((((16 + 2 * j : ℕ) : ℝ) * 25 - 99 * ((29 + j : ℕ) : ℝ)) * u) ≤
        -(2471 * u) := by
      have hu_nonneg : 0 ≤ u := by linarith
      have := mul_le_mul_of_nonneg_right hcoef hu_nonneg
      nlinarith
    calc
      F ^ d * q ^ k ≤ (2 : ℝ) ^ (((16 + 2 * j : ℕ) : ℝ) * (25 * u)) *
          (2 : ℝ) ^ (-(99 * u * ((29 + j : ℕ) : ℝ))) := h1
      _ = (2 : ℝ) ^ ((((16 + 2 * j : ℕ) : ℝ) * 25 - 99 * ((29 + j : ℕ) : ℝ)) * u) :=
            hcombine
      _ ≤ (2 : ℝ) ^ (-(2471 * u)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
  have hfinal : 5 * (F ^ d * q ^ k) ≤ 1 / 2 := by
    have hstep : (2 : ℝ) ^ (-(2471 * u)) ≤ (2 : ℝ) ^ ((-5 : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      nlinarith [hu1]
    have hneg5 : (2 : ℝ) ^ ((-5 : ℝ)) = 1 / 32 := by
      rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      norm_num
    have hle : 5 * (F ^ d * q ^ k) ≤ 5 * (1 / 32) := by
      calc
        5 * (F ^ d * q ^ k) ≤ 5 * (2 : ℝ) ^ (-(2471 * u)) :=
          mul_le_mul_of_nonneg_left hprod_le (by norm_num)
        _ ≤ 5 * (2 : ℝ) ^ ((-5 : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep (by norm_num)
        _ = 5 * (1 / 32) := by rw [hneg5]
    linarith
  simpa [hc, d, k, H, s, ρ, F, q, u, mul_assoc] using hfinal

end

end P312III