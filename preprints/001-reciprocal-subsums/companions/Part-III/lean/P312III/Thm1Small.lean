import P312III.Thm1FreqBasic

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

@[expose] public section

namespace P312III

open Finset

noncomputable section

/-- Small-scale near threshold `H_j = 16 m 2^j`. -/
def Hsmall (m j : ℕ) : ℝ := ((16 * m * 2 ^ j : ℕ) : ℝ)

/-- Small-scale eligible fraction `ρ_j = 1/(4 · 2^{⌊(j+3)/4⌋})`. -/
def rhoSmall (j : ℕ) : ℝ :=
  1 / (4 * (2 : ℝ) ^ ((j + 3) / 4))

/-- Small-scale frequency upper endpoint `U = P^{3m/Λ}`. -/
def Usmall (Λ : ℝ) (P m : ℕ) : ℝ :=
  (P : ℝ) ^ (3 * ((m : ℝ) / Λ))

/-- Small-scale geometric spacing parameter. -/
def ssmall (m j : ℕ) : ℝ :=
  (m : ℝ) / (1024 * (2 : ℝ) ^ j)

lemma two_pow_le_exp_nat (N : ℕ) : (2 : ℝ) ^ N ≤ Real.exp (N : ℝ) := by
  have h2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
  have hpow : (2 : ℝ) ^ N = Real.exp ((N : ℝ) * Real.log 2) := by
    calc
      (2 : ℝ) ^ N = (Real.exp (Real.log 2)) ^ N := by
        exact congrArg (fun t : ℝ => t ^ N) h2
      _ = Real.exp ((N : ℝ) * Real.log 2) := by
        rw [← Real.exp_nat_mul]
  rw [hpow]
  apply Real.exp_le_exp.mpr
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Bound the size of small-scale frequency sets from the Lemma 2.3 conditions. -/
lemma small_eligible_bound_of_conditions
    (m P j : ℕ) (Λ : ℝ) (E : Finset ℕ)
    (hΛ : 0 < Λ) (hu : 1 ≤ (m : ℝ) / Λ)
    (hEpos : 0 < E.card) (hPpos : 0 < P)
    (hzle : (2 : ℝ) ^ j ≤ (m : ℝ)) (hm1 : 1 ≤ m)
    (hs1 : 1 ≤ ssmall m j)
    (hlogm : Real.log (2 * (m : ℝ)) ≤ (m : ℝ) / Λ)
    (hdim : ∀ f ∈ samples E (⌈200 * ((m : ℝ) / Λ)⌉₊),
      Module.finrank ℝ (Submodule.span ℝ
        {v : Fin (⌈200 * ((m : ℝ) / Λ)⌉₊) → ℝ |
          ∃ q : ℤ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ Usmall Λ P m ∧
            (∀ i, |(cres (f i) q : ℝ)| ≤ Hsmall m j + 1) ∧
            v = fun i => (cres (f i) q : ℝ)}) ≤ ⌈24 * ((m : ℝ) / Λ)⌉₊)
    (hdiv : ∀ n : ℤ, n ≠ 0 → |(n : ℝ)| ≤ Usmall Λ P m + ssmall m j →
      (E.filter fun (p : ℕ) => (p : ℤ) ∣ n).card ≤ ⌈4 * ((m : ℝ) / Λ)⌉₊)
    (hineq : 5 * (1 + 2 * (Hsmall m j + 1) / ssmall m j) ^
        (⌈24 * ((m : ℝ) / Λ)⌉₊) *
      (((2 * ssmall m j + 1) * (⌈4 * ((m : ℝ) / Λ)⌉₊ : ℝ) /
        (E.card : ℝ)) / rhoSmall j ^ 2) ^
        (⌈200 * ((m : ℝ) / Λ)⌉₊) ≤ 1 / 2) :
    ((eligibleFin E (Hsmall m j) (Usmall Λ P m) (rhoSmall j)).card : ℝ) ≤
      Real.exp (1000 * ((m : ℝ) / Λ) * (1 + (j : ℝ))) := by
  classical
  let u : ℝ := (m : ℝ) / Λ
  let hc : ℕ := ⌈4 * u⌉₊
  let d : ℕ := ⌈24 * u⌉₊
  let k : ℕ := ⌈200 * u⌉₊
  let s : ℝ := ssmall m j
  let H : ℝ := Hsmall m j
  let U : ℝ := Usmall Λ P m
  let ρ : ℝ := rhoSmall j
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hu_ge1 : 1 ≤ u := by simpa [u] using hu
  have hρ_pos : 0 < ρ := by
    dsimp [ρ, rhoSmall]
    positivity
  have hρ_le1 : ρ ≤ 1 := by
    dsimp [ρ, rhoSmall]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((j + 3) / 4) := one_le_pow₀ (by norm_num)
    rw [div_le_one (by positivity)]
    nlinarith
  have hs_ge1 : 1 ≤ s := by
    simpa [s] using hs1
  have hH_nonneg : 0 ≤ H := by
    dsimp [H, Hsmall]
    positivity
  have hU_nonneg : 0 ≤ U := by
    dsimp [U, Usmall]
    positivity
  have hk_pos : 0 < k := by
    dsimp [k]
    exact Nat.ceil_pos.mpr (by positivity)
  have hVpos : 0 < E.card := hEpos
  have hHne : H + 1 ≠ 0 := by linarith
  have hρne : ρ ≠ 0 := hρ_pos.ne'
  -- Lemma 2.3.
  have hcard := lemma23 E H U ρ k d hc s hEpos hH_nonneg hU_nonneg hρ_pos hρ_le1
    hs_ge1 hk_pos (by simpa [hc, d, k, s, H, U, ρ] using hdim)
    (by simpa [hc, s, H, U, ρ] using hdiv)
    (by simpa [hc, d, k, s, H, U, ρ] using hineq)
  -- Bound `k ≤ 201 u`, `d ≤ 25 u`.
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
    linarith
  -- `F = 1 + 2(H+1)/s ≤ 2^(16+2j)`.
  have hF_le : 1 + 2 * (H + 1) / s ≤ (2 : ℝ) ^ (16 + 2 * j) := by
    have hz1 : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hzpos : 0 < (2 : ℝ) ^ j := by positivity
    have hs_eq : s = (m : ℝ) / (1024 * (2 : ℝ) ^ j) := rfl
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
    have hH_eq : H = 16 * (m : ℝ) * (2 : ℝ) ^ j := by
      dsimp [H, Hsmall]
      push_cast
      ring
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm1
    have hratio1 : 2 * (16 * (m : ℝ) * (2 : ℝ) ^ j) / s =
        32768 * ((2 : ℝ) ^ j) ^ 2 := by
      rw [hs_eq]
      field_simp [hmR.ne', hzpos.ne']
      ring
    have hratio2 : 2 * 1 / s = 2048 * (2 : ℝ) ^ j / (m : ℝ) := by
      rw [hs_eq]
      field_simp [hmR.ne', hzpos.ne']
      ring
    have hratio : 2 * (H + 1) / s =
        32768 * ((2 : ℝ) ^ j) ^ 2 + 2048 * (2 : ℝ) ^ j / (m : ℝ) := by
      have hH1 : H + 1 = 16 * (m : ℝ) * (2 : ℝ) ^ j + 1 := by rw [hH_eq]
      calc
        2 * (H + 1) / s = (2 * (H + 1)) / s := by ring
        _ = 2 * (16 * (m : ℝ) * (2 : ℝ) ^ j) / s + 2 * 1 / s := by
              rw [hH1]; ring
        _ = 32768 * ((2 : ℝ) ^ j) ^ 2 + 2048 * (2 : ℝ) ^ j / (m : ℝ) := by
              rw [hratio1, hratio2]
    have hzle_m : (2 : ℝ) ^ j ≤ (m : ℝ) := hzle
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hdiv_le : 2048 * (2 : ℝ) ^ j / (m : ℝ) ≤
        2048 * ((2 : ℝ) ^ j) ^ 2 := by
      rw [div_le_iff₀ hmR]
      have hz2 : (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ j) ^ 2 := by
        have := mul_le_mul hz1 hzle (by positivity) (by positivity)
        nlinarith
      have h1 : 2048 * (2 : ℝ) ^ j ≤ 2048 * ((2 : ℝ) ^ j) ^ 2 :=
        mul_le_mul_of_nonneg_left hz2 (by norm_num)
      nlinarith
    have hratio_le : 2 * (H + 1) / s ≤ 34816 * ((2 : ℝ) ^ j) ^ 2 := by
      rw [hratio]
      nlinarith
    have hz2_ge1 : 1 ≤ ((2 : ℝ) ^ j) ^ 2 := one_le_pow₀ hz1
    have hbase : 1 + 2 * (H + 1) / s ≤ 65536 * ((2 : ℝ) ^ j) ^ 2 := by
      nlinarith
    have hpoweq : ((2 : ℝ) ^ j) ^ 2 = (2 : ℝ) ^ (2 * j) := by
      rw [← pow_mul]
      congr 1
      ring
    have h65536 : (65536 : ℝ) = (2 : ℝ) ^ 16 := by norm_num
    calc
      1 + 2 * (H + 1) / s ≤ 65536 * ((2 : ℝ) ^ j) ^ 2 := hbase
      _ = (2 : ℝ) ^ (16 + 2 * j) := by
            rw [h65536, hpoweq, pow_add]
  -- Bound `(1/ρ)^k ≤ 2^((2+j) k)`.
  have hrho_inv : (1 / ρ) ≤ (2 : ℝ) ^ (2 + j) := by
    have hpow : (2 : ℝ) ^ ((j + 3) / 4) ≤ (2 : ℝ) ^ j := by
      apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      have : (j + 3) / 4 ≤ j := by omega
      exact this
    have hpow2 : (2 : ℝ) ^ (2 + j) = 4 * (2 : ℝ) ^ j := by
      rw [pow_add]
      norm_num
    dsimp [ρ, rhoSmall]
    rw [one_div, one_div, inv_inv, hpow2]
    exact mul_le_mul_of_nonneg_left hpow (by norm_num)
  have hrho_pow_le : (1 / ρ) ^ k ≤ (2 : ℝ) ^ ((2 + j) * k) := by
    have h := pow_le_pow_left₀ (by positivity) hrho_inv k
    calc
      (1 / ρ) ^ k ≤ ((2 : ℝ) ^ (2 + j)) ^ k := h
      _ = (2 : ℝ) ^ ((2 + j) * k) := by rw [pow_mul]
  -- Bound the ceiling factor.
  let F : ℝ := 1 + 2 * (H + 1) / s
  let B : ℝ := 4 * (1 / ρ) ^ k * F ^ d
  have hF_ge1 : 1 ≤ F := by
    dsimp [F]
    have : 0 ≤ 2 * (H + 1) / s := by positivity
    linarith
  have hB_ge1 : 1 ≤ B := by
    dsimp [B]
    have hρpow : 1 ≤ (1 / ρ) ^ k := one_le_pow₀ (by
      rw [one_le_div hρ_pos]
      exact hρ_le1)
    have hFd : 1 ≤ F ^ d := one_le_pow₀ hF_ge1
    nlinarith [hρpow, hFd]
  have hB_nonneg : 0 ≤ B := by linarith
  have hceil_le : (⌈B⌉₊ : ℝ) ≤ 2 * B := by
    have hlt : (⌈B⌉₊ : ℝ) < B + 1 := Nat.ceil_lt_add_one hB_nonneg
    linarith
  have hFpow : F ^ d ≤ ((2 : ℝ) ^ (16 + 2 * j)) ^ d := by
    apply pow_le_pow_left₀ (by positivity)
    simpa [F, H, s] using hF_le
  have hB_le_pow : B ≤ (2 : ℝ) ^ (2 + (2 + j) * k + (16 + 2 * j) * d) := by
    dsimp [B]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4]
    calc
      (2 : ℝ) ^ 2 * (1 / ρ) ^ k * F ^ d
          ≤ (2 : ℝ) ^ 2 * (2 : ℝ) ^ ((2 + j) * k) *
              ((2 : ℝ) ^ (16 + 2 * j)) ^ d := by
            apply mul_le_mul
            · apply mul_le_mul_of_nonneg_left hrho_pow_le (by positivity)
            · exact hFpow
            · exact pow_nonneg (by positivity) d
            · positivity
      _ = (2 : ℝ) ^ (2 + (2 + j) * k + (16 + 2 * j) * d) := by
            have hdeq : ((2 : ℝ) ^ (16 + 2 * j)) ^ d =
                (2 : ℝ) ^ ((16 + 2 * j) * d) := by rw [pow_mul]
            rw [hdeq]
            rw [← pow_add, ← pow_add]
  have hB_le_exp : B ≤ Real.exp (2 + (2 + j) * k + (16 + 2 * j) * d : ℝ) := by
    calc
      B ≤ (2 : ℝ) ^ (2 + (2 + j) * k + (16 + 2 * j) * d) := hB_le_pow
      _ ≤ Real.exp ((2 + (2 + j) * k + (16 + 2 * j) * d : ℕ) : ℝ) :=
            two_pow_le_exp_nat _
      _ = Real.exp (2 + (2 + j) * k + (16 + 2 * j) * d : ℝ) := by push_cast; ring_nf
  have hs_one_le : 1 + s ≤ Real.exp u := by
    have hm_pos : 0 < 2 * (m : ℝ) := by positivity
    have hexp : 2 * (m : ℝ) ≤ Real.exp u := by
      have hlog := hlogm
      dsimp [u]
      exact (Real.log_le_iff_le_exp hm_pos).mp hlog
    have h1024 : s ≤ (m : ℝ) := by
      dsimp [s, ssmall]
      have hzpos : 0 < (2 : ℝ) ^ j := by positivity
      have hden : (1 : ℝ) ≤ 1024 * (2 : ℝ) ^ j := by
        have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)
        nlinarith
      rw [div_le_iff₀ (by positivity)]
      have hmR : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith
  have hcard_bound : ((eligibleFin E H U ρ).card : ℝ) ≤
      (1 + s) * (⌈B⌉₊ : ℝ) := by
    have hc := hcard
    have hB_eq : B = 4 * (1 / ρ) ^ k * (1 + 2 * (H + 1) / s) ^ d := rfl
    rw [hB_eq]
    exact hc
  have hB_exp_bound : 2 * B ≤
      Real.exp (3 + (2 + (j : ℝ)) * k + (16 + 2 * (j : ℝ)) * d) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      norm_num at h ⊢
      exact h
    calc
      2 * B ≤ Real.exp 1 * Real.exp (2 + (2 + j) * k + (16 + 2 * j) * d : ℝ) :=
        mul_le_mul h2 hB_le_exp (by positivity) (Real.exp_pos _).le
      _ = Real.exp (1 + (2 + (2 + j) * k + (16 + 2 * j) * d : ℝ)) := by
        rw [← Real.exp_add]
      _ = Real.exp (3 + (2 + (j : ℝ)) * k + (16 + 2 * (j : ℝ)) * d) := by
        congr 1
        push_cast
        ring
  have hfull : ((eligibleFin E H U ρ).card : ℝ) ≤
      Real.exp (u + (3 + (2 + (j : ℝ)) * k + (16 + 2 * (j : ℝ)) * d)) := by
    calc
      ((eligibleFin E H U ρ).card : ℝ) ≤ (1 + s) * (⌈B⌉₊ : ℝ) := hcard_bound
      _ ≤ Real.exp u * (2 * B) := by
        exact mul_le_mul hs_one_le hceil_le (by positivity) (Real.exp_pos _).le
      _ ≤ Real.exp u *
            Real.exp (3 + (2 + (j : ℝ)) * k + (16 + 2 * (j : ℝ)) * d) :=
        mul_le_mul_of_nonneg_left hB_exp_bound (Real.exp_pos _).le
      _ = Real.exp (u + (3 + (2 + (j : ℝ)) * k + (16 + 2 * (j : ℝ)) * d)) := by
        rw [← Real.exp_add]
  have hexp_coeff : u + (3 + (2 + (j : ℝ)) * (k : ℝ) +
        (16 + 2 * (j : ℝ)) * (d : ℝ)) ≤
      1000 * u * (1 + (j : ℝ)) := by
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hj1 : (1 : ℝ) ≤ 1 + (j : ℝ) := by linarith
    have h2j : 2 + (j : ℝ) ≤ 2 * (1 + (j : ℝ)) := by linarith
    have h16j : 16 + 2 * (j : ℝ) ≤ 18 * (1 + (j : ℝ)) := by linarith
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hterm1 : (2 + (j : ℝ)) * (k : ℝ) ≤
        402 * u * (1 + (j : ℝ)) := by
      calc
        (2 + (j : ℝ)) * (k : ℝ) ≤ (2 * (1 + (j : ℝ))) * (201 * u) :=
          mul_le_mul h2j hk_le hk_nonneg (by positivity)
        _ = 402 * u * (1 + (j : ℝ)) := by ring
    have hterm2 : (16 + 2 * (j : ℝ)) * (d : ℝ) ≤
        450 * u * (1 + (j : ℝ)) := by
      calc
        (16 + 2 * (j : ℝ)) * (d : ℝ) ≤ (18 * (1 + (j : ℝ))) * (25 * u) :=
          mul_le_mul h16j hd_le hd_nonneg (by positivity)
        _ = 450 * u * (1 + (j : ℝ)) := by ring
    have hu1 : 1 ≤ u := hu_ge1
    have hu3 : u + 3 ≤ 4 * u * (1 + (j : ℝ)) := by
      have h4 : 3 ≤ 3 * u := by linarith
      have hu_le : u ≤ u * (1 + (j : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hj1 (by linarith : (0 : ℝ) ≤ u)
        linarith
      nlinarith
    linarith
  have hfinal_exp : Real.exp (u + (3 + (2 + (j : ℝ)) * k +
        (16 + 2 * (j : ℝ)) * d)) ≤
      Real.exp (1000 * u * (1 + (j : ℝ))) :=
    Real.exp_le_exp.mpr hexp_coeff
  exact hfull.trans hfinal_exp

end

end P312III