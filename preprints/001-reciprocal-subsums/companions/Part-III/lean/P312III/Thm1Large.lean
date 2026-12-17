import P312III.Thm1SmallAll

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

@[expose] public section

namespace P312III

open Filter Finset

noncomputable section

/-- Small-scale cutoff `j₀ = ⌊log₂ m⌋/100`. -/
def j0 (m : ℕ) : ℕ := Nat.log 2 m / 100

/-- Large-scale cutoff `J = ⌊log₂ P⌋/100`. -/
def Jcut (P : ℕ) : ℕ := Nat.log 2 P / 100

/-- Fejér frequency cutoff `K = ⌊P^{3m/Λ}⌋`. -/
def Kcut (Λ : ℝ) (P m : ℕ) : ℕ := ⌊Usmall Λ P m⌋₊

/-- Frequency interval `[100m+1, K-1]`. -/
def freqRange (m K : ℕ) : Finset ℤ :=
  Finset.Icc ((100 * m + 1 : ℕ) : ℤ) ((K : ℤ) - 1)

/-- Large-scale witness count `k₁ = ⌈5u⌉`. -/
def k1 (m : ℕ) (Λ : ℝ) : ℕ := ⌈5 * ((m : ℝ) / Λ)⌉₊

lemma two_pow_log_le_self {n : ℕ} (hn : 0 < n) : 2 ^ Nat.log 2 n ≤ n := by
  simpa using Nat.pow_log_le_self (b := 2) (x := n) (Nat.pos_iff_ne_zero.mp hn)

lemma lt_two_pow_succ_log {n : ℕ} (hn : 0 < n) :
    n < 2 ^ (Nat.log 2 n).succ := by
  have hb : 1 < 2 := by norm_num
  simpa using Nat.lt_pow_succ_log_self hb n

lemma hundred_mul_le_log_of_le_j0 {m j : ℕ} (hj : j ≤ j0 m) :
    100 * j ≤ Nat.log 2 m := by
  have hdiv := Nat.div_add_mod (Nat.log 2 m) 100
  have hrem := Nat.mod_lt (Nat.log 2 m) (by norm_num : 0 < 100)
  unfold j0 at hj
  have hj100 : 100 * j ≤ 100 * (Nat.log 2 m / 100) := Nat.mul_le_mul_left 100 hj
  omega

lemma z_rpow_le_of_j_le_j0 {m j : ℕ} (hm : 0 < m) (hj : j ≤ j0 m) :
    (2 : ℝ) ^ j ≤ (m : ℝ) ^ ((1 : ℝ) / 100) := by
  have hlog := hundred_mul_le_log_of_le_j0 hj
  have hnat : (2 : ℕ) ^ (100 * j) ≤ m := by
    calc
      (2 : ℕ) ^ (100 * j) ≤ 2 ^ Nat.log 2 m :=
        Nat.pow_le_pow_right (by norm_num) hlog
      _ ≤ m := two_pow_log_le_self hm
  have hcast : ((2 : ℕ) ^ (100 * j) : ℝ) = ((2 : ℝ) ^ j) ^ 100 := by
    calc
      ((2 : ℕ) ^ (100 * j) : ℝ) = (2 : ℝ) ^ (100 * j) := by push_cast; ring
      _ = (2 : ℝ) ^ (j * 100) := by rw [mul_comm 100 j]
      _ = ((2 : ℝ) ^ j) ^ 100 := by rw [pow_mul]
  have hpowR : ((2 : ℝ) ^ j) ^ 100 ≤ (m : ℝ) := by
    rw [← hcast]
    exact_mod_cast hnat
  have ha_pos : 0 < (2 : ℝ) ^ j := by positivity
  have htake := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ j) ^ 100)
    hpowR (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 100)
  calc
    (2 : ℝ) ^ j = (((2 : ℝ) ^ j) ^ ((100 : ℕ) : ℝ)) ^ ((1 : ℝ) / 100) := by
      rw [← Real.rpow_mul ha_pos.le]
      have hx : ((100 : ℕ) : ℝ) * ((1 : ℝ) / 100) = 1 := by norm_num
      rw [hx, Real.rpow_one]
    _ = (((2 : ℝ) ^ j) ^ 100) ^ ((1 : ℝ) / 100) := by
          rw [Real.rpow_natCast]
    _ ≤ (m : ℝ) ^ ((1 : ℝ) / 100) := htake

lemma two_pow_j_le_m_of_j_le_j0 {m j : ℕ} (hm : 0 < m) (hj : j ≤ j0 m) :
    (2 : ℝ) ^ j ≤ (m : ℝ) := by
  have hlog := hundred_mul_le_log_of_le_j0 hj
  have hnat1 : (2 : ℕ) ^ j ≤ (2 : ℕ) ^ (100 * j) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnat2 : (2 : ℕ) ^ (100 * j) ≤ m := by
    calc
      (2 : ℕ) ^ (100 * j) ≤ 2 ^ Nat.log 2 m :=
        Nat.pow_le_pow_right (by norm_num) hlog
      _ ≤ m := two_pow_log_le_self hm
  have hnat : (2 : ℕ) ^ j ≤ m := hnat1.trans hnat2
  exact_mod_cast hnat

lemma m_lt_two_pow_of_j0_lt {m j : ℕ} (hm : 0 < m) (hj : j0 m < j) :
    (m : ℝ) < (2 : ℝ) ^ (100 * j) := by
  have hlt := lt_two_pow_succ_log hm
  have hdiv := Nat.div_add_mod (Nat.log 2 m) 100
  have hrem := Nat.mod_lt (Nat.log 2 m) (by norm_num : 0 < 100)
  have hj' : Nat.log 2 m + 1 ≤ 100 * j := by
    unfold j0 at hj
    omega
  have hnat : m < (2 : ℕ) ^ (100 * j) := by
    calc
      m < 2 ^ (Nat.log 2 m).succ := hlt
      _ = 2 ^ (Nat.log 2 m + 1) := by rw [Nat.succ_eq_add_one]
      _ ≤ 2 ^ (100 * j) := Nat.pow_le_pow_right (by norm_num) hj'
  have hcast : (m : ℝ) < ((2 : ℕ) ^ (100 * j) : ℝ) := by exact_mod_cast hnat
  have h2 : ((2 : ℕ) ^ (100 * j) : ℝ) = (2 : ℝ) ^ (100 * j) := by
    push_cast
    ring
  rwa [h2] at hcast

lemma Jcut_large_pow {P : ℕ} (hP : 0 < P) :
    P < (2 : ℕ) ^ (100 * Jcut P + 100) := by
  let L := Nat.log 2 P
  have hP' : P < 2 ^ L.succ := lt_two_pow_succ_log hP
  have hdiv := Nat.div_add_mod L 100
  have hrem := Nat.mod_lt L (by norm_num : 0 < 100)
  have hL : L + 1 ≤ 100 * Jcut P + 100 := by
    unfold Jcut
    omega
  calc
    P < 2 ^ L.succ := hP'
    _ = 2 ^ (L + 1) := by rw [Nat.succ_eq_add_one]
    _ ≤ 2 ^ (100 * Jcut P + 100) := Nat.pow_le_pow_right (by norm_num) hL

lemma P_rpow_le_four_two_pow_J {P : ℕ} (hP : 2 ≤ P) :
    (P : ℝ) ^ ((1 : ℝ) / 50) ≤ 4 * ((2 : ℝ) ^ Jcut P) ^ 2 := by
  have hP0 : 0 < P := by omega
  have hnat := Jcut_large_pow hP0
  have hleR : (P : ℝ) ≤ ((2 : ℕ) ^ (100 * Jcut P + 100) : ℝ) := by exact_mod_cast hnat.le
  have hcast : ((2 : ℕ) ^ (100 * Jcut P + 100) : ℝ) =
      (2 : ℝ) ^ (100 * Jcut P + 100) := by push_cast; ring
  rw [hcast] at hleR
  have htake := Real.rpow_le_rpow (Nat.cast_nonneg P) hleR (by norm_num : (0 : ℝ) ≤ 1 / 50)
  have hright : ((2 : ℝ) ^ (100 * Jcut P + 100)) ^ ((1 : ℝ) / 50) =
      4 * ((2 : ℝ) ^ Jcut P) ^ 2 := by
    have hexp : (((100 * Jcut P + 100 : ℕ) : ℝ) * ((1 : ℝ) / 50)) =
        ((2 * Jcut P + 2 : ℕ) : ℝ) := by
      push_cast
      norm_num
      ring
    calc
      ((2 : ℝ) ^ (100 * Jcut P + 100)) ^ ((1 : ℝ) / 50)
          = (2 : ℝ) ^ (((100 * Jcut P + 100 : ℕ) : ℝ) * ((1 : ℝ) / 50)) := by
            rw [← Real.rpow_natCast (x := (2 : ℝ)) (n := 100 * Jcut P + 100),
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = (2 : ℝ) ^ (((2 * Jcut P + 2 : ℕ) : ℝ)) := by rw [hexp]
      _ = (2 : ℝ) ^ (2 * Jcut P + 2) := by rw [Real.rpow_natCast]
      _ = 4 * ((2 : ℝ) ^ Jcut P) ^ 2 := by
            rw [pow_add, show 2 * Jcut P = Jcut P * 2 by ring, pow_mul]
            norm_num
            ring
  rwa [hright] at htake

lemma near_card_le_mul {E : Finset ℕ} {H hc : ℕ} {d : ℤ} {B : ℝ}
    (hHpos : (H : ℤ) < d) (hd_bound : ∀ r ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
      |((d - r : ℤ) : ℝ)| ≤ B)
    (hdiv : ∀ n : ℤ, n ≠ 0 → |(n : ℝ)| ≤ B →
      (E.filter fun (p : ℕ) => (p : ℤ) ∣ n).card ≤ hc) :
    (E.filter fun p => |(cres p d : ℝ)| ≤ (H : ℝ)).card ≤ (2 * H + 1) * hc := by
  classical
  let R : Finset ℤ := Finset.Icc (-(H : ℤ)) (H : ℤ)
  let F : ℤ → Finset ℕ := fun r => E.filter fun p => (p : ℤ) ∣ (d - r)
  have hsub : (E.filter fun p => |(cres p d : ℝ)| ≤ (H : ℝ)) ⊆ R.biUnion F := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    let r : ℤ := cres p d
    have hr_absZ : |r| ≤ (H : ℤ) := by
      have hreal : ((|r| : ℤ) : ℝ) ≤ (H : ℝ) := by
        simpa [r, Int.cast_abs] using hp'.2
      exact_mod_cast hreal
    have hr_mem : r ∈ R := by
      change r ∈ Finset.Icc (-(H : ℤ)) (H : ℤ)
      rw [Finset.mem_Icc]
      exact abs_le.mp hr_absZ
    refine Finset.mem_biUnion.mpr ⟨r, hr_mem, ?_⟩
    change p ∈ E.filter (fun p : ℕ => (p : ℤ) ∣ (d - r))
    rw [Finset.mem_filter]
    refine ⟨hp'.1, ?_⟩
    have hdvd : (p : ℤ) ∣ d - cres p d := by
      simpa [sub_eq_add_neg] using (show (p : ℤ) ∣ d - cres p d from by
        have h1 := cres_dvd p d
        simpa using h1)
    simpa [r] using hdvd
  have hcard := Finset.card_le_card hsub
  have hle_sum : (R.biUnion F).card ≤ ∑ r ∈ R, (F r).card := Finset.card_biUnion_le
  have hRcard : R.card = 2 * H + 1 := by
    dsimp [R]
    rw [Int.card_Icc]
    omega
  have hFbound : ∀ r ∈ R, (F r).card ≤ hc := by
    intro r hr
    have hrne : d - r ≠ 0 := by
      have hrle : r ≤ (H : ℤ) := (Finset.mem_Icc.mp hr).2
      omega
    exact hdiv (d - r) hrne (hd_bound r hr)
  calc
    (E.filter fun p => |(cres p d : ℝ)| ≤ (H : ℝ)).card
        ≤ (R.biUnion F).card := hcard
    _ ≤ ∑ r ∈ R, (F r).card := hle_sum
    _ ≤ ∑ _r ∈ R, hc := by
          apply Finset.sum_le_sum
          intro r hr
          exact hFbound r hr
    _ = R.card * hc := by simp
    _ = (2 * H + 1) * hc := by rw [hRcard]

/-- Small-scale success set `D_j` restricted to the frequency interval. -/
def smallD (Λ : ℝ) (m P j : ℕ) (E : Finset ℕ) : Finset ℤ :=
  (freqRange m (Kcut Λ P m)).filter fun d =>
    rhoSmall j * (E.card : ℝ) ≤
      ((E.filter fun p => |(cres p d : ℝ)| ≤ Hsmall m j).card : ℝ)

lemma smallD_mono (Λ : ℝ) (m P : ℕ) (E : Finset ℕ) {i j : ℕ}
    (hij : i ≤ j) : smallD Λ m P i E ⊆ smallD Λ m P j E := by
  intro d hd
  have hd' := Finset.mem_filter.mp hd
  refine Finset.mem_filter.mpr ⟨hd'.1, ?_⟩
  have hHle : Hsmall m i ≤ Hsmall m j := by
    dsimp [Hsmall]
    have hpow : (2 : ℕ) ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hij
    have hnat : 16 * m * 2 ^ i ≤ 16 * m * 2 ^ j := Nat.mul_le_mul_left (16 * m) hpow
    exact_mod_cast hnat
  have hrho_le : rhoSmall j ≤ rhoSmall i := by
    let a := (i + 3) / 4
    let b := (j + 3) / 4
    have hab : a ≤ b := by
      dsimp [a, b]
      omega
    have hden : 4 * (2 : ℝ) ^ a ≤ 4 * (2 : ℝ) ^ b := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hab
    dsimp [rhoSmall]
    change 1 / (4 * (2 : ℝ) ^ b) ≤ 1 / (4 * (2 : ℝ) ^ a)
    exact one_div_le_one_div_of_le (by positivity) hden
  have hfilter : (E.filter fun p => |(cres p d : ℝ)| ≤ Hsmall m i) ⊆
      (E.filter fun p => |(cres p d : ℝ)| ≤ Hsmall m j) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp'.1, hp'.2.trans hHle⟩
  have hcard : ((E.filter fun p => |(cres p d : ℝ)| ≤ Hsmall m i).card : ℝ) ≤
      ((E.filter fun p => |(cres p d : ℝ)| ≤ Hsmall m j).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hfilter
  have hNnonneg : 0 ≤ (E.card : ℝ) := Nat.cast_nonneg _
  calc
    rhoSmall j * (E.card : ℝ) ≤ rhoSmall i * (E.card : ℝ) :=
      mul_le_mul_of_nonneg_right hrho_le hNnonneg
    _ ≤ ((E.filter fun p => |(cres p d : ℝ)| ≤ Hsmall m i).card : ℝ) := hd'.2
    _ ≤ ((E.filter fun p => |(cres p d : ℝ)| ≤ Hsmall m j).card : ℝ) := hcard

lemma smallD_subset_eligible (Λ : ℝ) {m P j : ℕ} {E : Finset ℕ} :
    smallD Λ m P j E ⊆ eligibleFin E (Hsmall m j) (Usmall Λ P m) (rhoSmall j) := by
  intro d hd
  have hd' := Finset.mem_filter.mp hd
  have hdRange := Finset.mem_Icc.mp hd'.1
  have hK_le_U : (Kcut Λ P m : ℝ) ≤ Usmall Λ P m := by
    dsimp [Kcut]
    exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg P) _)
  have hd0 : 0 ≤ (d : ℝ) := by
    have hz : (0 : ℤ) ≤ d := by
      have : (0 : ℤ) ≤ ((100 * m + 1 : ℕ) : ℤ) := by positivity
      linarith [hdRange.1]
    exact_mod_cast hz
  have hdU : (d : ℝ) ≤ Usmall Λ P m := by
    have hdK : d ≤ (Kcut Λ P m : ℤ) := by linarith [hdRange.2]
    have hcast : (d : ℝ) ≤ (Kcut Λ P m : ℝ) := by exact_mod_cast hdK
    exact hcast.trans hK_le_U
  have hcard_le : ((E.filter fun p => |(cres p d : ℝ)| ≤ Hsmall m j).card : ℝ) ≤
      ((E.filter fun p => |(cres p d : ℝ)| ≤ Hsmall m j + 1).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hp'.1, by linarith [hp'.2]⟩)
  have hmem : Eligible E (Hsmall m j) (Usmall Λ P m) (rhoSmall j) d := by
    unfold Eligible
    refine ⟨hd0, hdU, ?_⟩
    exact hd'.2.trans hcard_le
  exact mem_eligibleFin.mpr hmem

lemma Hsmall_zero_eq (m : ℕ) : Hsmall m 0 = 16 * (m : ℝ) := by
  dsimp [Hsmall]
  push_cast
  ring

/-- For `d ≥ 100m`, the fraction of primes near `0 mod p` within distance
`16m` is at most `1/16`. -/
lemma near_fraction_zero {C0 Λ : ℝ} {m P : ℕ} {E : Finset ℕ} {d : ℤ}
    (hC0 : 1 ≤ C0) (hΛ : 10 ^ 30 * C0 ^ 2 ≤ Λ)
    (hmΛ : Λ ≤ (m : ℝ))
    (hP32 : (32 : ℝ) ≤ (P : ℝ)) (hPbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (P : ℝ))
    (hprime : ∀ p ∈ E, p.Prime) (hPle : ∀ p ∈ E, P ≤ p)
    (hNbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (E.card : ℝ))
    (hUge : 16 * (m : ℝ) ≤ Usmall Λ P m)
    (hd : d ∈ freqRange m (Kcut Λ P m)) :
    ((E.filter fun p => |(cres p d : ℝ)| ≤ Hsmall m 0).card : ℝ) ≤
      (1 / 16 : ℝ) * (E.card : ℝ) := by
  classical
  have hΛpos : 0 < Λ := by nlinarith
  have hC0pos : 0 < C0 := by linarith
  have hmpos : 0 < (m : ℝ) := by
    have hΛ1 : (1 : ℝ) ≤ Λ := by nlinarith [hC0, hΛ]
    linarith
  have hPpos : 0 < (P : ℝ) := by linarith
  have hP2 : 2 ≤ P := by exact_mod_cast (show (2 : ℝ) ≤ P by linarith)
  have hu_ge1 : 1 ≤ (m : ℝ) / Λ := by
    rw [le_div_iff₀ hΛpos]; simpa using hmΛ
  let u : ℝ := (m : ℝ) / Λ
  let hc : ℕ := ⌈4 * u⌉₊
  have hc_ge : 4 * u ≤ (hc : ℝ) := Nat.le_ceil (4 * u)
  have hc_le : (hc : ℝ) ≤ 5 * u := by
    dsimp [hc]
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 4 * u by positivity)
    linarith [hu_ge1]
  let U : ℝ := Usmall Λ P m
  have hU_eq : U = (P : ℝ) ^ (3 * u) := rfl
  have hPpow_u_ge2 : (2 : ℝ) ≤ (P : ℝ) ^ u := by
    have hmono : (P : ℝ) ^ (1 : ℝ) ≤ (P : ℝ) ^ u :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (P : ℝ)) hu_ge1
    have hmono' : (P : ℝ) ≤ (P : ℝ) ^ u := by simpa using hmono
    exact (by linarith : (2 : ℝ) ≤ (P : ℝ)).trans hmono'
  let B : ℝ := U + 16 * (m : ℝ)
  have hB_exp : B ≤ Real.exp ((hc : ℝ) * Real.log (P : ℝ)) := by
    have hHleU : 16 * (m : ℝ) ≤ U := hUge
    have hBU : B ≤ 2 * U := by dsimp [B]; linarith
    have h2U : 2 * U ≤ (P : ℝ) ^ u * U :=
      mul_le_mul_of_nonneg_right hPpow_u_ge2 (by linarith)
    have hcomb : (P : ℝ) ^ u * U = (P : ℝ) ^ (4 * u) := by
      rw [hU_eq]
      rw [show (4 : ℝ) * u = u + 3 * u by ring]
      rw [Real.rpow_add hPpos]
    have hP4exp : (P : ℝ) ^ (4 * u) = Real.exp ((4 * u) * Real.log (P : ℝ)) := by
      rw [Real.rpow_def_of_pos hPpos]
      congr 1
      ring
    have hlogPpos : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
    have hcoef : (4 * u) * Real.log (P : ℝ) ≤ (hc : ℝ) * Real.log (P : ℝ) :=
      mul_le_mul_of_nonneg_right hc_ge hlogPpos.le
    calc
      B ≤ 2 * U := hBU
      _ ≤ (P : ℝ) ^ u * U := h2U
      _ = (P : ℝ) ^ (4 * u) := hcomb
      _ = Real.exp ((4 * u) * Real.log (P : ℝ)) := hP4exp
      _ ≤ Real.exp ((hc : ℝ) * Real.log (P : ℝ)) := Real.exp_le_exp.mpr hcoef
  have hdivp : ∀ n : ℤ, n ≠ 0 → |(n : ℝ)| ≤ B →
      (E.filter fun (p : ℕ) => (p : ℤ) ∣ n).card ≤ hc := by
    intro n hn hnB
    exact prime_divisor_card_le hP2 hprime hPle hn hnB hB_exp
  have hH0_nat : Hsmall m 0 = ((16 * m : ℕ) : ℝ) := by
    rw [Hsmall_zero_eq]
    push_cast
    ring
  have hHpos : ((16 * m : ℕ) : ℤ) < d := by
    have hdlow := (Finset.mem_Icc.mp hd).1
    have hleq : ((100 * m + 1 : ℕ) : ℤ) ≤ d := hdlow
    have hmposNat : 0 < m := by
      by_contra h
      have hm0 : m = 0 := by omega
      rw [hm0] at hmpos
      simp at hmpos
    have hmlt : ((16 * m : ℕ) : ℤ) < ((100 * m + 1 : ℕ) : ℤ) := by
      have hnat : 16 * m < 100 * m + 1 := by omega
      exact_mod_cast hnat
    linarith
  have hd_bound : ∀ r ∈ Finset.Icc (-((16 * m : ℕ) : ℤ)) ((16 * m : ℕ) : ℤ),
      |((d - r : ℤ) : ℝ)| ≤ B := by
    intro r hr
    have hr' := Finset.mem_Icc.mp hr
    have hdRange := Finset.mem_Icc.mp hd
    have hd_ge : ((16 * m : ℕ) : ℤ) < d := hHpos
    have hnonneg : 0 ≤ d - r := by omega
    have habs : |((d - r : ℤ) : ℝ)| = ((d - r : ℤ) : ℝ) := by
      rw [abs_of_nonneg]
      exact_mod_cast hnonneg
    rw [habs]
    have hK_le_U : (Kcut Λ P m : ℝ) ≤ U := by
      dsimp [Kcut, U]
      exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg P) _)
    have hd_le_K : (d : ℝ) ≤ (Kcut Λ P m : ℝ) := by
      have : d ≤ ((Kcut Λ P m : ℤ) - 1) := hdRange.2
      have hdK : d ≤ (Kcut Λ P m : ℤ) := by linarith
      exact_mod_cast hdK
    have hd_le_U : (d : ℝ) ≤ U := hd_le_K.trans hK_le_U
    have hr_ge : (-((16 * m : ℕ) : ℝ)) ≤ (r : ℝ) := by
      have : (-((16 * m : ℕ) : ℤ)) ≤ r := hr'.1
      exact_mod_cast this
    have hdr_le : ((d - r : ℤ) : ℝ) ≤ (d : ℝ) + 16 * (m : ℝ) := by
      push_cast
      have hcast : ((16 * m : ℕ) : ℝ) = 16 * (m : ℝ) := by push_cast; ring
      rw [← hcast]
      linarith [hr_ge]
    dsimp [B]
    linarith [hd_le_U, hdr_le]
  have hnear := near_card_le_mul (E := E) (H := 16 * m) (hc := hc) (d := d)
    (B := B) hHpos hd_bound hdivp
  have hnearR : ((E.filter fun p => |(cres p d : ℝ)| ≤ Hsmall m 0).card : ℝ) ≤
      (((2 * (16 * m) + 1 : ℕ) : ℝ) * (hc : ℝ)) := by
    have h1 : (E.filter fun p => |(cres p d : ℝ)| ≤ Hsmall m 0).card ≤
        (2 * (16 * m) + 1) * hc := by
      have heq : Hsmall m 0 = (((16 * m : ℕ) : ℝ)) := hH0_nat
      simpa [heq] using hnear
    have h1R : (((2 * (16 * m) + 1 : ℕ) * hc : ℕ) : ℝ) =
        (((2 * (16 * m) + 1 : ℕ) : ℝ) * (hc : ℝ)) := by push_cast; ring
    calc
      ((E.filter fun p => |(cres p d : ℝ)| ≤ Hsmall m 0).card : ℝ)
          ≤ (((2 * (16 * m) + 1 : ℕ) * hc : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (((2 * (16 * m) + 1 : ℕ) : ℝ) * (hc : ℝ)) := h1R
  have hratio1 : (((2 * (16 * m) + 1 : ℕ) : ℝ) * (hc : ℝ)) ≤
      165 * (C0 ^ 2 / Λ) * (E.card : ℝ) := by
    have h2H : ((2 * (16 * m) + 1 : ℕ) : ℝ) ≤ 33 * (m : ℝ) := by
      push_cast
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
        have hΛ1 : (1 : ℝ) ≤ Λ := by nlinarith [hC0, hΛ]
        linarith
      linarith
    have hmul : (((2 * (16 * m) + 1 : ℕ) : ℝ) * (hc : ℝ)) ≤
        (33 * (m : ℝ)) * (5 * u) := by
      apply mul_le_mul h2H hc_le _ _
      · positivity
      · positivity
    have hEq : (33 * (m : ℝ)) * (5 * u) = 165 * ((m : ℝ) ^ 2 / Λ) := by
      dsimp [u]
      field_simp [hΛpos.ne']
      ring
    have hm2_le_N : (m : ℝ) ^ 2 / Λ ≤ (C0 ^ 2 / Λ) * (E.card : ℝ) := by
      have hNbig' : (m : ℝ) ^ 2 ≤ C0 ^ 2 * (E.card : ℝ) := by
        have h := hNbig
        rw [div_le_iff₀ (sq_pos_of_pos hC0pos)] at h
        nlinarith [h]
      have hΛpos' : 0 < Λ := hΛpos
      calc
        (m : ℝ) ^ 2 / Λ ≤ (C0 ^ 2 * (E.card : ℝ)) / Λ :=
          div_le_div_of_nonneg_right hNbig' hΛpos'.le
        _ = (C0 ^ 2 / Λ) * (E.card : ℝ) := by ring
    calc
      (((2 * (16 * m) + 1 : ℕ) : ℝ) * (hc : ℝ))
          ≤ (33 * (m : ℝ)) * (5 * u) := by
            have hcast : ((2 * (16 * m) + 1 : ℕ) : ℝ) * (hc : ℝ) =
                ((2 * (16 * m) + 1 : ℕ) : ℝ) * (hc : ℝ) := rfl
            exact hmul
      _ = 165 * ((m : ℝ) ^ 2 / Λ) := hEq
      _ ≤ 165 * ((C0 ^ 2 / Λ) * (E.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hm2_le_N (by norm_num)
      _ = 165 * (C0 ^ 2 / Λ) * (E.card : ℝ) := by ring
  have hratio2 : 165 * (C0 ^ 2 / Λ) ≤ (1 / 16 : ℝ) := by
    rw [div_eq_mul_inv]
    have hC0sq : 0 ≤ C0 ^ 2 := sq_nonneg C0
    have hΛinv : 0 ≤ Λ⁻¹ := inv_nonneg.mpr hΛpos.le
    have hconst : (165 : ℝ) * C0 ^ 2 ≤ (1 / 16 : ℝ) * Λ := by
      have h1 : (1 / 16 : ℝ) * (10 ^ 30 * C0 ^ 2) ≤ (1 / 16 : ℝ) * Λ :=
        mul_le_mul_of_nonneg_left hΛ (by norm_num)
      have h2 : (165 : ℝ) * C0 ^ 2 ≤ (1 / 16 : ℝ) * (10 ^ 30 * C0 ^ 2) := by
        have : (165 : ℝ) ≤ (1 / 16 : ℝ) * 10 ^ 30 := by norm_num
        nlinarith [hC0sq]
      exact h2.trans h1
    calc
      165 * (C0 ^ 2 * Λ⁻¹) = (165 * C0 ^ 2) * Λ⁻¹ := by ring
      _ ≤ ((1 / 16 : ℝ) * Λ) * Λ⁻¹ := mul_le_mul_of_nonneg_right hconst hΛinv
      _ = 1 / 16 := by field_simp [hΛpos.ne']
  have hcard_pos : 0 ≤ (E.card : ℝ) := Nat.cast_nonneg _
  calc
    ((E.filter fun p => |(cres p d : ℝ)| ≤ Hsmall m 0).card : ℝ)
        ≤ 165 * (C0 ^ 2 / Λ) * (E.card : ℝ) := hnearR.trans hratio1
    _ ≤ (1 / 16 : ℝ) * (E.card : ℝ) :=
          mul_le_mul_of_nonneg_right hratio2 hcard_pos

lemma lambda_pow8_le {j : ℕ} (hj : 1 ≤ j) :
    (2 * (rhoSmall (j - 1) + (1 / (4 * (2 : ℝ) ^ (j - 1))) ^ 2)) ^ 8 ≤
      1 / (2 : ℝ) ^ j := by
  by_cases h1 : j = 1
  · subst j
    dsimp [rhoSmall]
    norm_num
  · have hj2 : 2 ≤ j := by omega
    let a : ℕ := (j + 2) / 4
    have hrho_eq : rhoSmall (j - 1) = 1 / (4 * (2 : ℝ) ^ a) := by
      dsimp [rhoSmall, a]
      have : j - 1 + 3 = j + 2 := by omega
      rw [this]
    have ha_le : a ≤ 2 * j := by
      dsimp [a]
      omega
    have hc_le_rho : (1 / (4 * (2 : ℝ) ^ (j - 1))) ^ 2 ≤ rhoSmall (j - 1) := by
      rw [hrho_eq, one_div, inv_pow, one_div]
      apply inv_anti₀ (by positivity)
      have hpow : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (2 * j) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ha_le
      have hrhs : (4 * (2 : ℝ) ^ (j - 1)) ^ 2 = 16 * (2 : ℝ) ^ (2 * (j - 1)) := by
        rw [mul_pow]
        have hsq : ((2 : ℝ) ^ (j - 1)) ^ 2 = (2 : ℝ) ^ (2 * (j - 1)) := by
          rw [← pow_mul]
          congr 1
          ring
        rw [hsq]
        norm_num
      rw [hrhs]
      have hpow4 : (2 : ℝ) ^ (2 * j) = 4 * (2 : ℝ) ^ (2 * (j - 1)) := by
        have hj_decomp : 2 * j = 2 * (j - 1) + 2 := by omega
        rw [hj_decomp, pow_add]
        norm_num
        ring
      calc
        4 * (2 : ℝ) ^ a ≤ 4 * (2 : ℝ) ^ (2 * j) := by
          exact mul_le_mul_of_nonneg_left hpow (by norm_num)
        _ = 16 * (2 : ℝ) ^ (2 * (j - 1)) := by rw [hpow4]; ring
    have hlambda_le : 2 * (rhoSmall (j - 1) + (1 / (4 * (2 : ℝ) ^ (j - 1))) ^ 2) ≤
        4 * rhoSmall (j - 1) := by nlinarith
    have h4rho_eq : 4 * rhoSmall (j - 1) = 1 / (2 : ℝ) ^ a := by
      rw [hrho_eq]
      field_simp
    have hpow_eq : (1 / (2 : ℝ) ^ a) ^ 8 = 1 / (2 : ℝ) ^ (8 * a) := by
      rw [one_div, inv_pow, one_div, ← pow_mul]
      congr 1
      ring
    have hpow8 : (8 * a) ≥ j := by
      dsimp [a]
      have hdiv := Nat.div_add_mod (j + 2) 4
      have hmod := Nat.mod_lt (j + 2) (by norm_num : 0 < 4)
      omega
    have hcmp : 1 / (2 : ℝ) ^ (8 * a) ≤ 1 / (2 : ℝ) ^ j := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hpow8
    have hbase_nonneg : 0 ≤ 2 * (rhoSmall (j - 1) +
        (1 / (4 * (2 : ℝ) ^ (j - 1))) ^ 2) := by
      have hrho_pos : 0 < rhoSmall (j - 1) := by
        dsimp [rhoSmall]
        positivity
      have hsq_nonneg : 0 ≤ (1 / (4 * (2 : ℝ) ^ (j - 1))) ^ 2 := sq_nonneg _
      nlinarith [hrho_pos, hsq_nonneg]
    calc
      (2 * (rhoSmall (j - 1) + (1 / (4 * (2 : ℝ) ^ (j - 1))) ^ 2)) ^ 8
          ≤ (4 * rhoSmall (j - 1)) ^ 8 := by
            apply pow_le_pow_left₀ hbase_nonneg hlambda_le
      _ = 1 / (2 : ℝ) ^ (8 * a) := by rw [h4rho_eq, hpow_eq]
      _ ≤ 1 / (2 : ℝ) ^ j := hcmp

lemma inj_avg_psi_zero_le {C0 Λ : ℝ} {m P m' : ℕ} {E : Finset ℕ} {d : ℤ}
    (hC0 : 1 ≤ C0) (hΛ : 10 ^ 30 * C0 ^ 2 ≤ Λ)
    (hmΛ : Λ ≤ (m : ℝ))
    (hP32 : (32 : ℝ) ≤ (P : ℝ)) (hPbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (P : ℝ))
    (hprime : ∀ p ∈ E, p.Prime) (hPle : ∀ p ∈ E, P ≤ p)
    (hNbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (E.card : ℝ))
    (hUge : 16 * (m : ℝ) ≤ Usmall Λ P m)
    (h2m : 2 * m' ≤ E.card)
    (hd : d ∈ freqRange m (Kcut Λ P m)) :
    (1 / ((injSamples E m').card : ℝ)) *
        (∑ f ∈ injSamples E m', psi m (Finset.univ.image f) d) ≤
      (1 / 4 : ℝ) ^ m' := by
  classical
  have hNpos : 0 < E.card := by
    have hm2pos : 0 < (m : ℝ) ^ 2 / C0 ^ 2 := by
      have hmpos : 0 < (m : ℝ) := by
        have hΛ1 : (1 : ℝ) ≤ Λ := by nlinarith [hC0, hΛ]
        linarith
      positivity
    have hNposR : 0 < (E.card : ℝ) := lt_of_lt_of_le hm2pos hNbig
    exact_mod_cast hNposR
  have hNposR : 0 < (E.card : ℝ) := by exact_mod_cast hNpos
  have hmpos : 0 < m := by exact_mod_cast (show 0 < (m : ℝ) by
    have hΛ1 : (1 : ℝ) ≤ Λ := by nlinarith [hC0, hΛ]
    linarith)
  have hnear0 := near_fraction_zero hC0 hΛ hmΛ hP32 hPbig hprime hPle hNbig hUge hd
  have hH0eq : Hsmall m 0 = ((16 * m : ℕ) : ℝ) := by
    rw [Hsmall_zero_eq]
    push_cast
    ring
  have hnear_card : ((E.filter fun p => |(cres p d : ℝ)| ≤ ((16 * m : ℕ) : ℝ)).card : ℝ) ≤
      (1 / 16 : ℝ) * (E.card : ℝ) := by
    simpa [hH0eq] using hnear0
  have havg := avg_factorSum_sq_le (m := m) (H := 16 * m) (k := (E.filter fun p =>
      |(cres p d : ℝ)| ≤ ((16 * m : ℕ) : ℝ)).card) hmpos (by omega) (by omega)
      hprime hNpos (d := d) (le_refl _)
  have hratio : (((E.filter fun p => |(cres p d : ℝ)| ≤ ((16 * m : ℕ) : ℝ)).card : ℝ) /
      (E.card : ℝ)) ≤ 1 / 16 := by
    rw [div_le_iff₀ hNposR]
    linarith [hnear_card]
  have hc := by
    have h1 : (4 * (m : ℝ) / ((16 * m : ℕ) : ℝ)) ^ 2 = (1 / 4 : ℝ) ^ 2 := by
      have hcast : ((16 * m : ℕ) : ℝ) = 16 * (m : ℝ) := by push_cast; ring
      rw [hcast]
      field_simp [show (m : ℝ) ≠ 0 by positivity]
      norm_num
    have h2 : (4 * (m : ℝ) / ((16 * m : ℕ) : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [h1]
    calc
      (1 / (E.card : ℝ)) * ∑ p ∈ E, ‖factorSum p (pertCap m p + 1) d‖ ^ 2
          ≤ (((E.filter fun p => |(cres p d : ℝ)| ≤ ((16 * m : ℕ) : ℝ)).card : ℝ) /
              (E.card : ℝ)) + (4 * (m : ℝ) / ((16 * m : ℕ) : ℝ)) ^ 2 := havg
      _ ≤ 1 / 16 + (1 / 4 : ℝ) ^ 2 := add_le_add hratio h2
      _ = 1 / 8 := by norm_num
  have hprod := inj_avg_prod_factorSum_le (m := m) E hprime hNpos h2m d
  have hprod' : (1 / ((injSamples E m').card : ℝ)) *
        (∑ f ∈ injSamples E m',
          ∏ i : Fin m', ‖factorSum (f i) (pertCap m (f i) + 1) d‖ ^ 2) ≤
      (2 * (1 / 8 : ℝ)) ^ m' := by
    calc
      (1 / ((injSamples E m').card : ℝ)) *
            (∑ f ∈ injSamples E m',
              ∏ i : Fin m', ‖factorSum (f i) (pertCap m (f i) + 1) d‖ ^ 2)
          ≤ (2 * ((1 / (E.card : ℝ)) *
              ∑ p ∈ E, ‖factorSum p (pertCap m p + 1) d‖ ^ 2)) ^ m' := hprod
      _ ≤ (2 * (1 / 8 : ℝ)) ^ m' := by
            apply pow_le_pow_left₀ (by positivity) _ m'
            nlinarith [hc]
  have hpsi_sum : (∑ f ∈ injSamples E m', psi m (Finset.univ.image f) d) =
      ∑ f ∈ injSamples E m',
        ∏ i : Fin m', ‖factorSum (f i) (pertCap m (f i) + 1) d‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro f hf
    exact psi_image_eq_prod hf d
  rw [hpsi_sum]
  calc
    (1 / ((injSamples E m').card : ℝ)) *
        (∑ f ∈ injSamples E m',
          ∏ i : Fin m', ‖factorSum (f i) (pertCap m (f i) + 1) d‖ ^ 2)
        ≤ (2 * (1 / 8 : ℝ)) ^ m' := hprod'
    _ = (1 / 4 : ℝ) ^ m' := by norm_num

lemma inj_avg_psi_le_of_not_prev {Λ : ℝ} {m P m' j : ℕ} {E : Finset ℕ} {d : ℤ}
    (hm : 0 < m) (hprime : ∀ p ∈ E, p.Prime) (hNpos : 0 < E.card)
    (h2m : 2 * m' ≤ E.card) (hj : 1 ≤ j)
    (hd : d ∈ smallD Λ m P j E)
    (hnot : d ∉ smallD Λ m P (j - 1) E) :
    (1 / ((injSamples E m').card : ℝ)) *
        (∑ f ∈ injSamples E m', psi m (Finset.univ.image f) d) ≤
      (2 * (rhoSmall (j - 1) + (1 / (4 * (2 : ℝ) ^ (j - 1))) ^ 2)) ^ m' := by
  classical
  have hd' := Finset.mem_filter.mp hd
  have hF : d ∈ freqRange m (Kcut Λ P m) := hd'.1
  have hnotCond : ¬ (rhoSmall (j - 1) * (E.card : ℝ) ≤
      ((E.filter fun p => |(cres p d : ℝ)| ≤ Hsmall m (j - 1)).card : ℝ)) := by
    intro hcond
    apply hnot
    exact Finset.mem_filter.mpr ⟨hF, hcond⟩
  let H : ℕ := 16 * m * 2 ^ (j - 1)
  have hH_eq : Hsmall m (j - 1) = (H : ℝ) := rfl
  let k : ℕ := (E.filter fun p => |(cres p d : ℝ)| ≤ Hsmall m (j - 1)).card
  have hk_lt : (k : ℝ) < rhoSmall (j - 1) * (E.card : ℝ) := lt_of_not_ge hnotCond
  have hH_ge : 4 * m ≤ H := by
    dsimp [H]
    have hpow : 1 ≤ 2 ^ (j - 1) := Nat.one_le_pow _ _ (by norm_num)
    calc
      4 * m ≤ 16 * m := by omega
      _ = 16 * m * 1 := by omega
      _ ≤ 16 * m * 2 ^ (j - 1) := Nat.mul_le_mul_left _ hpow
  have hHpos : 0 < H := by omega
  have hcard : (E.filter fun p => |(cres p d : ℝ)| ≤ (H : ℝ)).card ≤ k := by
    rw [← hH_eq]
  have havg := avg_factorSum_sq_le (m := m) (H := H) (k := k) hm hH_ge hHpos hprime hNpos d hcard
  have hNposR : 0 < (E.card : ℝ) := by exact_mod_cast hNpos
  have hratio : (k : ℝ) / (E.card : ℝ) ≤ rhoSmall (j - 1) := by
    rw [div_le_iff₀ hNposR]
    exact hk_lt.le
  have hterm : (4 * (m : ℝ) / (H : ℝ)) = 1 / (4 * (2 : ℝ) ^ (j - 1)) := by
    have hHcast : (H : ℝ) = 16 * (m : ℝ) * (2 : ℝ) ^ (j - 1) := by
      dsimp [H]
      push_cast
      ring
    rw [hHcast]
    have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have h2ne : (2 : ℝ) ^ (j - 1) ≠ 0 := by positivity
    field_simp [hmne, h2ne]
    ring
  have havg_le : (1 / (E.card : ℝ)) *
        ∑ p ∈ E, ‖factorSum p (pertCap m p + 1) d‖ ^ 2 ≤
      rhoSmall (j - 1) + (1 / (4 * (2 : ℝ) ^ (j - 1))) ^ 2 := by
    calc
      (1 / (E.card : ℝ)) * ∑ p ∈ E, ‖factorSum p (pertCap m p + 1) d‖ ^ 2
          ≤ (k : ℝ) / (E.card : ℝ) + (4 * (m : ℝ) / (H : ℝ)) ^ 2 := havg
      _ = (k : ℝ) / (E.card : ℝ) + (1 / (4 * (2 : ℝ) ^ (j - 1))) ^ 2 := by rw [hterm]
      _ ≤ rhoSmall (j - 1) + (1 / (4 * (2 : ℝ) ^ (j - 1))) ^ 2 := by linarith
  have hprod := inj_avg_prod_factorSum_le (m := m) E hprime hNpos h2m d
  have hpsi_sum : (∑ f ∈ injSamples E m', psi m (Finset.univ.image f) d) =
      ∑ f ∈ injSamples E m',
        ∏ i : Fin m', ‖factorSum (f i) (pertCap m (f i) + 1) d‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro f hf
    exact psi_image_eq_prod hf d
  have hbase_nonneg : 0 ≤ (1 / (E.card : ℝ)) *
      ∑ p ∈ E, ‖factorSum p (pertCap m p + 1) d‖ ^ 2 := by
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro p hp
    exact sq_nonneg _
  have htarget_nonneg : 0 ≤ rhoSmall (j - 1) + (1 / (4 * (2 : ℝ) ^ (j - 1))) ^ 2 := by
    have hrho_pos : 0 < rhoSmall (j - 1) := by
      dsimp [rhoSmall]
      positivity
    positivity
  rw [hpsi_sum]
  calc
    (1 / ((injSamples E m').card : ℝ)) *
        (∑ f ∈ injSamples E m',
          ∏ i : Fin m', ‖factorSum (f i) (pertCap m (f i) + 1) d‖ ^ 2)
        ≤ (2 * ((1 / (E.card : ℝ)) *
            ∑ p ∈ E, ‖factorSum p (pertCap m p + 1) d‖ ^ 2)) ^ m' := hprod
    _ ≤ (2 * (rhoSmall (j - 1) + (1 / (4 * (2 : ℝ) ^ (j - 1))) ^ 2)) ^ m' := by
          apply pow_le_pow_left₀ (by positivity)
          linarith

lemma inj_avg_psi_le_of_not_smallD {C0 Λ : ℝ} {m P m' j : ℕ} {E : Finset ℕ} {d : ℤ}
    (hC0 : 1 ≤ C0) (hΛ : 10 ^ 30 * C0 ^ 2 ≤ Λ)
    (hmΛ : Λ ≤ (m : ℝ))
    (hP32 : (32 : ℝ) ≤ (P : ℝ)) (hPbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (P : ℝ))
    (hprime : ∀ p ∈ E, p.Prime) (hPle : ∀ p ∈ E, P ≤ p)
    (hNbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (E.card : ℝ))
    (h2m : 2 * m' ≤ E.card)
    (hd : d ∈ freqRange m (Kcut Λ P m))
    (hnot : d ∉ smallD Λ m P j E) :
    (1 / ((injSamples E m').card : ℝ)) *
        (∑ f ∈ injSamples E m', psi m (Finset.univ.image f) d) ≤
      (2 * (rhoSmall j + (1 / (4 * (2 : ℝ) ^ j)) ^ 2)) ^ m' := by
  classical
  have hnotCond : ¬ (rhoSmall j * (E.card : ℝ) ≤
      ((E.filter fun p => |(cres p d : ℝ)| ≤ Hsmall m j).card : ℝ)) := by
    intro hcond
    apply hnot
    exact Finset.mem_filter.mpr ⟨hd, hcond⟩
  let H : ℕ := 16 * m * 2 ^ j
  have hH_eq : Hsmall m j = (H : ℝ) := rfl
  let k : ℕ := (E.filter fun p => |(cres p d : ℝ)| ≤ Hsmall m j).card
  have hk_lt : (k : ℝ) < rhoSmall j * (E.card : ℝ) := lt_of_not_ge hnotCond
  have hH_ge : 4 * m ≤ H := by
    dsimp [H]
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
    calc
      4 * m ≤ 16 * m := by omega
      _ = 16 * m * 1 := by omega
      _ ≤ 16 * m * 2 ^ j := Nat.mul_le_mul_left _ hpow
  have hmpos : 0 < m := by
    have hΛ1 : (1 : ℝ) ≤ Λ := by nlinarith [hC0, hΛ]
    have hmR : (0 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast hmR
  have hHpos : 0 < H := by omega
  have hcard : (E.filter fun p => |(cres p d : ℝ)| ≤ (H : ℝ)).card ≤ k := by
    rw [← hH_eq]
  have hNpos : 0 < E.card := by
    have hC0pos : 0 < C0 := by linarith
    have hm2pos : 0 < (m : ℝ) ^ 2 / C0 ^ 2 := by positivity
    have hNposR : 0 < (E.card : ℝ) := lt_of_lt_of_le hm2pos hNbig
    exact_mod_cast hNposR
  have havg := avg_factorSum_sq_le (m := m) (H := H) (k := k) hmpos hH_ge hHpos hprime
    hNpos d hcard
  have hNposR : 0 < (E.card : ℝ) := by exact_mod_cast hNpos
  have hratio : (k : ℝ) / (E.card : ℝ) ≤ rhoSmall j := by
    rw [div_le_iff₀ hNposR]
    exact hk_lt.le
  have hterm : (4 * (m : ℝ) / (H : ℝ)) = 1 / (4 * (2 : ℝ) ^ j) := by
    have hHcast : (H : ℝ) = 16 * (m : ℝ) * (2 : ℝ) ^ j := by
      dsimp [H]
      push_cast
      ring
    rw [hHcast]
    have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast hmpos.ne'
    have h2ne : (2 : ℝ) ^ j ≠ 0 := by positivity
    field_simp [hmne, h2ne]
    ring
  have havg_le : (1 / (E.card : ℝ)) *
        ∑ p ∈ E, ‖factorSum p (pertCap m p + 1) d‖ ^ 2 ≤
      rhoSmall j + (1 / (4 * (2 : ℝ) ^ j)) ^ 2 := by
    calc
      (1 / (E.card : ℝ)) * ∑ p ∈ E, ‖factorSum p (pertCap m p + 1) d‖ ^ 2
          ≤ (k : ℝ) / (E.card : ℝ) + (4 * (m : ℝ) / (H : ℝ)) ^ 2 := havg
      _ = (k : ℝ) / (E.card : ℝ) + (1 / (4 * (2 : ℝ) ^ j)) ^ 2 := by rw [hterm]
      _ ≤ rhoSmall j + (1 / (4 * (2 : ℝ) ^ j)) ^ 2 := by linarith
  have hprod := inj_avg_prod_factorSum_le (m := m) E hprime hNpos h2m d
  have hpsi_sum : (∑ f ∈ injSamples E m', psi m (Finset.univ.image f) d) =
      ∑ f ∈ injSamples E m',
        ∏ i : Fin m', ‖factorSum (f i) (pertCap m (f i) + 1) d‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro f hf
    exact psi_image_eq_prod hf d
  have hbase_nonneg : 0 ≤ (1 / (E.card : ℝ)) *
      ∑ p ∈ E, ‖factorSum p (pertCap m p + 1) d‖ ^ 2 := by
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro p hp
    exact sq_nonneg _
  have htarget_nonneg : 0 ≤ rhoSmall j + (1 / (4 * (2 : ℝ) ^ j)) ^ 2 := by
    have hrho_pos : 0 < rhoSmall j := by
      dsimp [rhoSmall]
      positivity
    positivity
  rw [hpsi_sum]
  calc
    (1 / ((injSamples E m').card : ℝ)) *
        (∑ f ∈ injSamples E m',
          ∏ i : Fin m', ‖factorSum (f i) (pertCap m (f i) + 1) d‖ ^ 2)
        ≤ (2 * ((1 / (E.card : ℝ)) *
            ∑ p ∈ E, ‖factorSum p (pertCap m p + 1) d‖ ^ 2)) ^ m' := hprod
    _ ≤ (2 * (rhoSmall j + (1 / (4 * (2 : ℝ) ^ j)) ^ 2)) ^ m' := by
          apply pow_le_pow_left₀ (by positivity)
          linarith

end

end P312III