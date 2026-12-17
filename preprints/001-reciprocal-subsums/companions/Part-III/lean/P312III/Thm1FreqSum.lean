import P312III.Thm1Large
import Mathlib.Analysis.Complex.ExponentialBounds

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

/-- Number of initial primes retained for fixed-`m` sampling. -/
def Tcard (C0 : ℝ) (m : ℕ) : ℕ := ⌈(m : ℝ) ^ 2 / C0 ^ 2⌉₊

lemma le_Tcard (C0 : ℝ) (m : ℕ) : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (Tcard C0 m : ℝ) :=
  Nat.le_ceil _

lemma Tcard_le_two_m_sq {C0 : ℝ} {m : ℕ} (hC0 : 1 ≤ C0) (hm : 1 ≤ m) :
    Tcard C0 m ≤ 2 * m ^ 2 := by
  have hC0pos : 0 < C0 ^ 2 := by positivity
  have hdiv : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (m : ℝ) ^ 2 := by
    rw [div_le_iff₀ hC0pos]
    have hC0sq : 1 ≤ C0 ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hC0 2
      simpa using this
    nlinarith [sq_nonneg (m : ℝ)]
  have hlt : (Tcard C0 m : ℝ) < ((m : ℝ) ^ 2) + 1 :=
    (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 / C0 ^ 2)).trans_le
      (by linarith)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmsq : (m : ℝ) ^ 2 + 1 ≤ 2 * (m : ℝ) ^ 2 := by nlinarith
  have hR : (Tcard C0 m : ℝ) ≤ 2 * (m : ℝ) ^ 2 := hlt.le.trans hmsq
  have hN : Tcard C0 m ≤ 2 * m ^ 2 := by
    have hcast : ((2 * m ^ 2 : ℕ) : ℝ) = 2 * (m : ℝ) ^ 2 := by push_cast; ring
    rw [← hcast] at hR
    exact_mod_cast hR
  exact hN

lemma Tcard_eq_zero {C0 : ℝ} {m : ℕ} (hm : m = 0) : Tcard C0 m = 0 := by
  subst m
  simp [Tcard]

/-- Far-prime single-factor bound at scale `j`: `(4m/H_j)^2 = 4^{-(j+2)}`. -/
def wFar (j : ℕ) : ℝ := (1 / 4 : ℝ) ^ (j + 2)

lemma four_m_div_Hsmall_sq (m j : ℕ) (hm : 0 < m) :
    (4 * (m : ℝ) / Hsmall m j) ^ 2 = wFar j := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hH : Hsmall m j = 16 * (m : ℝ) * (2 : ℝ) ^ j := by
    dsimp [Hsmall]
    push_cast
    ring
  rw [hH]
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h2ne : (2 : ℝ) ^ j ≠ 0 := hpowpos.ne'
  have hEq : 4 * (m : ℝ) / (16 * (m : ℝ) * (2 : ℝ) ^ j) = 1 / (4 * (2 : ℝ) ^ j) := by
    field_simp [hmR.ne', h2ne]
    norm_num
  rw [hEq]
  dsimp [wFar]
  have hsq : (1 / (4 * (2 : ℝ) ^ j)) ^ 2 = 1 / (16 * ((2 : ℝ) ^ j) ^ 2) := by
    field_simp
    norm_num
  rw [hsq]
  have hpow4 : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
    calc
      ((2 : ℝ) ^ j) ^ 2 = (2 : ℝ) ^ (j * 2) := by rw [pow_mul]
      _ = (2 : ℝ) ^ (2 * j) := by congr 1; ring
      _ = ((2 : ℝ) ^ 2) ^ j := by rw [pow_mul]
      _ = (4 : ℝ) ^ j := by norm_num
  rw [hpow4]
  have h4 : (1 / (4 : ℝ)) ^ (j + 2) = 1 / (16 * (4 : ℝ) ^ j) := by
    rw [pow_add]
    have h14 : (1 / 4 : ℝ) ^ j = 1 / (4 : ℝ) ^ j := by
      rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, inv_pow]
      simp
    rw [h14]
    field_simp
    norm_num
  rw [h4]

lemma half_pow_eq_exp (N : ℕ) :
    (1 / 2 : ℝ) ^ N = Real.exp (-(N : ℝ) * Real.log 2) := by
  have hpow : (2 : ℝ) ^ N = Real.exp ((N : ℝ) * Real.log 2) := by
    calc
      (2 : ℝ) ^ N = (Real.exp (Real.log 2)) ^ N := by rw [Real.exp_log (by norm_num)]
      _ = Real.exp ((N : ℝ) * Real.log 2) := by
        rw [← Real.exp_nat_mul]
  have hinv : (1 / 2 : ℝ) ^ N = ((2 : ℝ) ^ N)⁻¹ := by
    rw [one_div, inv_pow]
  rw [hinv, hpow, ← Real.exp_neg]
  congr 1
  ring

lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith

/-- Elementary `exp`-form decay for `(1/2)^{N}`. -/
lemma half_pow_le_exp {N : ℕ} :
    (1 / 2 : ℝ) ^ N ≤ Real.exp (-(1 / 2 : ℝ) * (N : ℝ)) := by
  rw [half_pow_eq_exp]
  apply Real.exp_le_exp.mpr
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith [log_two_ge_half]

lemma exp_le_exp_neg_of_le {a b : ℝ} (h : a ≤ -b) :
    Real.exp a ≤ Real.exp (-b) := Real.exp_le_exp.mpr h

/-- Number of primes of `S` within `H` of a multiple of `d`. -/
def nearCard (S : Finset ℕ) (H : ℝ) (d : ℤ) : ℕ :=
  (S.filter fun p => |(cres p d : ℝ)| ≤ H).card

lemma nearCard_eq (S : Finset ℕ) (m j : ℕ) (d : ℤ) :
    nearCard S (Hsmall m j) d =
      (S.filter fun p => |(cres p d : ℝ)| ≤ ((16 * m * 2 ^ j : ℕ) : ℝ)).card := rfl

/-- Global frequencies with at least `k1` near primes at some small scale `j ≤ j0`. -/
def Tset (Λ : ℝ) (m P j0 : ℕ) (E : Finset ℕ) : Finset ℤ :=
  (Finset.Icc 0 j0).biUnion fun j =>
    (freqRange m (Kcut Λ P m)).filter fun d =>
      k1 m Λ ≤ nearCard E (Hsmall m j) d

lemma Tset_card_le {Λ : ℝ} {m P j0 : ℕ} {E : Finset ℕ}
    (hprime : ∀ p ∈ E, p.Prime) (hP2 : 2 ≤ P) (hPle : ∀ p ∈ E, P ≤ p)
    (hU : Kcut Λ P m - 1 < P ^ k1 m Λ) :
    (Tset Λ m P j0 E).card ≤
      (j0 + 1) * (E.card ^ k1 m Λ *
        (2 * (16 * m * 2 ^ j0) + 1) ^ k1 m Λ) := by
  classical
  let U : ℕ := Kcut Λ P m - 1
  let G : ℕ → Finset ℤ := fun j =>
    (Finset.Icc (0 : ℤ) (U : ℤ)).filter fun d =>
      k1 m Λ ≤ nearCard E (Hsmall m j) d
  let H : ℕ → Finset ℤ := fun j =>
    (freqRange m (Kcut Λ P m)).filter fun d =>
      k1 m Λ ≤ nearCard E (Hsmall m j) d
  have hsub : Tset Λ m P j0 E ⊆ (Finset.Icc 0 j0).biUnion G := by
    intro d hd
    have hd' := Finset.mem_biUnion.mp hd
    obtain ⟨j, hjmem, hdj⟩ := hd'
    have hdH := Finset.mem_filter.mp hdj
    refine Finset.mem_biUnion.mpr ⟨j, hjmem, ?_⟩
    have hdRange := Finset.mem_Icc.mp hdH.1
    rw [Finset.mem_filter]
    refine ⟨?_, hdH.2⟩
    rw [Finset.mem_Icc]
    constructor
    · linarith [hdRange.1]
    · have hle : d ≤ ((Kcut Λ P m : ℤ) - 1) := hdRange.2
      have hcast : d ≤ ((U : ℕ) : ℤ) := by
        dsimp [U]
        by_cases hK : Kcut Λ P m = 0
        · omega
        · have hpos : 0 < Kcut Λ P m := Nat.pos_of_ne_zero hK
          have heq : ((Kcut Λ P m : ℕ) : ℤ) - 1 = ((Kcut Λ P m - 1 : ℕ) : ℤ) := by
            omega
          omega
      exact hcast
  have hGcard : ∀ j ∈ Finset.Icc 0 j0, (G j).card ≤
      E.card ^ k1 m Λ * (2 * (16 * m * 2 ^ j0) + 1) ^ k1 m Λ := by
    intro j hj
    have hjle : j ≤ j0 := (Finset.mem_Icc.mp hj).2
    have hcount := large_freq_count_le (S := E) (P := P) (U := U)
      (H := 16 * m * 2 ^ j) (k := k1 m Λ) hprime hP2 hPle hU
    have hseteq : G j = (Finset.Icc (0 : ℤ) (U : ℤ)).filter fun d =>
        k1 m Λ ≤ (E.filter fun p => |(cres p d : ℝ)| ≤
          ((16 * m * 2 ^ j : ℕ) : ℝ)).card := rfl
    rw [hseteq]
    refine hcount.trans ?_
    have hHle : (2 * (16 * m * 2 ^ j) + 1) ≤ (2 * (16 * m * 2 ^ j0) + 1) := by
      have hpow : 2 ^ j ≤ 2 ^ j0 := Nat.pow_le_pow_right (by norm_num) hjle
      have : 16 * m * 2 ^ j ≤ 16 * m * 2 ^ j0 := Nat.mul_le_mul_left _ hpow
      omega
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hHle _)
  calc
    (Tset Λ m P j0 E).card ≤ ((Finset.Icc 0 j0).biUnion G).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.Icc 0 j0, (G j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.Icc 0 j0,
          E.card ^ k1 m Λ * (2 * (16 * m * 2 ^ j0) + 1) ^ k1 m Λ :=
        Finset.sum_le_sum hGcard
    _ = (j0 + 1) * (E.card ^ k1 m Λ *
          (2 * (16 * m * 2 ^ j0) + 1) ^ k1 m Λ) := by
        rw [Finset.sum_const, Nat.card_Icc]
        simp [nsmul_eq_mul, show j0 + 1 - 0 = j0 + 1 by omega]

/-- Finite geometric sum bound on an interval when `0 ≤ r ≤ 1/2`. -/
lemma one_minus_mul_sum_Icc_pow {r : ℝ} (a b : ℕ) (hab : a ≤ b) :
    (1 - r) * (∑ j ∈ Finset.Icc a b, r ^ j) = r ^ a - r ^ (b + 1) := by
  induction b, hab using Nat.le_induction with
  | base =>
      rw [Finset.Icc_self, Finset.sum_singleton, pow_succ]
      ring
  | succ b hab ih =>
      rw [Finset.sum_Icc_succ_top (by omega : a ≤ b + 1),
        mul_add, ih]
      have : r ^ (b + 1 + 1) = r ^ (b + 1) * r := by rw [pow_succ]
      rw [this]
      ring

lemma sum_Icc_pow_le_two_mul {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) {a b : ℕ}
    (hab : a ≤ b) :
    (∑ j ∈ Finset.Icc a b, r ^ j) ≤ 2 * r ^ a := by
  have h1 : 1 - r ≥ 1 / 2 := by linarith
  have hmul := one_minus_mul_sum_Icc_pow (r := r) a b hab
  have hnonneg : 0 ≤ ∑ j ∈ Finset.Icc a b, r ^ j :=
    Finset.sum_nonneg (fun j hj => pow_nonneg hr0 j)
  have hle : (1 / 2) * (∑ j ∈ Finset.Icc a b, r ^ j) ≤ r ^ a - r ^ (b + 1) := by
    rw [← hmul]
    nlinarith [hnonneg]
  have hrp : 0 ≤ r ^ (b + 1) := pow_nonneg hr0 _
  have hra : 0 ≤ r ^ a := pow_nonneg hr0 a
  nlinarith

lemma sum_Icc_pow_le_two_mul' {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) {a b : ℕ}
    (hab : ¬ a ≤ b) :
    (∑ j ∈ Finset.Icc a b, r ^ j) ≤ 2 * r ^ a := by
  rw [Finset.Icc_eq_empty (by omega : ¬ a ≤ b)]
  simp [pow_nonneg hr0 a]

/-- `k1 m Λ ≤ 6 m/Λ` once `m ≥ Λ`. -/
lemma k1_le_six_u {Λ : ℝ} {m : ℕ} (hΛ : 0 < Λ) (hmΛ : Λ ≤ (m : ℝ)) :
    (k1 m Λ : ℝ) ≤ 6 * ((m : ℝ) / Λ) := by
  have hu1 : 1 ≤ (m : ℝ) / Λ := by
    rw [le_div_iff₀ hΛ]; simpa using hmΛ
  have hceil : (k1 m Λ : ℝ) < 5 * ((m : ℝ) / Λ) + 1 := by
    dsimp [k1]
    exact Nat.ceil_lt_add_one (by positivity)
  linarith

lemma one_le_k1 {Λ : ℝ} {m : ℕ} (hΛ : 0 < Λ) (hmΛ : Λ ≤ (m : ℝ)) : 1 ≤ k1 m Λ := by
  have hu1 : 1 ≤ (m : ℝ) / Λ := by
    rw [le_div_iff₀ hΛ]; simpa using hmΛ
  have hpos : 0 < 5 * ((m : ℝ) / Λ) := by positivity
  have : 0 < k1 m Λ := by
    dsimp [k1]
    exact Nat.ceil_pos.mpr hpos
  omega

lemma nearCard_mono (S : Finset ℕ) {m j j' : ℕ} (hjj : j ≤ j') (d : ℤ) :
    nearCard S (Hsmall m j) d ≤ nearCard S (Hsmall m j') d := by
  unfold nearCard
  apply Finset.card_le_card
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨hp'.1, ?_⟩
  have hpow : (2 : ℕ) ^ j ≤ 2 ^ j' := Nat.pow_le_pow_right (by norm_num) hjj
  have hHle : Hsmall m j ≤ Hsmall m j' := by
    dsimp [Hsmall]
    exact_mod_cast Nat.mul_le_mul_left (16 * m) hpow
  exact hp'.2.trans hHle

lemma nearCard_subset {S E : Finset ℕ} (hsub : S ⊆ E) (H : ℝ) (d : ℤ) :
    nearCard S H d ≤ nearCard E H d := by
  unfold nearCard
  apply Finset.card_le_card
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hsub hp'.1, hp'.2⟩

lemma psi_far_bound {m k1 j : ℕ} {S : Finset ℕ} {d : ℤ}
    (hm : 0 < m) (hprime : ∀ p ∈ S, p.Prime)
    (hk1 : 1 ≤ k1) (hkS : k1 ≤ S.card)
    (hcard : nearCard S (Hsmall m j) d < k1) :
    psi m S d ≤ (wFar j) ^ (S.card - k1 + 1) := by
  have hcardle : (S.filter fun p => |(cres p d : ℝ)| ≤
      ((16 * m * 2 ^ j : ℕ) : ℝ)).card ≤ k1 - 1 := by
    have hlt : nearCard S (Hsmall m j) d < k1 := hcard
    change (S.filter fun p => |(cres p d : ℝ)| ≤
      ((16 * m * 2 ^ j : ℕ) : ℝ)).card < k1 at hlt
    omega
  have hHpos : (0 : ℕ) < 16 * m * 2 ^ j := by positivity
  have hmpos : 4 * m ≤ 16 * m * 2 ^ j := by
    have hp : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  have hHposR : (0 : ℝ) < ((16 * m * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast hHpos
  have hle := psi_le_of_near_count (m := m) (H := 16 * m * 2 ^ j) (k := k1 - 1)
    hm hmpos hHpos hprime d (by omega) hcardle
  have hbase : (4 * (m : ℝ) / ((16 * m * 2 ^ j : ℕ) : ℝ)) ^ 2 = wFar j := by
    have := four_m_div_Hsmall_sq m j hm
    simpa [Hsmall] using this
  rw [hbase] at hle
  have hexp : S.card - (k1 - 1) = S.card - k1 + 1 := by omega
  rwa [hexp] at hle

lemma sum_psi_le_card_mul {S : Finset ℕ} {F : Finset ℤ} {m : ℕ} {W : ℝ}
    (hbound : ∀ d ∈ F, psi m S d ≤ W) :
    (∑ d ∈ F, psi m S d) ≤ (F.card : ℝ) * W := by
  calc
    (∑ d ∈ F, psi m S d) ≤ ∑ _d ∈ F, W := Finset.sum_le_sum hbound
    _ = (F.card : ℝ) * W := by simp

/-- Frequencies outside both the small-scale eligible set and the global k1-set. -/
def Rset (Λ : ℝ) (m P j0 : ℕ) (E0 : Finset ℕ) : Finset ℤ :=
  (freqRange m (Kcut Λ P m)).filter fun d =>
    d ∉ smallD Λ m P j0 E0 ∧ d ∉ Tset Λ m P j0 E0

lemma Rset_subset_freqRange (Λ : ℝ) (m P j0 : ℕ) (E0 : Finset ℕ) :
    Rset Λ m P j0 E0 ⊆ freqRange m (Kcut Λ P m) := Finset.filter_subset _ _

lemma Rset_not_Tset {Λ : ℝ} {m P j0 : ℕ} {E0 : Finset ℕ} {d : ℤ}
    (hd : d ∈ Rset Λ m P j0 E0) : d ∉ Tset Λ m P j0 E0 :=
  (Finset.mem_filter.mp hd).2.2

lemma Tset_not_near {Λ : ℝ} {m P j0 : ℕ} {E0 : Finset ℕ} {d : ℤ} {j : ℕ}
    (hdFreq : d ∈ freqRange m (Kcut Λ P m))
    (hd : d ∉ Tset Λ m P j0 E0) (hj : j ≤ j0) :
    nearCard E0 (Hsmall m j) d < k1 m Λ := by
  by_contra h
  have hle : k1 m Λ ≤ nearCard E0 (Hsmall m j) d := by omega
  apply hd
  refine Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩
  · rw [Finset.mem_Icc]; omega
  · rw [Finset.mem_filter]
    exact ⟨hdFreq, hle⟩

lemma R_sum_le {Λ : ℝ} {m P J j0 : ℕ} {E0 S : Finset ℕ}
    (hm : 0 < m) (hP2 : 2 ≤ P)
    (hprimeE : ∀ p ∈ E0, p.Prime) (hPleE : ∀ p ∈ E0, P ≤ p)
    (hsub : S ⊆ E0) (hUsmall : 1 ≤ Usmall Λ P m)
    (hU : Kcut Λ P m - 1 < P ^ k1 m Λ)
    (hk1pos : 1 ≤ k1 m Λ) (hk1S : k1 m Λ ≤ S.card)
    (hJ : J = Jcut P) (hj0J : j0 ≤ J) :
    (∑ d ∈ Rset Λ m P j0 E0, psi m S d) ≤
      (∑ j ∈ Finset.Icc (j0 + 1) J,
        ((S.card : ℝ) ^ (k1 m Λ)) *
          (((2 * (16 * m * 2 ^ j) + 1 : ℕ) : ℝ) ^ (k1 m Λ)) *
          (wFar (j - 1)) ^ (S.card - k1 m Λ + 1))
      + ((Kcut Λ P m : ℝ) + 1) * (wFar J) ^ (S.card - k1 m Λ + 1) := by
  classical
  let R := Rset Λ m P j0 E0
  let k := k1 m Λ
  let L := S.card - k + 1
  let Φ : ℕ → ℤ → Prop := fun j d => k1 m Λ ≤ nearCard S (Hsmall m j) d
  let F : ℕ → Finset ℤ := fun j => R.filter fun d => Φ j d
  let B : ℕ → ℝ := fun j =>
    ((S.card : ℝ) ^ k) * (((2 * (16 * m * 2 ^ j) + 1 : ℕ) : ℝ) ^ k) *
      (wFar (j - 1)) ^ L
  have hprimeS : ∀ p ∈ S, p.Prime := fun p hp => hprimeE p (hsub hp)
  have hPleS : ∀ p ∈ S, P ≤ p := fun p hp => hPleE p (hsub hp)
  have hΦmono : ∀ j d, Φ j d → Φ (j + 1) d := by
    intro j d hd
    dsimp [Φ] at hd ⊢
    exact hd.trans (nearCard_mono S (Nat.le_succ j) d)
  have hFmono : ∀ j, F j ⊆ F (j + 1) := by
    intro j d hd
    have hd' := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨hd'.1, hΦmono j d hd'.2⟩
  have hFstart : F j0 = ∅ := by
    ext d
    simp only [Finset.notMem_empty, iff_false]
    intro hd
    have hd' := Finset.mem_filter.mp hd
    have hmemR := hd'.1
    have hRfreq : d ∈ freqRange m (Kcut Λ P m) :=
      Rset_subset_freqRange Λ m P j0 E0 hmemR
    have hnotT : d ∉ Tset Λ m P j0 E0 := Rset_not_Tset hmemR
    have hltE : nearCard E0 (Hsmall m j0) d < k1 m Λ :=
      Tset_not_near hRfreq hnotT (le_refl j0)
    have hleS : nearCard S (Hsmall m j0) d ≤ nearCard E0 (Hsmall m j0) d :=
      nearCard_subset hsub _ d
    dsimp [Φ] at hd'
    have : k1 m Λ ≤ nearCard E0 (Hsmall m j0) d := hd'.2.trans hleS
    omega
  -- layer bounds
  have hlayer_card : ∀ j, j0 < j →
      (F j \ F (j - 1)).card ≤ S.card ^ k * (2 * (16 * m * 2 ^ j) + 1) ^ k := by
    intro j hj
    have hsub_layer : F j \ F (j - 1) ⊆
        (Finset.Icc (0 : ℤ) ((Kcut Λ P m - 1 : ℕ) : ℤ)).filter fun d =>
          k ≤ (S.filter fun p => |(cres p d : ℝ)| ≤
            ((16 * m * 2 ^ j : ℕ) : ℝ)).card := by
      intro d hd
      have hdS := Finset.mem_sdiff.mp hd
      have hdF := Finset.mem_filter.mp hdS.1
      have hmemR : d ∈ R := hdF.1
      have hfreq : d ∈ freqRange m (Kcut Λ P m) :=
        Rset_subset_freqRange Λ m P j0 E0 hmemR
      have hrange := Finset.mem_Icc.mp hfreq
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_Icc]
        constructor
        · linarith [hrange.1]
        · have hle : d ≤ ((Kcut Λ P m : ℤ) - 1) := hrange.2
          by_cases hK : Kcut Λ P m = 0
          · omega
          · have hpos : 0 < Kcut Λ P m := Nat.pos_of_ne_zero hK
            have heq : ((Kcut Λ P m : ℕ) : ℤ) - 1 =
                ((Kcut Λ P m - 1 : ℕ) : ℤ) := by omega
            omega
      · exact hdF.2
    have hcount := large_freq_count_le (S := S) (P := P) (U := Kcut Λ P m - 1)
      (H := 16 * m * 2 ^ j) (k := k) hprimeS hP2 hPleS hU
    exact (Finset.card_le_card hsub_layer).trans hcount
  have hlayer_psi : ∀ j d, j0 < j → d ∈ F j \ F (j - 1) →
      psi m S d ≤ (wFar (j - 1)) ^ L := by
    intro j d hj hd
    have hdS := Finset.mem_sdiff.mp hd
    have hdFj := Finset.mem_filter.mp hdS.1
    have hnotprev : ¬ Φ (j - 1) d := by
      intro hprev
      have : d ∈ F (j - 1) := Finset.mem_filter.mpr ⟨hdFj.1, hprev⟩
      exact hdS.2 this
    have hcard : nearCard S (Hsmall m (j - 1)) d < k1 m Λ := by
      dsimp [Φ] at hnotprev
      omega
    simpa [L] using psi_far_bound hm hprimeS hk1pos hk1S hcard
  have hlayer_bound : ∀ j, j0 < j →
      (∑ d ∈ F j \ F (j - 1), psi m S d) ≤ B j := by
    intro j hj
    have hsum := sum_psi_le_card_mul (S := S) (F := F j \ F (j - 1)) (m := m)
      (W := (wFar (j - 1)) ^ L) (fun d hd => hlayer_psi j d hj hd)
    have hcardR : ((F j \ F (j - 1)).card : ℝ) ≤
        (S.card ^ k * (2 * (16 * m * 2 ^ j) + 1) ^ k : ℕ) := by
      exact_mod_cast hlayer_card j hj
    have hWnonneg : 0 ≤ (wFar (j - 1)) ^ L := by
      dsimp [wFar]
      positivity
    calc
      (∑ d ∈ F j \ F (j - 1), psi m S d)
          ≤ ((F j \ F (j - 1)).card : ℝ) * (wFar (j - 1)) ^ L := hsum
      _ ≤ (S.card ^ k * (2 * (16 * m * 2 ^ j) + 1) ^ k : ℕ) *
            (wFar (j - 1)) ^ L := by
          exact mul_le_mul_of_nonneg_right hcardR hWnonneg
      _ = B j := by
          dsimp [B]
          push_cast
          ring
  -- induction over j from j0
  have hmain : ∀ j, j0 ≤ j →
      (∑ d ∈ F j, psi m S d) ≤ ∑ t ∈ Finset.Icc (j0 + 1) j, B t := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
        rw [hFstart, Finset.sum_empty]
        rw [Finset.Icc_eq_empty (by omega)]
        simp
    | succ j hj ih =>
        let Fprev := F j
        let Fnext := F (j + 1)
        have hsubF : Fprev ⊆ Fnext := hFmono j
        have hsplit := Finset.sum_filter_add_sum_filter_not Fnext
          (fun d => d ∈ Fprev) (fun d => psi m S d)
        have hfilter_eq : Fnext.filter (fun d => d ∈ Fprev) = Fprev := by
          ext d
          simp only [Finset.mem_filter]
          constructor
          · intro h; exact h.2
          · intro hd; exact ⟨hsubF hd, hd⟩
        have hnot_filter : Fnext.filter (fun d => ¬ d ∈ Fprev) = Fnext \ Fprev := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_sdiff]
        have hsum_split : (∑ d ∈ Fnext, psi m S d) =
            (∑ d ∈ Fprev, psi m S d) +
            (∑ d ∈ Fnext \ Fprev, psi m S d) := by
          rw [← hsplit, hfilter_eq, hnot_filter]
        have hlayer : (∑ d ∈ Fnext \ Fprev, psi m S d) ≤ B (j + 1) := by
          have := hlayer_bound (j + 1) (by omega)
          simpa [Fnext, Fprev, show j + 1 - 1 = j by omega] using this
        rw [hsum_split]
        calc
          (∑ d ∈ Fprev, psi m S d) + (∑ d ∈ Fnext \ Fprev, psi m S d)
              ≤ (∑ t ∈ Finset.Icc (j0 + 1) j, B t) + B (j + 1) :=
                add_le_add ih hlayer
          _ = ∑ t ∈ Finset.Icc (j0 + 1) (j + 1), B t := by
                rw [Finset.sum_Icc_succ_top (by omega : j0 + 1 ≤ j + 1)]
  -- split R into F J and NoSucc
  let NoSucc := R.filter fun d => ¬ Φ J d
  have hsplitR := Finset.sum_filter_add_sum_filter_not R (fun d => Φ J d)
    (fun d => psi m S d)
  have hNoSucc_bound : (∑ d ∈ NoSucc, psi m S d) ≤
      ((Kcut Λ P m : ℝ) + 1) * (wFar J) ^ L := by
    have hpsi : ∀ d ∈ NoSucc, psi m S d ≤ (wFar J) ^ L := by
      intro d hd
      have hd' := Finset.mem_filter.mp hd
      have hnotΦ : ¬ Φ J d := hd'.2
      have hcard : nearCard S (Hsmall m J) d < k1 m Λ := by
        dsimp [Φ] at hnotΦ; omega
      simpa [L] using psi_far_bound hm hprimeS hk1pos hk1S hcard
    have hsum := sum_psi_le_card_mul (S := S) (F := NoSucc) (m := m)
      (W := (wFar J) ^ L) hpsi
    have hcard_le : (NoSucc.card : ℝ) ≤ (Kcut Λ P m : ℝ) + 1 := by
      have hsubNo : NoSucc ⊆ Finset.Icc (0 : ℤ) (Kcut Λ P m : ℤ) := by
        intro d hd
        have hdR : d ∈ R := (Finset.mem_filter.mp hd).1
        have hfreq := Rset_subset_freqRange Λ m P j0 E0 hdR
        have hr := Finset.mem_Icc.mp hfreq
        rw [Finset.mem_Icc]
        constructor
        · linarith [hr.1]
        · have hlt : d ≤ ((Kcut Λ P m : ℤ) - 1) := hr.2
          omega
      have hcardNat : NoSucc.card ≤ (Finset.Icc (0 : ℤ) (Kcut Λ P m : ℤ)).card :=
        Finset.card_le_card hsubNo
      have hIccCard : (Finset.Icc (0 : ℤ) (Kcut Λ P m : ℤ)).card =
          Kcut Λ P m + 1 := by
        rw [Int.card_Icc]
        norm_num
      rw [hIccCard] at hcardNat
      exact_mod_cast hcardNat
    have hWnonneg : 0 ≤ (wFar J) ^ L := by dsimp [wFar]; positivity
    calc
      (∑ d ∈ NoSucc, psi m S d) ≤ (NoSucc.card : ℝ) * (wFar J) ^ L := hsum
      _ ≤ ((Kcut Λ P m : ℝ) + 1) * (wFar J) ^ L :=
            mul_le_mul_of_nonneg_right hcard_le hWnonneg
  have hFJ := hmain J hj0J
  have hsplit_eq : (∑ d ∈ R, psi m S d) =
      (∑ d ∈ F J, psi m S d) + (∑ d ∈ NoSucc, psi m S d) := by
    have h := (Finset.sum_filter_add_sum_filter_not R (fun d => Φ J d)
      (fun d => psi m S d)).symm
    simpa [F, NoSucc] using h
  rw [hsplit_eq]
  have hFJbound : (∑ d ∈ F J, psi m S d) ≤
      ∑ j ∈ Finset.Icc (j0 + 1) J,
        ((S.card : ℝ) ^ k) * (((2 * (16 * m * 2 ^ j) + 1 : ℕ) : ℝ) ^ k) *
          (wFar (j - 1)) ^ L := by
    simpa [B, k, L] using hFJ
  exact add_le_add hFJbound hNoSucc_bound

lemma two_pow_le_exp (N : ℕ) : (2 : ℝ) ^ N ≤ Real.exp (N : ℝ) := by
  rw [show (2 : ℝ) = Real.exp (Real.log 2) by rw [Real.exp_log (by norm_num)]]
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h; exact h
  nlinarith

lemma P_le_two_pow_100_J {P J : ℕ} (hP : 2 ≤ P) (hJ : J = Jcut P) :
    (P : ℝ) ≤ (2 : ℝ) ^ (100 * (J + 1)) := by
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have h := P_rpow_le_four_two_pow_J (P := P) hP
  rw [← hJ] at h
  have h4 : 4 * ((2 : ℝ) ^ J) ^ 2 = (2 : ℝ) ^ (2 * J + 2) := by
    have hsq : ((2 : ℝ) ^ J) ^ 2 = (2 : ℝ) ^ (2 * J) := by
      rw [← pow_mul]
      congr 1
      ring
    rw [hsq]
    have hfour : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [hfour, ← pow_add]
    congr 1
    ring
  rw [h4] at h
  have h50 := Real.rpow_le_rpow (Real.rpow_nonneg hPpos.le _) h
    (by norm_num : (0 : ℝ) ≤ 50)
  have hleft : ((P : ℝ) ^ ((1 : ℝ) / 50)) ^ (50 : ℝ) = (P : ℝ) := by
    rw [← Real.rpow_mul hPpos.le]
    norm_num
  have hright : ((2 : ℝ) ^ (2 * J + 2)) ^ (50 : ℝ) =
      (2 : ℝ) ^ (100 * (J + 1)) := by
    have h50cast : (50 : ℝ) = ((50 : ℕ) : ℝ) := by norm_num
    have hexp : (2 * J + 2) * 50 = 100 * (J + 1) := by ring
    calc
      ((2 : ℝ) ^ (2 * J + 2)) ^ (50 : ℝ)
          = ((2 : ℝ) ^ (2 * J + 2)) ^ (50 : ℕ) := by rw [h50cast, Real.rpow_natCast]
      _ = (2 : ℝ) ^ ((2 * J + 2) * 50) := by rw [pow_mul]
      _ = (2 : ℝ) ^ (100 * (J + 1)) := by rw [hexp]
  rw [hleft, hright] at h50
  exact h50

lemma layer_term_le_exp {Λ : ℝ} {m j : ℕ} {S : Finset ℕ}
    (hΛ : 0 < Λ) (hΛbig : 8000 ≤ Λ) (hmΛ : Λ ≤ (m : ℝ)) (hm : 0 < m)
    (hj0 : j0 m < j)
    (hScard : (S.card : ℝ) ≤ (m : ℝ))
    (hL : (m : ℝ) ≤ 2 * ((S.card - k1 m Λ + 1 : ℕ) : ℝ)) :
    ((S.card : ℝ) ^ (k1 m Λ)) *
      (((2 * (16 * m * 2 ^ j) + 1 : ℕ) : ℝ) ^ (k1 m Λ)) *
      (wFar (j - 1)) ^ (S.card - k1 m Λ + 1)
      ≤ Real.exp (-(1 / 3 : ℝ) * (m : ℝ) * (j : ℝ)) := by
  let k : ℕ := k1 m Λ
  let L : ℕ := S.card - k + 1
  have hj1 : 1 ≤ j := by
    have hj0nonneg : 0 ≤ j0 m := Nat.zero_le _
    omega
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk_le : (k : ℝ) ≤ 6 * ((m : ℝ) / Λ) := k1_le_six_u hΛ hmΛ
  have hmpow : (m : ℝ) < (2 : ℝ) ^ (100 * j) := by
    have h := m_lt_two_pow_of_j0_lt hm hj0
    simpa using h
  have hSc_lt : ((S.card : ℕ) : ℝ) < (2 : ℝ) ^ (100 * j) :=
    lt_of_le_of_lt hScard hmpow
  have hSc_pow : ((S.card : ℝ) ^ k) ≤ (2 : ℝ) ^ (100 * j * k) := by
    have hnonneg : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have h1 : ((S.card : ℝ) ^ k) ≤ ((2 : ℝ) ^ (100 * j)) ^ k :=
      pow_le_pow_left₀ hnonneg hSc_lt.le k
    calc
      ((S.card : ℝ) ^ k) ≤ ((2 : ℝ) ^ (100 * j)) ^ k := h1
      _ = (2 : ℝ) ^ ((100 * j) * k) := by rw [← pow_mul]
  -- bound the second count factor
  have hNle : 2 * (16 * m * 2 ^ j) + 1 ≤ 64 * m * 2 ^ j := by
    have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have hprod : 1 ≤ m * 2 ^ j := Nat.mul_pos hm (by omega)
    nlinarith
  have hHle_real : (((2 * (16 * m * 2 ^ j) + 1 : ℕ) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (107 * j) := by
    have hcast : (((2 * (16 * m * 2 ^ j) + 1 : ℕ) : ℕ) : ℝ) ≤
        64 * (m : ℝ) * (2 : ℝ) ^ j := by
      have h := hNle
      have hR : ((2 * (16 * m * 2 ^ j) + 1 : ℕ) : ℝ) ≤
          ((64 * m * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast h
      calc
        (((2 * (16 * m * 2 ^ j) + 1 : ℕ) : ℕ) : ℝ)
            ≤ ((64 * m * 2 ^ j : ℕ) : ℝ) := by simpa using hR
        _ = 64 * (m : ℝ) * (2 : ℝ) ^ j := by push_cast; ring
    have h64 : (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
    calc
      (((2 * (16 * m * 2 ^ j) + 1 : ℕ) : ℕ) : ℝ)
          ≤ 64 * (m : ℝ) * (2 : ℝ) ^ j := hcast
      _ ≤ 64 * ((2 : ℝ) ^ (100 * j)) * (2 : ℝ) ^ j := by
            have hpowpos : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
            apply mul_le_mul_of_nonneg_right _ hpowpos
            apply mul_le_mul_of_nonneg_left hmpow.le (by norm_num)
      _ = (2 : ℝ) ^ 6 * (2 : ℝ) ^ (100 * j) * (2 : ℝ) ^ j := by rw [h64]
      _ = ((2 : ℝ) ^ 6 * (2 : ℝ) ^ (100 * j)) * (2 : ℝ) ^ j := by ring
      _ = (2 : ℝ) ^ (6 + 100 * j) * (2 : ℝ) ^ j := by rw [← pow_add]
      _ = (2 : ℝ) ^ (6 + 100 * j + j) := by rw [← pow_add]
      _ ≤ (2 : ℝ) ^ (107 * j) := by
            apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
            omega
  have hH_pow : ((((2 * (16 * m * 2 ^ j) + 1 : ℕ) : ℝ)) ^ k) ≤
      (2 : ℝ) ^ (107 * j * k) := by
    have hnonneg : (0 : ℝ) ≤ ((2 * (16 * m * 2 ^ j) + 1 : ℕ) : ℝ) := by positivity
    calc
      ((((2 * (16 * m * 2 ^ j) + 1 : ℕ) : ℝ)) ^ k)
          ≤ ((2 : ℝ) ^ (107 * j)) ^ k := pow_le_pow_left₀ hnonneg hHle_real k
      _ = (2 : ℝ) ^ ((107 * j) * k) := by rw [← pow_mul]
  have hcount_le : ((S.card : ℝ) ^ k) *
      ((((2 * (16 * m * 2 ^ j) + 1 : ℕ) : ℝ)) ^ k) ≤
      (2 : ℝ) ^ (207 * j * k) := by
    have hnonneg1 : 0 ≤ (2 : ℝ) ^ (100 * j * k) := by positivity
    have hnonneg2 : 0 ≤ ((((2 * (16 * m * 2 ^ j) + 1 : ℕ) : ℝ)) ^ k) := by positivity
    have hprod := mul_le_mul hSc_pow hH_pow hnonneg2 (by positivity)
    have heqexp : 100 * j * k + 107 * j * k = 207 * j * k := by ring
    calc
      ((S.card : ℝ) ^ k) * ((((2 * (16 * m * 2 ^ j) + 1 : ℕ) : ℝ)) ^ k)
          ≤ (2 : ℝ) ^ (100 * j * k) * (2 : ℝ) ^ (107 * j * k) := hprod
      _ = (2 : ℝ) ^ (100 * j * k + 107 * j * k) := by rw [← pow_add]
      _ = (2 : ℝ) ^ (207 * j * k) := by rw [heqexp]
  have hcount_exp : (2 : ℝ) ^ (207 * j * k) ≤ Real.exp (207 * (j : ℝ) * (k : ℝ)) := by
    have h1 := two_pow_le_exp (207 * j * k)
    have h2 : ((207 * j * k : ℕ) : ℝ) = 207 * (j : ℝ) * (k : ℝ) := by push_cast; ring
    simpa [h2] using h1
  have hcount_final : ((S.card : ℝ) ^ k) *
      ((((2 * (16 * m * 2 ^ j) + 1 : ℕ) : ℝ)) ^ k) ≤
      Real.exp (1242 * (m : ℝ) / Λ * (j : ℝ)) := by
    have hkR : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hjR : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    have hle : 207 * (j : ℝ) * (k : ℝ) ≤ 1242 * (m : ℝ) / Λ * (j : ℝ) := by
      have := mul_le_mul_of_nonneg_left hk_le (by positivity : 0 ≤ 207 * (j : ℝ))
      have heq : 207 * (j : ℝ) * (6 * ((m : ℝ) / Λ)) = 1242 * (m : ℝ) / Λ * (j : ℝ) := by ring
      linarith
    exact (hcount_le.trans hcount_exp).trans (Real.exp_le_exp.mpr hle)
  -- decay factor
  have hw_eq : wFar (j - 1) = (1 / 2 : ℝ) ^ (2 * (j + 1)) := by
    dsimp [wFar]
    have hJ : j - 1 + 2 = j + 1 := by omega
    rw [hJ, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  have hdecay : (wFar (j - 1)) ^ L ≤ Real.exp (-(j : ℝ) * (m : ℝ) / 2) := by
    rw [hw_eq]
    have hpow : ((1 / 2 : ℝ) ^ (2 * (j + 1))) ^ L =
        (1 / 2 : ℝ) ^ (2 * (j + 1) * L) := by rw [← pow_mul]
    rw [hpow]
    have hhalf := half_pow_le_exp (N := 2 * (j + 1) * L)
    have heq : ((1 / 2 : ℝ) ^ (2 * (j + 1) * L)) ≤
        Real.exp (-(1 / 2 : ℝ) * ((2 * (j + 1) * L : ℕ) : ℝ)) := hhalf
    refine heq.trans (Real.exp_le_exp.mpr ?_)
    have hLreal : (m : ℝ) ≤ 2 * (L : ℝ) := by simpa [L, k] using hL
    have hjR : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hLpos : (m : ℝ) / 2 ≤ (L : ℝ) := by linarith
    have h1 : (j : ℝ) * ((L : ℝ)) ≥ (j : ℝ) * ((m : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hLpos hjR
    have h2 : (j : ℝ) * ((m : ℝ) / 2) = (j : ℝ) * (m : ℝ) / 2 := by ring
    have hcastL : ((2 * (j + 1) * L : ℕ) : ℝ) = 2 * ((j : ℝ) + 1) * (L : ℝ) := by
      push_cast; ring
    rw [hcastL]
    -- need -(1/2)*(2*(j+1)*L) ≤ - j*m/2
    have : -(1 / 2 : ℝ) * (2 * ((j : ℝ) + 1) * (L : ℝ)) =
        -((j : ℝ) + 1) * (L : ℝ) := by ring
    rw [this]
    have hLnonneg : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
    have hjR2 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    have h3 : ((j : ℝ) + 1) * (L : ℝ) ≥ (j : ℝ) * (L : ℝ) := by nlinarith
    nlinarith
  have hcombine : ((S.card : ℝ) ^ k) *
      ((((2 * (16 * m * 2 ^ j) + 1 : ℕ) : ℝ)) ^ k) * (wFar (j - 1)) ^ L ≤
      Real.exp (1242 * (m : ℝ) / Λ * (j : ℝ)) *
        Real.exp (-(j : ℝ) * (m : ℝ) / 2) := by
    have hdec : 0 ≤ (wFar (j - 1)) ^ L := by dsimp [wFar]; positivity
    exact mul_le_mul hcount_final hdecay hdec (by positivity)
  refine hcombine.trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hΛinv : 1242 / Λ ≤ 1 / 6 := by
    rw [div_le_div_iff₀ hΛ (by norm_num)]
    nlinarith [hΛbig]
  have hneg : (m : ℝ) * (j : ℝ) * (1242 / Λ) ≤ (m : ℝ) * (j : ℝ) * (1 / 6) := by
    have hmR : 0 ≤ (m : ℝ) := by positivity
    have hjR : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    exact mul_le_mul_of_nonneg_left hΛinv (by positivity)
  have heq1 : 1242 * (m : ℝ) / Λ * (j : ℝ) = (m : ℝ) * (j : ℝ) * (1242 / Λ) := by
    field_simp [hΛ.ne']
  rw [heq1]
  nlinarith

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h; exact h

lemma layer_sum_le_exp {Λ : ℝ} {m jbase J : ℕ} {S : Finset ℕ}
    (hΛ : 0 < Λ) (hΛbig : 8000 ≤ Λ) (hmΛ : Λ ≤ (m : ℝ)) (hm : 0 < m)
    (hm12 : 12 ≤ m) (hScard : (S.card : ℝ) ≤ (m : ℝ))
    (hL : (m : ℝ) ≤ 2 * ((S.card - k1 m Λ + 1 : ℕ) : ℝ))
    (hjbase : j0 m ≤ jbase) (hj0J : jbase ≤ J) :
    (∑ j ∈ Finset.Icc (jbase + 1) J,
      ((S.card : ℝ) ^ (k1 m Λ)) *
        (((2 * (16 * m * 2 ^ j) + 1 : ℕ) : ℝ) ^ (k1 m Λ)) *
        (wFar (j - 1)) ^ (S.card - k1 m Λ + 1))
      ≤ Real.exp (-(1 / 4 : ℝ) * (m : ℝ)) := by
  classical
  let r : ℝ := Real.exp (-(1 / 3 : ℝ) * (m : ℝ))
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr : r ≤ 1 / 2 := by
    have hm3 : 1 ≤ (m : ℝ) / 3 := by
      have : (12 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm12
      linarith
    have hle : Real.exp (-(1 / 3 : ℝ) * (m : ℝ)) ≤ Real.exp (-1) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    exact hle.trans Real.exp_neg_one_lt_half.le
  have hterm : ∀ j ∈ Finset.Icc (jbase + 1) J,
      ((S.card : ℝ) ^ (k1 m Λ)) *
        (((2 * (16 * m * 2 ^ j) + 1 : ℕ) : ℝ) ^ (k1 m Λ)) *
        (wFar (j - 1)) ^ (S.card - k1 m Λ + 1) ≤ r ^ j := by
    intro j hj
    have hjle : jbase + 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj0 : j0 m < j := by omega
    have ht := layer_term_le_exp (Λ := Λ) (m := m) (j := j) (S := S)
      hΛ hΛbig hmΛ hm hj0 hScard hL
    refine ht.trans ?_
    have harg : Real.exp (-(1 / 3 : ℝ) * (m : ℝ) * (j : ℝ)) =
        Real.exp ((j : ℝ) * (-(1 / 3 : ℝ) * (m : ℝ))) := by
      congr 1; ring
    rw [harg, ← Real.exp_nat_mul]
  have hsum_le : (∑ j ∈ Finset.Icc (jbase + 1) J, r ^ j) ≤ 2 * r := by
    by_cases hle : jbase + 1 ≤ J
    · have h := sum_Icc_pow_le_two_mul (r := r) hr0 hr hle
      have hr_le1 : r ≤ 1 := by linarith
      have rpow_le : r ^ (jbase + 1) ≤ r ^ 1 :=
        pow_le_pow_of_le_one hr0 hr_le1 (by omega : 1 ≤ jbase + 1)
      nlinarith
    · rw [Finset.Icc_eq_empty (by omega)]
      simp only [Finset.sum_empty]
      exact mul_nonneg (by norm_num) hr0
  have hsum_r : (∑ j ∈ Finset.Icc (jbase + 1) J, r ^ j) ≤ Real.exp (-(1 / 4 : ℝ) * (m : ℝ)) := by
    have hm12R : (12 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm12
    have hexp12 : (2 : ℝ) ≤ Real.exp ((m : ℝ) / 12) := by
      have h1 := Real.add_one_le_exp ((m : ℝ) / 12)
      linarith
    have h2r : 2 * r ≤ Real.exp (-(1 / 4 : ℝ) * (m : ℝ)) := by
      dsimp [r]
      have hmul : 2 ≤ Real.exp ((m : ℝ) / 12) := hexp12
      calc
        2 * Real.exp (-(1 / 3 : ℝ) * (m : ℝ))
            ≤ Real.exp ((m : ℝ) / 12) * Real.exp (-(1 / 3 : ℝ) * (m : ℝ)) :=
              mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg _)
        _ = Real.exp ((m : ℝ) / 12 + (-(1 / 3 : ℝ) * (m : ℝ))) := by
              rw [Real.exp_add]
        _ = Real.exp (-(1 / 4 : ℝ) * (m : ℝ)) := by
              congr 1; ring
    exact hsum_le.trans h2r
  calc
    (∑ j ∈ Finset.Icc (jbase + 1) J,
      ((S.card : ℝ) ^ (k1 m Λ)) *
        (((2 * (16 * m * 2 ^ j) + 1 : ℕ) : ℝ) ^ (k1 m Λ)) *
        (wFar (j - 1)) ^ (S.card - k1 m Λ + 1))
        ≤ ∑ j ∈ Finset.Icc (jbase + 1) J, r ^ j := Finset.sum_le_sum hterm
    _ ≤ Real.exp (-(1 / 4 : ℝ) * (m : ℝ)) := hsum_r

lemma nosucc_term_le_exp {Λ : ℝ} {m P J : ℕ} {S : Finset ℕ}
    (hΛ : 0 < Λ) (hΛbig : 1200 ≤ Λ) (hmΛ : Λ ≤ (m : ℝ)) (hm : 0 < m)
    (hm10 : 10 ≤ m) (hP2 : 2 ≤ P) (hJ : J = Jcut P)
    (hL : (m : ℝ) ≤ 2 * ((S.card - k1 m Λ + 1 : ℕ) : ℝ)) :
    ((Kcut Λ P m : ℝ) + 1) *
      (wFar J) ^ (S.card - k1 m Λ + 1) ≤ Real.exp (-(1 / 4 : ℝ) * (m : ℝ)) := by
  let L : ℕ := S.card - k1 m Λ + 1
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hPge2 : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP2
  have hu1 : (1 : ℝ) ≤ (m : ℝ) / Λ := by
    rw [le_div_iff₀ hΛ]; simpa using hmΛ
  have hUS_pos : (0 : ℝ) ≤ Usmall Λ P m := by
    dsimp [Usmall]; positivity
  have hU_ge8 : (8 : ℝ) ≤ Usmall Λ P m := by
    dsimp [Usmall]
    have h1 : (P : ℝ) ^ (3 * (1 : ℝ)) ≤ (P : ℝ) ^ (3 * ((m : ℝ) / Λ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (P : ℝ))
      nlinarith
    have h2 : (P : ℝ) ^ (3 * (1 : ℝ)) = (P : ℝ) ^ (3 : ℕ) := by
      rw [show (3 * (1 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h3 : (8 : ℝ) ≤ (P : ℝ) ^ (3 : ℕ) := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hPge2 3
      norm_num at this
      linarith
    rw [h2] at h1
    linarith
  have hK_le : (Kcut Λ P m : ℝ) ≤ Usmall Λ P m := by
    dsimp [Kcut]
    exact Nat.floor_le hUS_pos
  have hK_add : (Kcut Λ P m : ℝ) + 1 ≤ 2 * Usmall Λ P m := by linarith
  have hPpow : (P : ℝ) ≤ (2 : ℝ) ^ (100 * (J + 1)) := P_le_two_pow_100_J hP2 hJ
  have hUsmall_le : Usmall Λ P m ≤ Real.exp (300 * ((m : ℝ) / Λ) * ((J : ℝ) + 1)) := by
    dsimp [Usmall]
    have hlogP' : Real.log (P : ℝ) ≤ 100 * ((J : ℝ) + 1) := by
      have hlog : Real.log (P : ℝ) ≤ Real.log ((2 : ℝ) ^ (100 * (J + 1))) :=
        Real.log_le_log hPpos hPpow
      rw [Real.log_pow] at hlog
      have hlog2 : Real.log 2 ≤ 1 := log_two_le_one
      have hmul : (((100 * (J + 1) : ℕ) : ℝ)) * Real.log 2 ≤
          ((100 * (J + 1) : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
      have hcast : ((100 * (J + 1) : ℕ) : ℝ) = 100 * ((J : ℝ) + 1) := by push_cast; ring
      linarith
    rw [Real.rpow_def_of_pos hPpos]
    apply Real.exp_le_exp.mpr
    have hu_nonneg : (0 : ℝ) ≤ 3 * ((m : ℝ) / Λ) := by positivity
    have := mul_le_mul_of_nonneg_left hlogP' hu_nonneg
    nlinarith
  have hcount_le : (Kcut Λ P m : ℝ) + 1 ≤
      Real.exp (1 + 300 * ((m : ℝ) / Λ) * ((J : ℝ) + 1)) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
    calc
      (Kcut Λ P m : ℝ) + 1 ≤ 2 * Usmall Λ P m := hK_add
      _ ≤ Real.exp 1 * Usmall Λ P m := by
            exact mul_le_mul_of_nonneg_right h2 (by linarith)
      _ ≤ Real.exp 1 * Real.exp (300 * ((m : ℝ) / Λ) * ((J : ℝ) + 1)) := by
            exact mul_le_mul_of_nonneg_left hUsmall_le (Real.exp_nonneg _)
      _ = Real.exp (1 + 300 * ((m : ℝ) / Λ) * ((J : ℝ) + 1)) := by
            rw [Real.exp_add]
  have hdecay : (wFar J) ^ L ≤ Real.exp (-((J : ℝ) + 2) * (m : ℝ) / 2) := by
    have hw_eq : wFar J = (1 / 2 : ℝ) ^ (2 * (J + 2)) := by
      dsimp [wFar]
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    rw [hw_eq]
    have hpow : ((1 / 2 : ℝ) ^ (2 * (J + 2))) ^ L =
        (1 / 2 : ℝ) ^ (2 * (J + 2) * L) := by rw [← pow_mul]
    rw [hpow]
    have hhalf := half_pow_le_exp (N := 2 * (J + 2) * L)
    refine hhalf.trans (Real.exp_le_exp.mpr ?_)
    have hLreal : (m : ℝ) ≤ 2 * (L : ℝ) := by simpa [L] using hL
    have hLpos : (m : ℝ) / 2 ≤ (L : ℝ) := by linarith
    have hJnonneg : (0 : ℝ) ≤ (J : ℝ) + 2 := by positivity
    have hcastL : ((2 * (J + 2) * L : ℕ) : ℝ) = 2 * ((J : ℝ) + 2) * (L : ℝ) := by
      push_cast; ring
    rw [hcastL]
    have h1 : ((J : ℝ) + 2) * ((m : ℝ) / 2) ≤ ((J : ℝ) + 2) * (L : ℝ) :=
      mul_le_mul_of_nonneg_left hLpos hJnonneg
    nlinarith
  have hprod : ((Kcut Λ P m : ℝ) + 1) * (wFar J) ^ L ≤
      Real.exp (1 + 300 * ((m : ℝ) / Λ) * ((J : ℝ) + 1)) *
        Real.exp (-((J : ℝ) + 2) * (m : ℝ) / 2) := by
    exact mul_le_mul hcount_le hdecay (by dsimp [wFar]; positivity) (Real.exp_nonneg _)
  refine hprod.trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hm10R : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10
  have hΛge : 1200 ≤ Λ := hΛbig
  have hcoef : 300 * ((m : ℝ) / Λ) * ((J : ℝ) + 1) ≤
      ((J : ℝ) + 2) * (m : ℝ) / 4 := by
    have hJle : (J : ℝ) + 1 ≤ (J : ℝ) + 2 := by linarith
    have hcoef1 : 300 / Λ ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hΛ (by norm_num)]
      nlinarith
    have hnonnegJ : 0 ≤ (J : ℝ) + 2 := by positivity
    have hmR : 0 ≤ (m : ℝ) := by positivity
    calc
      300 * ((m : ℝ) / Λ) * ((J : ℝ) + 1)
          = (300 / Λ) * (m : ℝ) * ((J : ℝ) + 1) := by field_simp [hΛ.ne']
      _ ≤ (1 / 4) * (m : ℝ) * ((J : ℝ) + 1) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hcoef1 hmR
      _ ≤ (1 / 4) * (m : ℝ) * ((J : ℝ) + 2) := by
            apply mul_le_mul_of_nonneg_left hJle (by positivity)
      _ = ((J : ℝ) + 2) * (m : ℝ) / 4 := by ring
  have hJ2 : 2 ≤ (J : ℝ) + 2 := by
    have hJnonneg : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
    linarith
  have hmR : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hexp_le : 1 + 300 * ((m : ℝ) / Λ) * ((J : ℝ) + 1) -
      ((J : ℝ) + 2) * (m : ℝ) / 2 ≤ -(1 / 4 : ℝ) * (m : ℝ) := by
    have h1 : ((J : ℝ) + 2) * (m : ℝ) / 2 ≥ (2 * (m : ℝ)) / 2 := by
      have : (2 : ℝ) * (m : ℝ) ≤ ((J : ℝ) + 2) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hJ2 hmR
      linarith
    have h2 : 1 ≤ (m : ℝ) / 10 := by
      have : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10
      linarith
    linarith
  linarith

lemma pow_le_half_pow_of_pow8_le {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {N j : ℕ} (h8 : b ^ 8 ≤ (1 / 2 : ℝ) ^ j) :
    b ^ N ≤ (1 / 2 : ℝ) ^ (j * (N / 8)) := by
  let q := N / 8
  let r := N % 8
  have hN : N = 8 * q + r := by
    dsimp [q, r]
    have := Nat.div_add_mod N 8
    omega
  have hrlt : r < 8 := by dsimp [r]; exact Nat.mod_lt _ (by norm_num)
  have hsplit : b ^ N = (b ^ 8) ^ q * b ^ r := by
    rw [hN, pow_add, ← pow_mul]
  have hq : (b ^ 8) ^ q ≤ ((1 / 2 : ℝ) ^ j) ^ q :=
    pow_le_pow_left₀ (pow_nonneg hb0 8) h8 q
  have hbr : b ^ r ≤ 1 := by
    calc
      b ^ r ≤ 1 ^ r := pow_le_pow_left₀ hb0 hb1 r
      _ = 1 := one_pow r
  have hmul : (b ^ 8) ^ q * b ^ r ≤ ((1 / 2 : ℝ) ^ j) ^ q := by
    have hnonneg : 0 ≤ ((1 / 2 : ℝ) ^ j) ^ q := by positivity
    have hbr_nonneg : 0 ≤ b ^ r := pow_nonneg hb0 r
    calc
      (b ^ 8) ^ q * b ^ r ≤ ((1 / 2 : ℝ) ^ j) ^ q * 1 :=
        mul_le_mul hq hbr hbr_nonneg hnonneg
      _ = ((1 / 2 : ℝ) ^ j) ^ q := by ring
  calc
    b ^ N = (b ^ 8) ^ q * b ^ r := hsplit
    _ ≤ ((1 / 2 : ℝ) ^ j) ^ q := hmul
    _ = (1 / 2 : ℝ) ^ (j * q) := by rw [← pow_mul]
    _ = (1 / 2 : ℝ) ^ (j * (N / 8)) := by rfl

lemma R_sum_le_exp {Λ : ℝ} {m P J : ℕ} {E0 S : Finset ℕ}
    (hΛ : 0 < Λ) (hΛbig : 8000 ≤ Λ) (hmΛ : Λ ≤ (m : ℝ)) (hm : 0 < m)
    (hm20 : 20 ≤ m) (hP2 : 2 ≤ P)
    (hprimeE : ∀ p ∈ E0, p.Prime) (hPleE : ∀ p ∈ E0, P ≤ p)
    (hsub : S ⊆ E0) (hUsmall : 1 ≤ Usmall Λ P m)
    (hU : Kcut Λ P m - 1 < P ^ k1 m Λ)
    (hk1pos : 1 ≤ k1 m Λ) (hk1S : k1 m Λ ≤ S.card)
    (hJ : J = Jcut P) (hj0J : j0 m ≤ J)
    (hScard : (S.card : ℝ) ≤ (m : ℝ))
    (hL : (m : ℝ) ≤ 2 * ((S.card - k1 m Λ + 1 : ℕ) : ℝ)) :
    (∑ d ∈ Rset Λ m P (j0 m) E0, psi m S d) ≤ Real.exp (-(1 / 5 : ℝ) * (m : ℝ)) := by
  classical
  have hR := R_sum_le (Λ := Λ) (m := m) (P := P) (J := J) (j0 := j0 m)
    (E0 := E0) (S := S) hm hP2 hprimeE hPleE hsub hUsmall hU hk1pos hk1S hJ hj0J
  have hlayer := layer_sum_le_exp (Λ := Λ) (m := m) (jbase := j0 m) (J := J) (S := S)
    hΛ hΛbig hmΛ hm (by omega) hScard hL (le_refl _) hj0J
  have hnosucc := nosucc_term_le_exp (Λ := Λ) (m := m) (P := P) (J := J) (S := S)
    hΛ (by linarith) hmΛ hm (by omega) hP2 hJ hL
  have hsum := hR.trans (add_le_add hlayer hnosucc)
  have h2 : Real.exp (-(1 / 4 : ℝ) * (m : ℝ)) +
      Real.exp (-(1 / 4 : ℝ) * (m : ℝ)) ≤ Real.exp (-(1 / 5 : ℝ) * (m : ℝ)) := by
    have hm20R : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm20
    have hexp : (2 : ℝ) ≤ Real.exp ((1 / 20 : ℝ) * (m : ℝ)) := by
      have h1 := Real.add_one_le_exp ((1 / 20 : ℝ) * (m : ℝ))
      nlinarith
    calc
      Real.exp (-(1 / 4 : ℝ) * (m : ℝ)) + Real.exp (-(1 / 4 : ℝ) * (m : ℝ))
          = 2 * Real.exp (-(1 / 4 : ℝ) * (m : ℝ)) := by ring
      _ ≤ Real.exp ((1 / 20 : ℝ) * (m : ℝ)) * Real.exp (-(1 / 4 : ℝ) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg _)
      _ = Real.exp ((1 / 20 : ℝ) * (m : ℝ) + -(1 / 4 : ℝ) * (m : ℝ)) := by
            rw [Real.exp_add]
      _ = Real.exp (-(1 / 5 : ℝ) * (m : ℝ)) := by
            congr 1; ring
  exact hsum.trans h2

/-- Average of `psi` over injective `m'`-tuples from `E0`. -/
def avgPsi (m m' : ℕ) (E0 : Finset ℕ) (d : ℤ) : ℝ :=
  (1 / ((injSamples E0 m').card : ℝ)) *
    ∑ f ∈ injSamples E0 m', psi m (Finset.univ.image f) d

lemma avg_sum_eq_sum_avgPsi (m m' : ℕ) (E0 : Finset ℕ) (F : Finset ℤ) :
    (1 / ((injSamples E0 m').card : ℝ)) *
      (∑ f ∈ injSamples E0 m',
        ∑ d ∈ F, psi m (Finset.univ.image f) d) =
      ∑ d ∈ F, avgPsi m m' E0 d := by
  classical
  let C : ℝ := ((injSamples E0 m').card : ℝ)
  calc
    (1 / C) * (∑ f ∈ injSamples E0 m',
        ∑ d ∈ F, psi m (Finset.univ.image f) d)
        = (1 / C) * (∑ d ∈ F,
            ∑ f ∈ injSamples E0 m', psi m (Finset.univ.image f) d) := by
              congr 1
              exact Finset.sum_comm
    _ = ∑ d ∈ F, (1 / C) *
            (∑ f ∈ injSamples E0 m', psi m (Finset.univ.image f) d) := by
              rw [Finset.mul_sum]
    _ = ∑ d ∈ F, avgPsi m m' E0 d := rfl

lemma lambda_base_nonneg (j : ℕ) :
    0 ≤ 2 * (rhoSmall j + (1 / (4 * (2 : ℝ) ^ j)) ^ 2) := by
  have hrho : 0 < rhoSmall j := by dsimp [rhoSmall]; positivity
  positivity

lemma lambda_base_le_one (j : ℕ) :
    2 * (rhoSmall j + (1 / (4 * (2 : ℝ) ^ j)) ^ 2) ≤ 1 := by
  have h1 : 1 ≤ (2 : ℝ) ^ ((j + 3) / 4) := one_le_pow₀ (by norm_num)
  have hrho : rhoSmall j ≤ 1 / 4 := by
    dsimp [rhoSmall]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hpow : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hterm_le : 1 / (4 * (2 : ℝ) ^ j) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hterm_nonneg : 0 ≤ 1 / (4 * (2 : ℝ) ^ j) := by positivity
  have hsq : (1 / (4 * (2 : ℝ) ^ j)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hterm_nonneg hterm_le 2
  norm_num at hsq ⊢
  linarith

lemma avgPsi_le_zero {C0 Λ : ℝ} {m P m' : ℕ} {E0 : Finset ℕ} {d : ℤ}
    (hC0 : 1 ≤ C0) (hΛ : 10 ^ 30 * C0 ^ 2 ≤ Λ)
    (hmΛ : Λ ≤ (m : ℝ))
    (hP32 : (32 : ℝ) ≤ (P : ℝ)) (hPbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (P : ℝ))
    (hprime : ∀ p ∈ E0, p.Prime) (hPle : ∀ p ∈ E0, P ≤ p)
    (hNbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (E0.card : ℝ))
    (hUge : 16 * (m : ℝ) ≤ Usmall Λ P m)
    (h2m : 2 * m' ≤ E0.card)
    (hd : d ∈ freqRange m (Kcut Λ P m)) :
    avgPsi m m' E0 d ≤ (1 / 4 : ℝ) ^ m' :=
  inj_avg_psi_zero_le hC0 hΛ hmΛ hP32 hPbig hprime hPle hNbig hUge h2m hd

lemma avgPsi_layer_le_half_pow {Λ : ℝ} {m P m' j : ℕ} {E0 : Finset ℕ} {d : ℤ}
    (hm : 0 < m) (hprime : ∀ p ∈ E0, p.Prime) (hNpos : 0 < E0.card)
    (h2m : 2 * m' ≤ E0.card) (hj : 1 ≤ j)
    (hd : d ∈ smallD Λ m P j E0) (hnot : d ∉ smallD Λ m P (j - 1) E0) :
    avgPsi m m' E0 d ≤ (1 / 2 : ℝ) ^ (j * (m' / 8)) := by
  let b : ℝ := 2 * (rhoSmall (j - 1) + (1 / (4 * (2 : ℝ) ^ (j - 1))) ^ 2)
  have hb0 : 0 ≤ b := by dsimp [b]; exact lambda_base_nonneg (j - 1)
  have hb1 : b ≤ 1 := by dsimp [b]; exact lambda_base_le_one (j - 1)
  have hb : b ^ 8 ≤ (1 / 2 : ℝ) ^ j := by
    have h := lambda_pow8_le hj
    have heq : (1 / 2 : ℝ) ^ j = 1 / (2 : ℝ) ^ j := by rw [one_div, inv_pow, one_div]
    dsimp [b]
    rw [heq]
    exact h
  calc
    avgPsi m m' E0 d ≤ b ^ m' := by
      dsimp [avgPsi, b]
      exact inj_avg_psi_le_of_not_prev hm hprime hNpos h2m hj hd hnot
    _ ≤ (1 / 2 : ℝ) ^ (j * (m' / 8)) :=
      pow_le_half_pow_of_pow8_le hb0 hb1 hb

lemma avgPsi_not_smallD_le_half_pow {C0 Λ : ℝ} {m P m' j0 : ℕ} {E0 : Finset ℕ} {d : ℤ}
    (hC0 : 1 ≤ C0) (hΛ : 10 ^ 30 * C0 ^ 2 ≤ Λ)
    (hmΛ : Λ ≤ (m : ℝ))
    (hP32 : (32 : ℝ) ≤ (P : ℝ)) (hPbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (P : ℝ))
    (hprime : ∀ p ∈ E0, p.Prime) (hPle : ∀ p ∈ E0, P ≤ p)
    (hNbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (E0.card : ℝ))
    (h2m : 2 * m' ≤ E0.card)
    (hd : d ∈ freqRange m (Kcut Λ P m))
    (hnot : d ∉ smallD Λ m P j0 E0) :
    avgPsi m m' E0 d ≤ (1 / 2 : ℝ) ^ ((j0 + 1) * (m' / 8)) := by
  let b : ℝ := 2 * (rhoSmall j0 + (1 / (4 * (2 : ℝ) ^ j0)) ^ 2)
  have hb0 : 0 ≤ b := by dsimp [b]; exact lambda_base_nonneg j0
  have hb1 : b ≤ 1 := by dsimp [b]; exact lambda_base_le_one j0
  have hb : b ^ 8 ≤ (1 / 2 : ℝ) ^ (j0 + 1) := by
    have h := lambda_pow8_le (j := j0 + 1) (by omega)
    have hpred : j0 + 1 - 1 = j0 := by omega
    have heq : (1 / 2 : ℝ) ^ (j0 + 1) = 1 / (2 : ℝ) ^ (j0 + 1) := by
      rw [one_div, inv_pow, one_div]
    dsimp [b]
    rw [heq]
    simpa [hpred] using h
  calc
    avgPsi m m' E0 d ≤ b ^ m' := by
      dsimp [avgPsi, b]
      exact inj_avg_psi_le_of_not_smallD hC0 hΛ hmΛ hP32 hPbig hprime hPle hNbig h2m hd hnot
    _ ≤ (1 / 2 : ℝ) ^ ((j0 + 1) * (m' / 8)) :=
      pow_le_half_pow_of_pow8_le hb0 hb1 hb

lemma not_mem_smallD_zero {C0 Λ : ℝ} {m P : ℕ} {E0 : Finset ℕ} {d : ℤ}
    (hC0 : 1 ≤ C0) (hΛ : 10 ^ 30 * C0 ^ 2 ≤ Λ)
    (hmΛ : Λ ≤ (m : ℝ))
    (hP32 : (32 : ℝ) ≤ (P : ℝ)) (hPbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (P : ℝ))
    (hprime : ∀ p ∈ E0, p.Prime) (hPle : ∀ p ∈ E0, P ≤ p)
    (hNbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (E0.card : ℝ))
    (hUge : 16 * (m : ℝ) ≤ Usmall Λ P m)
    (hd : d ∈ smallD Λ m P 0 E0) : False := by
  have hd' := Finset.mem_filter.mp hd
  have hnearR := near_fraction_zero hC0 hΛ hmΛ hP32 hPbig hprime hPle hNbig hUge hd'.1
  have hNpos : 0 < (E0.card : ℝ) := by
    have hC0pos : 0 < C0 := by linarith
    have hmpos : 0 < (m : ℝ) := by
      have hΛ1 : (1 : ℝ) ≤ Λ := by nlinarith [hC0, hΛ]
      linarith
    have hm2pos : 0 < (m : ℝ) ^ 2 / C0 ^ 2 := by positivity
    exact lt_of_lt_of_le hm2pos hNbig
  have hrho : rhoSmall 0 = 1 / 4 := by dsimp [rhoSmall]; norm_num
  have hle : (1 / 4 : ℝ) * (E0.card : ℝ) ≤ (1 / 16 : ℝ) * (E0.card : ℝ) := by
    have h := hd'.2
    rw [hrho] at h
    exact h.trans hnearR
  nlinarith

lemma smallD_zero_eq_empty {C0 Λ : ℝ} {m P : ℕ} {E0 : Finset ℕ}
    (hC0 : 1 ≤ C0) (hΛ : 10 ^ 30 * C0 ^ 2 ≤ Λ)
    (hmΛ : Λ ≤ (m : ℝ))
    (hP32 : (32 : ℝ) ≤ (P : ℝ)) (hPbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (P : ℝ))
    (hprime : ∀ p ∈ E0, p.Prime) (hPle : ∀ p ∈ E0, P ≤ p)
    (hNbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (E0.card : ℝ))
    (hUge : 16 * (m : ℝ) ≤ Usmall Λ P m) :
    smallD Λ m P 0 E0 = ∅ := by
  ext d
  simp only [Finset.notMem_empty, iff_false]
  exact not_mem_smallD_zero hC0 hΛ hmΛ hP32 hPbig hprime hPle hNbig hUge

lemma smallD_weight_sum_le_exp {Λ : ℝ} {m j0 q : ℕ}
    (hΛ : 0 < Λ) (hΛbig : 2000000 ≤ Λ) (hmΛ : Λ ≤ (m : ℝ))
    (hm120 : 120 ≤ m) (hq : (m : ℝ) / 16 ≤ (q : ℝ)) :
    (∑ j ∈ Finset.Icc 1 j0,
      (1 / 2 : ℝ) ^ (j * q) * Real.exp (1000 * ((m : ℝ) / Λ) * (1 + (j : ℝ))))
      ≤ Real.exp (-(1 / 50 : ℝ) * (m : ℝ)) := by
  classical
  let r : ℝ := Real.exp (-(m : ℝ) / 34)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hu_le : 1000 * ((m : ℝ) / Λ) ≤ (m : ℝ) / 2000 := by
    have hdiv : (m : ℝ) / Λ ≤ (m : ℝ) / 2000000 := by
      rw [div_le_div_iff₀ hΛ (by norm_num)]
      nlinarith
    nlinarith
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr_half : r ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) / 34 := by
      have : (120 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm120
      linarith
    have hle : r ≤ Real.exp (-1) := by
      apply Real.exp_le_exp.mpr
      linarith
    exact hle.trans Real.exp_neg_one_lt_half.le
  have hterm : ∀ j ∈ Finset.Icc 1 j0, 1 ≤ j →
      (1 / 2 : ℝ) ^ (j * q) * Real.exp (1000 * ((m : ℝ) / Λ) * (1 + (j : ℝ)))
        ≤ Real.exp ((m : ℝ) / 1000) * r ^ j := by
    intro j hj _
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hdec : (1 / 2 : ℝ) ^ (j * q) ≤ Real.exp (-((j : ℝ) * (q : ℝ)) / 2) := by
      have h := half_pow_le_exp (N := j * q)
      have hcast : ((j * q : ℕ) : ℝ) = (j : ℝ) * (q : ℝ) := by push_cast; ring
      have heqarg : -(1 / 2 : ℝ) * ((j * q : ℕ) : ℝ) = -((j : ℝ) * (q : ℝ)) / 2 := by
        rw [hcast]; ring
      rw [heqarg] at h
      exact h
    have hqj : (m : ℝ) * (j : ℝ) / 16 ≤ (j : ℝ) * (q : ℝ) := by
      have := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (j : ℝ))
      nlinarith
    have hdec2 : Real.exp (-((j : ℝ) * (q : ℝ)) / 2) ≤ Real.exp (-(j : ℝ) * (m : ℝ) / 32) := by
      apply Real.exp_le_exp.mpr
      have : (m : ℝ) * (j : ℝ) = (j : ℝ) * (m : ℝ) := by ring
      linarith
    have hexp1 : Real.exp (1000 * ((m : ℝ) / Λ) * (1 + (j : ℝ))) =
        Real.exp (1000 * ((m : ℝ) / Λ)) * Real.exp (1000 * ((m : ℝ) / Λ) * (j : ℝ)) := by
      rw [← Real.exp_add]
      congr 1; ring
    have hexp_le1 : Real.exp (1000 * ((m : ℝ) / Λ)) ≤ Real.exp ((m : ℝ) / 1000) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_le2 : Real.exp (1000 * ((m : ℝ) / Λ) * (j : ℝ)) ≤
        Real.exp ((j : ℝ) * ((m : ℝ) / 1000)) := by
      apply Real.exp_le_exp.mpr
      have hju : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
      have := mul_le_mul_of_nonneg_left hu_le hju
      nlinarith
    have hrpow : r ^ j = Real.exp (-(j : ℝ) * (m : ℝ) / 34) := by
      dsimp [r]
      rw [show -(m : ℝ) / 34 = -(1 : ℝ) * ((m : ℝ) / 34) by ring]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    calc
      (1 / 2 : ℝ) ^ (j * q) * Real.exp (1000 * ((m : ℝ) / Λ) * (1 + (j : ℝ)))
          ≤ Real.exp (-(j : ℝ) * (m : ℝ) / 32) *
              Real.exp (1000 * ((m : ℝ) / Λ) * (1 + (j : ℝ))) :=
            mul_le_mul_of_nonneg_right (hdec.trans hdec2) (Real.exp_nonneg _)
      _ = Real.exp (-(j : ℝ) * (m : ℝ) / 32) *
            (Real.exp (1000 * ((m : ℝ) / Λ)) *
              Real.exp (1000 * ((m : ℝ) / Λ) * (j : ℝ))) := by rw [hexp1]
      _ ≤ Real.exp (-(j : ℝ) * (m : ℝ) / 32) *
            (Real.exp ((m : ℝ) / 1000) *
              Real.exp ((j : ℝ) * ((m : ℝ) / 1000))) := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
            exact mul_le_mul hexp_le1 hexp_le2 (Real.exp_nonneg _) (Real.exp_nonneg _)
      _ ≤ Real.exp ((m : ℝ) / 1000) * r ^ j := by
            calc
              Real.exp (-(j : ℝ) * (m : ℝ) / 32) *
                  (Real.exp ((m : ℝ) / 1000) *
                    Real.exp ((j : ℝ) * ((m : ℝ) / 1000)))
                  = Real.exp ((m : ℝ) / 1000) *
                      (Real.exp (-(j : ℝ) * (m : ℝ) / 32) *
                        Real.exp ((j : ℝ) * ((m : ℝ) / 1000))) := by ring
              _ = Real.exp ((m : ℝ) / 1000) *
                      Real.exp (-(j : ℝ) * (m : ℝ) / 32 +
                        (j : ℝ) * ((m : ℝ) / 1000)) := by rw [Real.exp_add]
              _ ≤ Real.exp ((m : ℝ) / 1000) * r ^ j := by
                    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
                    rw [hrpow]
                    apply Real.exp_le_exp.mpr
                    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
                    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
                    have hcoef : -(1 : ℝ) / 32 + 1 / 1000 ≤ -(1 : ℝ) / 34 := by norm_num
                    have := mul_le_mul_of_nonneg_left hcoef (mul_nonneg hj0 hm0)
                    nlinarith
  have hsum_r : (∑ j ∈ Finset.Icc 1 j0, r ^ j) ≤ 2 * r := by
    by_cases hle : 1 ≤ j0
    · have h := sum_Icc_pow_le_two_mul (r := r) hr0 hr_half (a := 1) (b := j0) hle
      simpa using h
    · rw [Finset.Icc_eq_empty (by omega)]
      simp only [Finset.sum_empty]
      exact mul_nonneg (by norm_num) hr0
  calc
    (∑ j ∈ Finset.Icc 1 j0,
      (1 / 2 : ℝ) ^ (j * q) * Real.exp (1000 * ((m : ℝ) / Λ) * (1 + (j : ℝ))))
        ≤ ∑ j ∈ Finset.Icc 1 j0, Real.exp ((m : ℝ) / 1000) * r ^ j := by
          apply Finset.sum_le_sum
          intro j hj
          exact hterm j hj (Finset.mem_Icc.mp hj).1
    _ = Real.exp ((m : ℝ) / 1000) * (∑ j ∈ Finset.Icc 1 j0, r ^ j) := by
          rw [Finset.mul_sum]
    _ ≤ Real.exp ((m : ℝ) / 1000) * (2 * r) := by
          apply mul_le_mul_of_nonneg_left hsum_r (Real.exp_nonneg _)
    _ ≤ Real.exp (-(1 / 50 : ℝ) * (m : ℝ)) := by
          have hm120R : (120 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm120
          have hcoef : (1 : ℝ) ≤ (m : ℝ) * (1 / 34 - 1 / 1000 - 1 / 50) := by
            have : (120 : ℝ) ≤ (m : ℝ) := hm120R
            nlinarith
          have hexp_ge : (2 : ℝ) ≤ Real.exp ((m : ℝ) * (1 / 34 - 1 / 1000 - 1 / 50)) := by
            have h1 := Real.add_one_le_exp ((m : ℝ) * (1 / 34 - 1 / 1000 - 1 / 50))
            linarith
          dsimp [r]
          calc
            Real.exp ((m : ℝ) / 1000) * (2 * Real.exp (-(m : ℝ) / 34))
                = 2 * Real.exp ((m : ℝ) / 1000 + -(m : ℝ) / 34) := by
                  rw [Real.exp_add]; ring
            _ ≤ Real.exp ((m : ℝ) * (1 / 34 - 1 / 1000 - 1 / 50)) *
                  Real.exp ((m : ℝ) / 1000 + -(m : ℝ) / 34) := by
                apply mul_le_mul_of_nonneg_right hexp_ge (Real.exp_nonneg _)
            _ = Real.exp (-(1 / 50 : ℝ) * (m : ℝ)) := by
                rw [← Real.exp_add]
                congr 1; ring

lemma sum_le_card_mul {α : Type} (F : Finset α) {f : α → ℝ} {W : ℝ}
    (hbound : ∀ x ∈ F, f x ≤ W) :
    (∑ x ∈ F, f x) ≤ (F.card : ℝ) * W := by
  calc
    (∑ x ∈ F, f x) ≤ ∑ _x ∈ F, W := Finset.sum_le_sum hbound
    _ = (F.card : ℝ) * W := by simp

lemma smallD_avgSum_le_exp {C0 Λ : ℝ} {m P m' : ℕ} {E0 : Finset ℕ}
    (hC0 : 1 ≤ C0) (hΛ : 10 ^ 30 * C0 ^ 2 ≤ Λ)
    (hmΛ : Λ ≤ (m : ℝ)) (hm : 0 < m) (hm120 : 120 ≤ m)
    (hP32 : (32 : ℝ) ≤ (P : ℝ)) (hPbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (P : ℝ))
    (hprime : ∀ p ∈ E0, p.Prime) (hPle : ∀ p ∈ E0, P ≤ p)
    (hNbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (E0.card : ℝ))
    (hUge : 16 * (m : ℝ) ≤ Usmall Λ P m)
    (h2m : 2 * m' ≤ E0.card)
    (hq : (m : ℝ) / 16 ≤ ((m' / 8 : ℕ) : ℝ))
    (hcardD : ∀ j, j ≤ j0 m →
      ((smallD Λ m P j E0).card : ℝ) ≤
        Real.exp (1000 * ((m : ℝ) / Λ) * (1 + (j : ℝ)))) :
    (∑ d ∈ smallD Λ m P (j0 m) E0, avgPsi m m' E0 d) ≤
      Real.exp (-(1 / 50 : ℝ) * (m : ℝ)) := by
  classical
  let A : ℤ → ℝ := fun d => avgPsi m m' E0 d
  let term : ℕ → ℝ := fun j =>
    (1 / 2 : ℝ) ^ (j * (m' / 8)) *
      Real.exp (1000 * ((m : ℝ) / Λ) * (1 + (j : ℝ)))
  have hΛpos : 0 < Λ := by nlinarith
  have hNpos : 0 < E0.card := by
    have hC0pos : 0 < C0 := by linarith
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
    have hm2pos : 0 < (m : ℝ) ^ 2 / C0 ^ 2 := by positivity
    exact_mod_cast (lt_of_lt_of_le hm2pos hNbig)
  have hbase : (∑ d ∈ smallD Λ m P 0 E0, A d) = 0 := by
    have hempty := smallD_zero_eq_empty (C0 := C0) (Λ := Λ) (m := m) (P := P) (E0 := E0)
      hC0 hΛ hmΛ hP32 hPbig hprime hPle hNbig hUge
    rw [hempty]
    simp
  have hind : ∀ k, k ≤ j0 m →
      (∑ d ∈ smallD Λ m P k E0, A d) ≤ ∑ j ∈ Finset.Icc 1 k, term j := by
    intro k
    induction k with
    | zero =>
        intro hk
        rw [hbase]
        rw [Finset.Icc_eq_empty (by omega)]
        simp
    | succ k ih =>
        intro hk'
        have hk : k ≤ j0 m := by omega
        have ihk := ih hk
        let Dk := smallD Λ m P k E0
        let Dj := smallD Λ m P (k + 1) E0
        have hsubD : Dk ⊆ Dj := by
          dsimp [Dk, Dj]
          exact smallD_mono Λ m P E0 (Nat.le_succ k)
        have hsplit := Finset.sum_filter_add_sum_filter_not Dj
          (fun d => d ∈ Dk) A
        have hfilter_eq : Dj.filter (fun d => d ∈ Dk) = Dk := by
          ext d
          simp only [Finset.mem_filter]
          constructor
          · intro h; exact h.2
          · intro hd; exact ⟨hsubD hd, hd⟩
        have hnot_filter : Dj.filter (fun d => ¬ d ∈ Dk) = Dj \ Dk := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_sdiff]
        have hsplit_eq : (∑ d ∈ Dj, A d) =
            (∑ d ∈ Dk, A d) + (∑ d ∈ Dj \ Dk, A d) := by
          have h := hsplit.symm
          rw [hfilter_eq, hnot_filter] at h
          exact h
        have hlayer : (∑ d ∈ Dj \ Dk, A d) ≤
            Real.exp (1000 * ((m : ℝ) / Λ) * (1 + ((k + 1 : ℕ) : ℝ))) *
              (1 / 2 : ℝ) ^ ((k + 1) * (m' / 8)) := by
          have hpt : ∀ d ∈ Dj \ Dk,
              A d ≤ (1 / 2 : ℝ) ^ ((k + 1) * (m' / 8)) := by
            intro d hd
            have hd' := Finset.mem_sdiff.mp hd
            have hdDj := hd'.1
            have hnotDk := hd'.2
            have hnot : d ∉ smallD Λ m P ((k + 1) - 1) E0 := by
              have hpred : k + 1 - 1 = k := by omega
              simpa [hpred] using hnotDk
            exact avgPsi_layer_le_half_pow (Λ := Λ) (m := m) (P := P) (m' := m')
              (j := k + 1) (E0 := E0) (d := d) hm hprime hNpos h2m (by omega)
              (by simpa [Dj] using hdDj) hnot
          have hsum := sum_le_card_mul (F := Dj \ Dk) (f := A)
            (W := (1 / 2 : ℝ) ^ ((k + 1) * (m' / 8))) hpt
          have hcard_le : ((Dj \ Dk).card : ℝ) ≤
              Real.exp (1000 * ((m : ℝ) / Λ) * (1 + ((k + 1 : ℕ) : ℝ))) := by
            have h1 : (Dj \ Dk).card ≤ Dj.card := Finset.card_le_card Finset.sdiff_subset
            have h1' : ((Dj \ Dk).card : ℝ) ≤ (Dj.card : ℝ) := by exact_mod_cast h1
            have h2 : (Dj.card : ℝ) ≤ _ := hcardD (k + 1) hk'
            exact h1'.trans h2
          have hWnonneg : 0 ≤ (1 / 2 : ℝ) ^ ((k + 1) * (m' / 8)) := by positivity
          calc
            (∑ d ∈ Dj \ Dk, A d)
                ≤ ((Dj \ Dk).card : ℝ) * (1 / 2 : ℝ) ^ ((k + 1) * (m' / 8)) := hsum
            _ ≤ Real.exp (1000 * ((m : ℝ) / Λ) * (1 + ((k + 1 : ℕ) : ℝ))) *
                  (1 / 2 : ℝ) ^ ((k + 1) * (m' / 8)) :=
                  mul_le_mul_of_nonneg_right hcard_le hWnonneg
            _ = Real.exp (1000 * ((m : ℝ) / Λ) * (1 + ((k + 1 : ℕ) : ℝ))) *
                  (1 / 2 : ℝ) ^ ((k + 1) * (m' / 8)) := rfl
        rw [hsplit_eq]
        calc
          (∑ d ∈ Dk, A d) + (∑ d ∈ Dj \ Dk, A d)
              ≤ (∑ j ∈ Finset.Icc 1 k, term j) + term (k + 1) := by
                apply add_le_add ihk
                have hcomm : Real.exp (1000 * ((m : ℝ) / Λ) *
                    (1 + ((k + 1 : ℕ) : ℝ))) *
                    (1 / 2 : ℝ) ^ ((k + 1) * (m' / 8)) = term (k + 1) := by
                  dsimp [term]
                  ring
                rw [← hcomm]
                exact hlayer
          _ = ∑ j ∈ Finset.Icc 1 (k + 1), term j := by
                rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
  have hfinal := hind (j0 m) le_rfl
  have hweight := smallD_weight_sum_le_exp (Λ := Λ) (m := m) (j0 := j0 m)
    (q := m' / 8) hΛpos (by nlinarith) hmΛ hm120 hq
  exact hfinal.trans hweight

lemma Tset_count_le_exp {Λ : ℝ} {m P j0 : ℕ} {E0 : Finset ℕ}
    (hΛ : 0 < Λ) (hΛbig : 2000000 ≤ Λ) (hmΛ : Λ ≤ (m : ℝ)) (hm : 0 < m)
    (hj1 : 1 ≤ j0) (hjeq : j0 = P312III.j0 m) (hT : (E0.card : ℝ) ≤ 2 * (m : ℝ) ^ 2)
    (hP2 : 2 ≤ P) (hprimeE : ∀ p ∈ E0, p.Prime) (hPleE : ∀ p ∈ E0, P ≤ p)
    (hU : Kcut Λ P m - 1 < P ^ k1 m Λ) :
    ((j0 + 1 : ℕ) : ℝ) * ((E0.card : ℝ) ^ (k1 m Λ)) *
      (((2 * (16 * m * 2 ^ j0) + 1 : ℕ) : ℝ) ^ (k1 m Λ))
      ≤ Real.exp (2000 * ((m : ℝ) / Λ) * ((j0 : ℝ) + 1)) := by
  let k : ℕ := k1 m Λ
  have hk_le : (k : ℝ) ≤ 6 * ((m : ℝ) / Λ) := k1_le_six_u hΛ hmΛ
  have hu1 : (1 : ℝ) ≤ (m : ℝ) / Λ := by rw [le_div_iff₀ hΛ]; simpa using hmΛ
  have hk_ge5 : 5 ≤ k := by
    have h5 : (5 : ℝ) ≤ (k : ℝ) := by
      dsimp [k, k1]
      have h := Nat.le_ceil (5 * ((m : ℝ) / Λ))
      nlinarith
    exact_mod_cast h5
  have hm_lt : (m : ℝ) < (2 : ℝ) ^ (100 * (j0 + 1)) := by
    have hlt : P312III.j0 m < j0 + 1 := by
      rw [hjeq]
      exact Nat.lt_succ_self (P312III.j0 m)
    have h := m_lt_two_pow_of_j0_lt hm hlt
    simpa using h
  have hTpow : ((E0.card : ℝ) ^ k) ≤ (2 : ℝ) ^ (202 * (j0 + 1) * k) := by
    have hsq : ((2 : ℝ) ^ (100 * (j0 + 1))) ^ 2 =
        (2 : ℝ) ^ (200 * (j0 + 1)) := by
      rw [← pow_mul]
      congr 1
      ring
    have hT_le : (E0.card : ℝ) ≤ (2 : ℝ) ^ (202 * (j0 + 1)) := by
      have hm2 : (m : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (100 * (j0 + 1))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hm_lt.le 2
      have h1 : 2 * (m : ℝ) ^ 2 ≤ 2 * ((2 : ℝ) ^ (100 * (j0 + 1))) ^ 2 := by
        nlinarith
      have h2 : 2 * ((2 : ℝ) ^ (100 * (j0 + 1))) ^ 2 =
          (2 : ℝ) ^ (1 + 200 * (j0 + 1)) := by
        rw [hsq]
        rw [show (2 : ℝ) * (2 : ℝ) ^ (200 * (j0 + 1)) =
            (2 : ℝ) ^ (200 * (j0 + 1) + 1) by rw [pow_succ']]
        congr 1
        ring
      have h3 : 1 + 200 * (j0 + 1) ≤ 202 * (j0 + 1) := by omega
      calc
        (E0.card : ℝ) ≤ 2 * (m : ℝ) ^ 2 := hT
        _ ≤ 2 * ((2 : ℝ) ^ (100 * (j0 + 1))) ^ 2 := h1
        _ = (2 : ℝ) ^ (1 + 200 * (j0 + 1)) := h2
        _ ≤ (2 : ℝ) ^ (202 * (j0 + 1)) :=
              pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h3
    have hnonneg : (0 : ℝ) ≤ (E0.card : ℝ) := Nat.cast_nonneg _
    calc
      ((E0.card : ℝ) ^ k) ≤ ((2 : ℝ) ^ (202 * (j0 + 1))) ^ k :=
        pow_le_pow_left₀ hnonneg hT_le k
      _ = (2 : ℝ) ^ ((202 * (j0 + 1)) * k) := by rw [← pow_mul]
      _ = (2 : ℝ) ^ (202 * (j0 + 1) * k) := rfl
  have hH_le : (((2 * (16 * m * 2 ^ j0) + 1 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (107 * (j0 + 1)) := by
    have hNle : 2 * (16 * m * 2 ^ j0) + 1 ≤ 64 * m * 2 ^ j0 := by
      have h2j : 1 ≤ 2 ^ j0 := Nat.one_le_pow _ _ (by norm_num)
      have hprod : 1 ≤ m * 2 ^ j0 := Nat.mul_pos hm (by omega)
      nlinarith
    have hcast : (((2 * (16 * m * 2 ^ j0) + 1 : ℕ) : ℝ)) ≤
        64 * (m : ℝ) * (2 : ℝ) ^ j0 := by
      have hR : ((2 * (16 * m * 2 ^ j0) + 1 : ℕ) : ℝ) ≤
          ((64 * m * 2 ^ j0 : ℕ) : ℝ) := by exact_mod_cast hNle
      calc
        (((2 * (16 * m * 2 ^ j0) + 1 : ℕ) : ℝ))
            ≤ ((64 * m * 2 ^ j0 : ℕ) : ℝ) := by simpa using hR
        _ = 64 * (m : ℝ) * (2 : ℝ) ^ j0 := by push_cast; ring
    have h64 : (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
    have h2j_le : (2 : ℝ) ^ j0 ≤ (2 : ℝ) ^ (j0 + 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ j0)
    have hm_le2 : (m : ℝ) ≤ (2 : ℝ) ^ (100 * (j0 + 1)) := hm_lt.le
    calc
      (((2 * (16 * m * 2 ^ j0) + 1 : ℕ) : ℝ))
          ≤ 64 * (m : ℝ) * (2 : ℝ) ^ j0 := hcast
      _ ≤ 64 * (((2 : ℝ) ^ (100 * (j0 + 1))) * ((2 : ℝ) ^ (j0 + 1))) := by
            have hmul := mul_le_mul hm_le2 h2j_le (by positivity) (by positivity)
            calc
              64 * (m : ℝ) * (2 : ℝ) ^ j0 =
                  64 * ((m : ℝ) * (2 : ℝ) ^ j0) := by ring
              _ ≤ 64 * (((2 : ℝ) ^ (100 * (j0 + 1))) * ((2 : ℝ) ^ (j0 + 1))) :=
                    mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = (2 : ℝ) ^ 6 * ((2 : ℝ) ^ (100 * (j0 + 1)) * (2 : ℝ) ^ (j0 + 1)) := by
            rw [h64]
      _ = ((2 : ℝ) ^ 6 * (2 : ℝ) ^ (100 * (j0 + 1))) * (2 : ℝ) ^ (j0 + 1) := by
            ring
      _ = (2 : ℝ) ^ (6 + 100 * (j0 + 1)) * (2 : ℝ) ^ (j0 + 1) := by
            rw [← pow_add]
      _ = (2 : ℝ) ^ (6 + 100 * (j0 + 1) + (j0 + 1)) := by rw [← pow_add]
      _ ≤ (2 : ℝ) ^ (107 * (j0 + 1)) := by
            apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
            have : (1 : ℕ) ≤ j0 + 1 := by omega
            omega
  have hHpow : ((((2 * (16 * m * 2 ^ j0) + 1 : ℕ) : ℝ)) ^ k) ≤
      (2 : ℝ) ^ (107 * (j0 + 1) * k) := by
    have hnonneg : (0 : ℝ) ≤ ((2 * (16 * m * 2 ^ j0) + 1 : ℕ) : ℝ) := by positivity
    calc
      ((((2 * (16 * m * 2 ^ j0) + 1 : ℕ) : ℝ)) ^ k)
          ≤ ((2 : ℝ) ^ (107 * (j0 + 1))) ^ k := pow_le_pow_left₀ hnonneg hH_le k
      _ = (2 : ℝ) ^ ((107 * (j0 + 1)) * k) := by rw [← pow_mul]
  have hfactor : ((j0 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (100 * (j0 + 1)) := by
    have hlog_ge : 100 ≤ Nat.log 2 m := by
      have h1 : 1 ≤ P312III.j0 m := by rw [← hjeq]; exact hj1
      dsimp [P312III.j0] at h1
      by_contra hge
      have hlt : Nat.log 2 m < 100 := by omega
      have hzero : Nat.log 2 m / 100 = 0 := Nat.div_eq_of_lt hlt
      omega
    have hj0eq : j0 = Nat.log 2 m / 100 := by rw [hjeq]; rfl
    have hle_log : j0 + 1 ≤ Nat.log 2 m := by
      have hdiv := Nat.div_add_mod (Nat.log 2 m) 100
      have hmod := Nat.mod_lt (Nat.log 2 m) (by norm_num : 0 < 100)
      omega
    have hlog_lt : Nat.log 2 m < m := Nat.log_lt_self 2 hm.ne'
    have hjle : j0 + 1 ≤ m := hle_log.trans hlog_lt.le
    have hcast : ((j0 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjle
    exact hcast.trans hm_lt.le
  have hfactor2 : ((j0 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (20 * ((j0 + 1) * k)) := by
    have hle : 100 * (j0 + 1) ≤ 20 * ((j0 + 1) * k) := by
      have h100 : 100 ≤ 20 * k := by omega
      have hmul := Nat.mul_le_mul_right (j0 + 1) h100
      simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hmul
    exact hfactor.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle)
  have hprod : ((j0 + 1 : ℕ) : ℝ) * ((E0.card : ℝ) ^ k) *
      ((((2 * (16 * m * 2 ^ j0) + 1 : ℕ) : ℝ)) ^ k) ≤
      (2 : ℝ) ^ (329 * (j0 + 1) * k) := by
    have h1 := mul_le_mul hfactor2 hTpow (by positivity) (by positivity)
    have h2 := mul_le_mul h1 hHpow (by positivity) (by positivity)
    calc
      ((j0 + 1 : ℕ) : ℝ) * ((E0.card : ℝ) ^ k) *
          ((((2 * (16 * m * 2 ^ j0) + 1 : ℕ) : ℝ)) ^ k)
          ≤ ((2 : ℝ) ^ (20 * ((j0 + 1) * k)) *
                (2 : ℝ) ^ (202 * (j0 + 1) * k)) *
              (2 : ℝ) ^ (107 * (j0 + 1) * k) := h2
      _ = (2 : ℝ) ^ (20 * ((j0 + 1) * k) + 202 * (j0 + 1) * k) *
              (2 : ℝ) ^ (107 * (j0 + 1) * k) := by rw [← pow_add]
      _ = (2 : ℝ) ^ (20 * ((j0 + 1) * k) + 202 * (j0 + 1) * k +
              107 * (j0 + 1) * k) := by rw [← pow_add]
      _ = (2 : ℝ) ^ (329 * (j0 + 1) * k) := by
            congr 1
            ring
  have hpow_to_exp : (2 : ℝ) ^ (329 * (j0 + 1) * k) ≤
      Real.exp (329 * ((j0 : ℝ) + 1) * (k : ℝ)) := by
    have h1 := two_pow_le_exp (329 * (j0 + 1) * k)
    have h2 : ((329 * (j0 + 1) * k : ℕ) : ℝ) =
        329 * ((j0 : ℝ) + 1) * (k : ℝ) := by push_cast; ring
    simpa [h2] using h1
  have hk_exp : 329 * ((j0 : ℝ) + 1) * (k : ℝ) ≤
      2000 * ((m : ℝ) / Λ) * ((j0 : ℝ) + 1) := by
    have hjnonneg : (0 : ℝ) ≤ (j0 : ℝ) + 1 := by positivity
    have h := mul_le_mul_of_nonneg_left hk_le (by positivity : 0 ≤ 329 * ((j0 : ℝ) + 1))
    nlinarith
  calc
    ((j0 + 1 : ℕ) : ℝ) * ((E0.card : ℝ) ^ (k1 m Λ)) *
      (((2 * (16 * m * 2 ^ j0) + 1 : ℕ) : ℝ) ^ (k1 m Λ))
        ≤ (2 : ℝ) ^ (329 * (j0 + 1) * k) := by
          simpa [k] using hprod
    _ ≤ Real.exp (329 * ((j0 : ℝ) + 1) * (k : ℝ)) := hpow_to_exp
    _ ≤ Real.exp (2000 * ((m : ℝ) / Λ) * ((j0 : ℝ) + 1)) := Real.exp_le_exp.mpr hk_exp

lemma Tset_avgSum_le_exp {C0 Λ : ℝ} {m P m' j0 : ℕ} {E0 : Finset ℕ}
    (hC0 : 1 ≤ C0) (hΛ : 10 ^ 30 * C0 ^ 2 ≤ Λ)
    (hmΛ : Λ ≤ (m : ℝ)) (hm : 0 < m) (hm120 : 120 ≤ m)
    (hP32 : (32 : ℝ) ≤ (P : ℝ)) (hPbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (P : ℝ))
    (hP2 : 2 ≤ P)
    (hprime : ∀ p ∈ E0, p.Prime) (hPle : ∀ p ∈ E0, P ≤ p)
    (hNbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (E0.card : ℝ))
    (hT : (E0.card : ℝ) ≤ 2 * (m : ℝ) ^ 2)
    (h2m : 2 * m' ≤ E0.card)
    (hj01 : 1 ≤ j0) (hjeq : j0 = P312III.j0 m)
    (hq : (m : ℝ) / 16 ≤ ((m' / 8 : ℕ) : ℝ))
    (hU : Kcut Λ P m - 1 < P ^ k1 m Λ) :
    (∑ d ∈ (Tset Λ m P j0 E0) \ (smallD Λ m P j0 E0),
      avgPsi m m' E0 d) ≤ Real.exp (-(1 / 50 : ℝ) * (m : ℝ)) := by
  classical
  have hΛpos : 0 < Λ := by nlinarith
  have hcardT := Tset_card_le (Λ := Λ) (m := m) (P := P) (j0 := j0) (E := E0)
    hprime hP2 hPle hU
  have hcount := Tset_count_le_exp (Λ := Λ) (m := m) (P := P) (j0 := j0) (E0 := E0)
    hΛpos (by nlinarith) hmΛ hm hj01 hjeq hT hP2 hprime hPle hU
  have hcount_le : ((Tset Λ m P j0 E0).card : ℝ) ≤
      Real.exp (2000 * ((m : ℝ) / Λ) * ((j0 : ℝ) + 1)) := by
    have hc := hcardT
    have hcR : ((Tset Λ m P j0 E0).card : ℝ) ≤
        (((j0 + 1) * (E0.card ^ k1 m Λ *
          (2 * (16 * m * 2 ^ j0) + 1) ^ k1 m Λ) : ℕ) : ℝ) := by exact_mod_cast hc
    have hcast : (((j0 + 1) * (E0.card ^ k1 m Λ *
          (2 * (16 * m * 2 ^ j0) + 1) ^ k1 m Λ) : ℕ) : ℝ) =
        ((j0 + 1 : ℕ) : ℝ) * ((E0.card : ℝ) ^ (k1 m Λ)) *
          (((2 * (16 * m * 2 ^ j0) + 1 : ℕ) : ℝ) ^ (k1 m Λ)) := by
      push_cast; ring
    exact hcR.trans (hcast.le.trans hcount)
  have hsubsetT : Tset Λ m P j0 E0 ⊆ freqRange m (Kcut Λ P m) := by
    intro d hd
    have hd' := Finset.mem_biUnion.mp hd
    obtain ⟨j, _, hdj⟩ := hd'
    exact (Finset.mem_filter.mp hdj).1
  have hpt : ∀ d ∈ (Tset Λ m P j0 E0) \ (smallD Λ m P j0 E0),
      avgPsi m m' E0 d ≤ (1 / 2 : ℝ) ^ ((j0 + 1) * (m' / 8)) := by
    intro d hd
    have hd' := Finset.mem_sdiff.mp hd
    have hdT := hd'.1
    have hnot := hd'.2
    have hdf : d ∈ freqRange m (Kcut Λ P m) := hsubsetT hdT
    exact avgPsi_not_smallD_le_half_pow (C0 := C0) (Λ := Λ) (m := m) (P := P)
      (m' := m') (j0 := j0) (E0 := E0) (d := d) hC0 hΛ hmΛ hP32 hPbig
      hprime hPle hNbig h2m hdf hnot
  have hsum := sum_le_card_mul (F := (Tset Λ m P j0 E0) \ (smallD Λ m P j0 E0))
    (f := fun d => avgPsi m m' E0 d)
    (W := (1 / 2 : ℝ) ^ ((j0 + 1) * (m' / 8))) hpt
  have hcard_diff : (((Tset Λ m P j0 E0) \ (smallD Λ m P j0 E0)).card : ℝ) ≤
      Real.exp (2000 * ((m : ℝ) / Λ) * ((j0 : ℝ) + 1)) := by
    have h1 : ((Tset Λ m P j0 E0) \ (smallD Λ m P j0 E0)).card ≤
        (Tset Λ m P j0 E0).card := Finset.card_le_card Finset.sdiff_subset
    have h1' : (((Tset Λ m P j0 E0) \ (smallD Λ m P j0 E0)).card : ℝ) ≤
        ((Tset Λ m P j0 E0).card : ℝ) := by exact_mod_cast h1
    exact h1'.trans hcount_le
  have hWnonneg : 0 ≤ (1 / 2 : ℝ) ^ ((j0 + 1) * (m' / 8)) := by positivity
  have hdecay : (1 / 2 : ℝ) ^ ((j0 + 1) * (m' / 8)) ≤
      Real.exp (-((j0 : ℝ) + 1) * (m : ℝ) / 32) := by
    have h1 := half_pow_le_exp (N := (j0 + 1) * (m' / 8))
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hcastN : (((j0 + 1) * (m' / 8) : ℕ) : ℝ) =
        ((j0 : ℝ) + 1) * ((m' / 8 : ℕ) : ℝ) := by push_cast; ring
    rw [hcastN]
    have hqj : ((j0 : ℝ) + 1) * ((m : ℝ) / 16) ≤
        ((j0 : ℝ) + 1) * ((m' / 8 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    nlinarith
  calc
    (∑ d ∈ (Tset Λ m P j0 E0) \ (smallD Λ m P j0 E0),
        avgPsi m m' E0 d)
        ≤ (((Tset Λ m P j0 E0) \ (smallD Λ m P j0 E0)).card : ℝ) *
            (1 / 2 : ℝ) ^ ((j0 + 1) * (m' / 8)) := hsum
    _ ≤ Real.exp (2000 * ((m : ℝ) / Λ) * ((j0 : ℝ) + 1)) *
          Real.exp (-((j0 : ℝ) + 1) * (m : ℝ) / 32) :=
          mul_le_mul hcard_diff hdecay hWnonneg (Real.exp_nonneg _)
    _ = Real.exp (2000 * ((m : ℝ) / Λ) * ((j0 : ℝ) + 1) -
          ((j0 : ℝ) + 1) * (m : ℝ) / 32) := by
          rw [← Real.exp_add]
          congr 1
          ring
    _ ≤ Real.exp (-(1 / 50 : ℝ) * (m : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hΛbig : 2000000 ≤ Λ := by nlinarith
          have hcoef : 2000 / Λ ≤ 1 / 1000 := by
            rw [div_le_div_iff₀ hΛpos (by norm_num)]
            nlinarith
          have hmR : (0 : ℝ) ≤ (m : ℝ) := by positivity
          have hjR : (0 : ℝ) ≤ (j0 : ℝ) + 1 := by positivity
          have hmul := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hmR hjR)
          have heq1 : 2000 * ((m : ℝ) / Λ) * ((j0 : ℝ) + 1) =
              (((j0 : ℝ) + 1) * (m : ℝ)) * (2000 / Λ) := by
            field_simp [hΛpos.ne']
          rw [heq1]
          nlinarith

lemma Kcut_sub_one_lt_P_pow_k1 {Λ : ℝ} {P m : ℕ}
    (hΛ : 0 < Λ) (hmΛ : Λ ≤ (m : ℝ)) (hP2 : 2 ≤ P) :
    Kcut Λ P m - 1 < P ^ k1 m Λ := by
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hPgt1 : (1 : ℝ) < (P : ℝ) := by exact_mod_cast (show 1 < P by omega)
  have hu1 : (1 : ℝ) ≤ (m : ℝ) / Λ := by
    rw [le_div_iff₀ hΛ]; simpa using hmΛ
  have hk1_ge : 5 * ((m : ℝ) / Λ) ≤ (k1 m Λ : ℝ) := Nat.le_ceil _
  have h3lt : 3 * ((m : ℝ) / Λ) < (k1 m Λ : ℝ) := by
    have hpos : 0 < (m : ℝ) / Λ := by linarith
    nlinarith
  have hrpow_lt : (P : ℝ) ^ (3 * ((m : ℝ) / Λ)) < (P : ℝ) ^ (k1 m Λ : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hPgt1 h3lt
  have hK_le : (Kcut Λ P m : ℝ) ≤ (P : ℝ) ^ (3 * ((m : ℝ) / Λ)) := by
    dsimp [Kcut, Usmall]
    exact Nat.floor_le (Real.rpow_nonneg hPpos.le _)
  have hKlt_real : (Kcut Λ P m : ℝ) < ((P ^ k1 m Λ : ℕ) : ℝ) := by
    calc
      (Kcut Λ P m : ℝ) ≤ (P : ℝ) ^ (3 * ((m : ℝ) / Λ)) := hK_le
      _ < (P : ℝ) ^ (k1 m Λ : ℝ) := hrpow_lt
      _ = ((P ^ k1 m Λ : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
  have hKlt : Kcut Λ P m < P ^ k1 m Λ := by exact_mod_cast hKlt_real
  have hpowpos : 0 < P ^ k1 m Λ := pow_pos (by omega) _
  omega

lemma Usmall_ge_16m {C0 Λ : ℝ} {m P : ℕ}
    (hC0 : 1 ≤ C0) (hΛ : 10 ^ 30 * C0 ^ 2 ≤ Λ) (hmΛ : Λ ≤ (m : ℝ))
    (hPbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (P : ℝ))
    (hmC : (16 * C0 ^ 2 : ℝ) ≤ (m : ℝ)) :
    16 * (m : ℝ) ≤ Usmall Λ P m := by
  have hΛpos : 0 < Λ := by nlinarith
  have hmpos : 0 < (m : ℝ) := by
    have hC0pos : 0 < C0 := by linarith
    have hC0sq : 0 < C0 ^ 2 := by positivity
    nlinarith [sq_nonneg C0, hC0]
  have hC0pos : 0 < C0 := by linarith
  have hC0sqpos : 0 < C0 ^ 2 := by positivity
  have hm_ge16 : (16 : ℝ) ≤ (m : ℝ) := by
    nlinarith [hmC, hC0, sq_nonneg C0]
  have hratio : (16 : ℝ) ≤ (m : ℝ) / C0 ^ 2 := by
    rw [le_div_iff₀ hC0sqpos]
    nlinarith [hmC]
  have hPge16 : (16 : ℝ) ≤ (P : ℝ) := by
    calc
      (16 : ℝ) ≤ (m : ℝ) := hm_ge16
      _ ≤ (m : ℝ) * ((m : ℝ) / C0 ^ 2) := by
            exact le_mul_of_one_le_right hmpos.le (by linarith)
      _ = (m : ℝ) ^ 2 / C0 ^ 2 := by field_simp
      _ ≤ (P : ℝ) := hPbig
  have hPpos : (0 : ℝ) < (P : ℝ) := by linarith
  have hPgt1 : (1 : ℝ) < (P : ℝ) := by linarith
  have hu1 : (1 : ℝ) ≤ (m : ℝ) / Λ := by
    rw [le_div_iff₀ hΛpos]; simpa using hmΛ
  have hP3_le : (P : ℝ) ^ (3 * (1 : ℝ)) ≤
      (P : ℝ) ^ (3 * ((m : ℝ) / Λ)) :=
    Real.rpow_le_rpow_of_exponent_le hPgt1.le (by nlinarith)
  have hPcube : (P : ℝ) ^ (3 * (1 : ℝ)) = (P : ℝ) ^ 3 := by
    rw [show (3 * (1 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hPcube_ge : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (P : ℝ) ^ 3 := by
    have h1 : (P : ℝ) ^ 1 ≤ (P : ℝ) ^ 3 := by
      apply pow_le_pow_right₀ hPgt1.le
      norm_num
    have hcast : (P : ℝ) ^ 1 = (P : ℝ) := pow_one _
    linarith
  have hmul : (16 : ℝ) * (m : ℝ) ≤ (m : ℝ) ^ 2 / C0 ^ 2 := by
    rw [le_div_iff₀ hC0sqpos]
    calc
      16 * (m : ℝ) * C0 ^ 2 = (m : ℝ) * (16 * C0 ^ 2) := by ring
      _ ≤ (m : ℝ) * (m : ℝ) := by
            exact mul_le_mul_of_nonneg_left hmC hmpos.le
      _ = (m : ℝ) ^ 2 := by ring
  dsimp [Usmall]
  calc
    16 * (m : ℝ) ≤ (m : ℝ) ^ 2 / C0 ^ 2 := hmul
    _ ≤ (P : ℝ) ^ 3 := hPcube_ge
    _ = (P : ℝ) ^ (3 * (1 : ℝ)) := hPcube.symm
    _ ≤ (P : ℝ) ^ (3 * ((m : ℝ) / Λ)) := hP3_le

lemma j0_le_Jcut {C0 : ℝ} {m P : ℕ}
    (hC0 : 1 ≤ C0) (hm : 0 < m)
    (hPbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (P : ℝ))
    (hmC : (2 ^ (100 : ℕ) * C0 ^ 2 : ℝ) ≤ (m : ℝ)) :
    P312III.j0 m ≤ Jcut P := by
  have hmCpos : 0 < C0 ^ 2 := by
    have : 0 < C0 := by linarith
    positivity
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hPge : (2 : ℝ) ^ (100 : ℕ) * (m : ℝ) ≤ (P : ℝ) := by
    have h2mC : (2 : ℝ) ^ (100 : ℕ) * C0 ^ 2 ≤ (m : ℝ) := hmC
    calc
      (2 : ℝ) ^ (100 : ℕ) * (m : ℝ)
          = ((2 : ℝ) ^ (100 : ℕ) * C0 ^ 2) * (m : ℝ) / C0 ^ 2 := by
              field_simp [hmCpos.ne']
      _ ≤ (m : ℝ) * (m : ℝ) / C0 ^ 2 := by
            apply div_le_div_of_nonneg_right _ hmCpos.le
            exact mul_le_mul_of_nonneg_right h2mC hm_posR.le
      _ = (m : ℝ) ^ 2 / C0 ^ 2 := by ring
      _ ≤ (P : ℝ) := hPbig
  have hpow2j0 : (2 : ℕ) ^ (100 * P312III.j0 m) ≤ m := by
    dsimp [P312III.j0]
    have hdiv := Nat.div_add_mod (Nat.log 2 m) 100
    have hmod := Nat.mod_lt (Nat.log 2 m) (by norm_num : 0 < 100)
    have hlelog : 100 * (Nat.log 2 m / 100) ≤ Nat.log 2 m := by omega
    have hpow_le : (2 : ℕ) ^ (100 * (Nat.log 2 m / 100)) ≤
        (2 : ℕ) ^ (Nat.log 2 m) :=
      Nat.pow_le_pow_right (by norm_num) hlelog
    exact hpow_le.trans (two_pow_log_le_self hm)
  have hpow_le_P_nat : (2 : ℕ) ^ (100 * (P312III.j0 m + 1)) ≤ P := by
    rw [show 100 * (P312III.j0 m + 1) = 100 + 100 * P312III.j0 m by ring, pow_add]
    have hreal : (((2 : ℕ) ^ 100 * (2 : ℕ) ^ (100 * P312III.j0 m) : ℕ) : ℝ) ≤ (P : ℝ) := by
      have h2 : (((2 : ℕ) ^ 100 : ℕ) : ℝ) = (2 : ℝ) ^ (100 : ℕ) := by push_cast; ring
      have h1' : (((2 : ℕ) ^ (100 * P312III.j0 m) : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast hpow2j0
      rw [Nat.cast_mul, h2]
      calc
        (2 : ℝ) ^ (100 : ℕ) * (((2 : ℕ) ^ (100 * P312III.j0 m) : ℕ) : ℝ)
            ≤ (2 : ℝ) ^ (100 : ℕ) * (m : ℝ) :=
              mul_le_mul_of_nonneg_left h1' (by positivity)
        _ ≤ (P : ℝ) := hPge
    exact_mod_cast hreal
  have hlog_le : 100 * (P312III.j0 m + 1) ≤ Nat.log 2 P :=
    Nat.le_log_of_pow_le (by norm_num : 1 < 2) hpow_le_P_nat
  dsimp [Jcut]
  omega

lemma smallD_subset_freqRange (Λ : ℝ) (m P j : ℕ) (E0 : Finset ℕ) :
    smallD Λ m P j E0 ⊆ freqRange m (Kcut Λ P m) := Finset.filter_subset _ _

lemma Tset_subset_freqRange (Λ : ℝ) (m P j0 : ℕ) (E0 : Finset ℕ) :
    Tset Λ m P j0 E0 ⊆ freqRange m (Kcut Λ P m) := by
  intro d hd
  have hd' := Finset.mem_biUnion.mp hd
  obtain ⟨j, _, hdj⟩ := hd'
  exact (Finset.mem_filter.mp hdj).1

lemma freqRange_sum_decomp (Λ : ℝ) (m P j0 : ℕ) (E0 : Finset ℕ) (g : ℤ → ℝ) :
    (∑ d ∈ freqRange m (Kcut Λ P m), g d) =
      (∑ d ∈ smallD Λ m P j0 E0, g d) +
      (∑ d ∈ (Tset Λ m P j0 E0) \ (smallD Λ m P j0 E0), g d) +
      (∑ d ∈ Rset Λ m P j0 E0, g d) := by
  classical
  let F := freqRange m (Kcut Λ P m)
  let A := smallD Λ m P j0 E0
  let T := Tset Λ m P j0 E0
  have hA : A ⊆ F := smallD_subset_freqRange Λ m P j0 E0
  have hT : T ⊆ F := Tset_subset_freqRange Λ m P j0 E0
  have h1 := Finset.sum_filter_add_sum_filter_not F (fun d => d ∈ A) g
  have hFA : F.filter (fun d => d ∈ A) = A := by
    ext d
    simp only [Finset.mem_filter]
    constructor
    · intro h; exact h.2
    · intro hd; exact ⟨hA hd, hd⟩
  let F1 := F.filter (fun d => ¬ d ∈ A)
  have h2 := Finset.sum_filter_add_sum_filter_not F1 (fun d => d ∈ T) g
  have hFT : F1.filter (fun d => d ∈ T) = T \ A := by
    ext d
    constructor
    · intro hd
      have hd1 := Finset.mem_filter.mp hd
      have hdT := hd1.2
      have hF1m := Finset.mem_filter.mp hd1.1
      exact Finset.mem_sdiff.mpr ⟨hdT, hF1m.2⟩
    · intro hd
      have hd' := Finset.mem_sdiff.mp hd
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hT hd'.1, hd'.2⟩, hd'.1⟩
  have hFR : F1.filter (fun d => ¬ d ∈ T) = Rset Λ m P j0 E0 := by
    ext d
    constructor
    · intro hd
      have hd1 := Finset.mem_filter.mp hd
      have hF1m := Finset.mem_filter.mp hd1.1
      exact Finset.mem_filter.mpr ⟨hF1m.1, ⟨hF1m.2, hd1.2⟩⟩
    · intro hd
      have hd' := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hd'.1, hd'.2.1⟩, hd'.2.2⟩
  have hFsum : (∑ d ∈ F, g d) =
      (∑ d ∈ F.filter (fun d => d ∈ A), g d) +
      (∑ d ∈ F.filter (fun d => ¬ d ∈ A), g d) := h1.symm
  have hF1sum : (∑ d ∈ F1, g d) =
      (∑ d ∈ F1.filter (fun d => d ∈ T), g d) +
      (∑ d ∈ F1.filter (fun d => ¬ d ∈ T), g d) := h2.symm
  calc
    (∑ d ∈ freqRange m (Kcut Λ P m), g d) = ∑ d ∈ F, g d := rfl
    _ = (∑ d ∈ F.filter (fun d => d ∈ A), g d) +
          (∑ d ∈ F1, g d) := by rw [hFsum]
    _ = (∑ d ∈ A, g d) +
          ((∑ d ∈ F1.filter (fun d => d ∈ T), g d) +
           (∑ d ∈ F1.filter (fun d => ¬ d ∈ T), g d)) := by rw [hF1sum, hFA]
    _ = (∑ d ∈ A, g d) + (∑ d ∈ T \ A, g d) +
          (∑ d ∈ Rset Λ m P j0 E0, g d) := by
          rw [hFT, hFR]
          ring

lemma expected_freqSum_le {C0 Λ : ℝ} {m P m' : ℕ} {E0 : Finset ℕ}
    (hC0 : 1 ≤ C0) (hΛ : 10 ^ 30 * C0 ^ 2 ≤ Λ)
    (hmΛ : Λ ≤ (m : ℝ)) (hm : 0 < m)
    (hmC : (2 ^ (100 : ℕ) * C0 ^ 2 : ℝ) ≤ (m : ℝ))
    (hPbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (P : ℝ))
    (hprime : ∀ p ∈ E0, p.Prime) (hPle : ∀ p ∈ E0, P ≤ p)
    (hNbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (E0.card : ℝ))
    (hT : (E0.card : ℝ) ≤ 2 * (m : ℝ) ^ 2)
    (h2m : 2 * m' ≤ E0.card)
    (hmlo : (3 / 4 : ℝ) * (m : ℝ) ≤ (m' : ℝ))
    (hm'le : m' ≤ m)
    (hcardD : ∀ j, j ≤ P312III.j0 m →
      ((smallD Λ m P j E0).card : ℝ) ≤
        Real.exp (1000 * ((m : ℝ) / Λ) * (1 + (j : ℝ)))) :
    (1 / ((injSamples E0 m').card : ℝ)) *
      (∑ f ∈ injSamples E0 m',
        ∑ d ∈ freqRange m (Kcut Λ P m), psi m (Finset.univ.image f) d)
      ≤ Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) := by
  classical
  have hC0pos : 0 < C0 := by linarith
  have hC0sq1 : (1 : ℝ) ≤ C0 ^ 2 := by
    nlinarith [sq_nonneg (C0 - 1), hC0]
  have hΛpos : 0 < Λ := by nlinarith
  have h2real : (2 : ℝ) ^ (100 : ℕ) ≤ (m : ℝ) := by
    have hmul : (2 : ℝ) ^ (100 : ℕ) * 1 ≤ (2 : ℝ) ^ (100 : ℕ) * C0 ^ 2 :=
      mul_le_mul_of_nonneg_left hC0sq1 (by positivity)
    linarith [hmC]
  have h2nat : (2 : ℕ) ^ (100 : ℕ) ≤ m := by
    have hcast : (((2 : ℕ) ^ (100 : ℕ) : ℕ) : ℝ) = (2 : ℝ) ^ (100 : ℕ) := by
      push_cast; ring
    rw [← hcast] at h2real
    exact_mod_cast h2real
  have hm_ge32 : (32 : ℝ) ≤ (m : ℝ) := by
    have h32 : (32 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
    linarith
  have hm600 : 600 ≤ m := by
    have h600 : (600 : ℝ) ≤ (m : ℝ) := by
      have h2' : (600 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
      linarith
    exact_mod_cast h600
  have hm120 : 120 ≤ m := by omega
  have hm20 : 20 ≤ m := by omega
  have hP32 : (32 : ℝ) ≤ (P : ℝ) := by
    have hmdiv : (32 : ℝ) ≤ (m : ℝ) / C0 ^ 2 := by
      have hC0sqpos : 0 < C0 ^ 2 := by positivity
      rw [le_div_iff₀ hC0sqpos]
      nlinarith [show (32 * C0 ^ 2 : ℝ) ≤ (m : ℝ) from by
        have h32c : (32 * C0 ^ 2 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) * C0 ^ 2 := by
          have : (32 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
          exact mul_le_mul_of_nonneg_right this (by positivity)
        linarith [hmC]]
    calc
      (32 : ℝ) ≤ (m : ℝ) := hm_ge32
      _ ≤ (m : ℝ) * ((m : ℝ) / C0 ^ 2) := by
            exact le_mul_of_one_le_right (by linarith) (by linarith)
      _ = (m : ℝ) ^ 2 / C0 ^ 2 := by field_simp
      _ ≤ (P : ℝ) := hPbig
  have hP2 : 2 ≤ P := by
    have hP2R : (2 : ℝ) ≤ (P : ℝ) := by linarith
    exact_mod_cast hP2R
  have hUge : 16 * (m : ℝ) ≤ Usmall Λ P m := by
    apply Usmall_ge_16m (C0 := C0) (Λ := Λ) (m := m) (P := P) hC0 hΛ hmΛ hPbig
    have h16 : (16 * C0 ^ 2 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) * C0 ^ 2 := by
      have : (16 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
      exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith [hmC]
  have hUsmall : 1 ≤ Usmall Λ P m := by linarith
  have hU : Kcut Λ P m - 1 < P ^ k1 m Λ :=
    Kcut_sub_one_lt_P_pow_k1 hΛpos hmΛ hP2
  have hk1pos : 1 ≤ k1 m Λ := one_le_k1 hΛpos hmΛ
  have hk_le_m1000 : (k1 m Λ : ℝ) ≤ (m : ℝ) / 1000 := by
    have hk_le6 : (k1 m Λ : ℝ) ≤ 6 * ((m : ℝ) / Λ) := k1_le_six_u hΛpos hmΛ
    have hΛbig6 : (6000 : ℝ) ≤ Λ := by nlinarith [hC0, hΛ]
    have hdiv6 : 6 / Λ ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ hΛpos (by norm_num)]
      nlinarith
    have hmR : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have hrew : 6 * ((m : ℝ) / Λ) = (m : ℝ) * (6 / Λ) := by field_simp
    calc
      (k1 m Λ : ℝ) ≤ 6 * ((m : ℝ) / Λ) := hk_le6
      _ = (m : ℝ) * (6 / Λ) := hrew
      _ ≤ (m : ℝ) * (1 / 1000) := mul_le_mul_of_nonneg_left hdiv6 hmR
      _ = (m : ℝ) / 1000 := by ring
  have hq : (m : ℝ) / 16 ≤ ((m' / 8 : ℕ) : ℝ) := by
    have hdiv := Nat.div_add_mod m' 8
    have hmod := Nat.mod_lt m' (by norm_num : 0 < 8)
    have hm'eq : (m' : ℝ) = 8 * ((m' / 8 : ℕ) : ℝ) + ((m' % 8 : ℕ) : ℝ) := by
      have hcast : ((m' : ℕ) : ℝ) = ((8 * (m' / 8) + m' % 8 : ℕ) : ℝ) := by rw [hdiv]
      push_cast at hcast
      linarith [hcast]
    have hmodR : ((m' % 8 : ℕ) : ℝ) ≤ 7 := by
      have hlt : ((m' % 8 : ℕ) : ℝ) < 8 := by exact_mod_cast hmod
      have hint : (((m' % 8 : ℕ) : ℝ) + 1 ≤ 8) := by
        have : (m' % 8 : ℕ) + 1 ≤ 8 := hmod
        exact_mod_cast this
      linarith
    have hbound : (m' : ℝ) / 8 ≤ ((m' / 8 : ℕ) : ℝ) + 1 := by
      nlinarith [hm'eq, hmodR]
    have hq_ge : 3 * (m : ℝ) / 32 - 1 ≤ ((m' / 8 : ℕ) : ℝ) := by
      nlinarith [hmlo, hbound]
    have h32 : (1 : ℝ) ≤ (m : ℝ) / 32 := by linarith
    nlinarith [hq_ge, h32]
  have hk1_le_m'R : (k1 m Λ : ℝ) ≤ (m' : ℝ) := by
    have : (m : ℝ) / 1000 ≤ (m' : ℝ) := by nlinarith [hmlo, hm_ge32]
    exact hk_le_m1000.trans this
  have hk1S : k1 m Λ ≤ m' := by exact_mod_cast hk1_le_m'R
  have hL : (m : ℝ) ≤ 2 * ((m' - k1 m Λ + 1 : ℕ) : ℝ) := by
    have hcastL : ((m' - k1 m Λ + 1 : ℕ) : ℝ) =
        (m' : ℝ) - (k1 m Λ : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hk1S, Nat.cast_one]
    rw [hcastL]
    nlinarith [hmlo, hk_le_m1000, hm_ge32]
  have hj01 : 1 ≤ P312III.j0 m := by
    have hlog : 100 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2nat
    dsimp [P312III.j0]
    omega
  have hJ0 : P312III.j0 m ≤ Jcut P :=
    j0_le_Jcut (C0 := C0) (m := m) (P := P) hC0 hm hPbig hmC
  let J := Jcut P
  let A := smallD Λ m P (P312III.j0 m) E0
  let T := Tset Λ m P (P312III.j0 m) E0
  let R := Rset Λ m P (P312III.j0 m) E0
  let C : ℝ := ((injSamples E0 m').card : ℝ)
  have hEpos : 0 < E0.card := by
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
    have hm2pos : 0 < (m : ℝ) ^ 2 / C0 ^ 2 := by positivity
    exact_mod_cast (lt_of_lt_of_le hm2pos hNbig)
  have hCnat : 0 < (injSamples E0 m').card :=
    injSamples_card_pos_of_two_mul_le E0 m' hEpos h2m
  have hCpos : 0 < C := by dsimp [C]; exact_mod_cast hCnat
  have hsmall := smallD_avgSum_le_exp (C0 := C0) (Λ := Λ) (m := m) (P := P)
    (m' := m') (E0 := E0) hC0 hΛ hmΛ hm hm120 hP32 hPbig hprime hPle hNbig
    hUge h2m hq (by
      intro j hj
      exact hcardD j hj)
  have hTle := Tset_avgSum_le_exp (C0 := C0) (Λ := Λ) (m := m) (P := P)
    (m' := m') (j0 := P312III.j0 m) (E0 := E0) hC0 hΛ hmΛ hm hm120 hP32 hPbig hP2
    hprime hPle hNbig hT h2m hj01 rfl hq hU
  have hRavg : (∑ d ∈ R, avgPsi m m' E0 d) ≤ Real.exp (-(1 / 5 : ℝ) * (m : ℝ)) := by
    have heq := (avg_sum_eq_sum_avgPsi m m' E0 R).symm
    rw [show (∑ d ∈ R, avgPsi m m' E0 d) =
        (1 / C) * (∑ f ∈ injSamples E0 m', ∑ d ∈ R, psi m (Finset.univ.image f) d) by
      simpa [C] using heq]
    have hinner : ∀ f ∈ injSamples E0 m',
        (∑ d ∈ R, psi m (Finset.univ.image f) d) ≤ Real.exp (-(1 / 5 : ℝ) * (m : ℝ)) := by
      intro f hf
      let S := Finset.univ.image f
      have hinj : Function.Injective f := (mem_injSamples_iff.mp hf).2
      have hfE : ∀ i, f i ∈ E0 := (mem_injSamples_iff.mp hf).1
      have hScard : S.card = m' := by
        dsimp [S]
        rw [Finset.card_image_of_injective Finset.univ hinj]
        simp
      have hsub : S ⊆ E0 := by
        intro p hp
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        exact hfE i
      have hScardR : (S.card : ℝ) ≤ (m : ℝ) := by
        rw [hScard]; exact_mod_cast hm'le
      have hk1S' : k1 m Λ ≤ S.card := by rw [hScard]; exact hk1S
      have hL' : (m : ℝ) ≤ 2 * ((S.card - k1 m Λ + 1 : ℕ) : ℝ) := by
        rw [hScard]; exact hL
      have := R_sum_le_exp (Λ := Λ) (m := m) (P := P) (J := J) (E0 := E0) (S := S)
        hΛpos (by nlinarith) hmΛ hm hm20 hP2 hprime hPle hsub hUsmall hU hk1pos
        hk1S' rfl hJ0 hScardR hL'
      simpa [R] using this
    have hsumle : (∑ f ∈ injSamples E0 m',
        ∑ d ∈ R, psi m (Finset.univ.image f) d) ≤
        C * Real.exp (-(1 / 5 : ℝ) * (m : ℝ)) := by
      calc
        (∑ f ∈ injSamples E0 m',
            ∑ d ∈ R, psi m (Finset.univ.image f) d)
            ≤ ∑ _f ∈ injSamples E0 m', Real.exp (-(1 / 5 : ℝ) * (m : ℝ)) :=
              Finset.sum_le_sum hinner
        _ = ((injSamples E0 m').card : ℝ) * Real.exp (-(1 / 5 : ℝ) * (m : ℝ)) := by simp
        _ = C * Real.exp (-(1 / 5 : ℝ) * (m : ℝ)) := rfl
    calc
      (1 / C) * (∑ f ∈ injSamples E0 m',
          ∑ d ∈ R, psi m (Finset.univ.image f) d)
          ≤ (1 / C) * (C * Real.exp (-(1 / 5 : ℝ) * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hsumle (by positivity)
      _ = Real.exp (-(1 / 5 : ℝ) * (m : ℝ)) := by field_simp [hCpos.ne']
  have havg_eq := avg_sum_eq_sum_avgPsi m m' E0 (freqRange m (Kcut Λ P m))
  have hdecomp := freqRange_sum_decomp Λ m P (P312III.j0 m) E0
    (fun d => avgPsi m m' E0 d)
  have htotal : (∑ d ∈ freqRange m (Kcut Λ P m), avgPsi m m' E0 d) ≤
      Real.exp (-(1 / 50 : ℝ) * (m : ℝ)) +
      Real.exp (-(1 / 50 : ℝ) * (m : ℝ)) +
      Real.exp (-(1 / 5 : ℝ) * (m : ℝ)) := by
    rw [hdecomp]
    exact add_le_add (add_le_add hsmall hTle) hRavg
  have hfinal_le : Real.exp (-(1 / 50 : ℝ) * (m : ℝ)) +
      Real.exp (-(1 / 50 : ℝ) * (m : ℝ)) +
      Real.exp (-(1 / 5 : ℝ) * (m : ℝ)) ≤
      Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) := by
    have hm600R : (600 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm600
    have hexp3 : (3 : ℝ) ≤ Real.exp ((m : ℝ) / 100) := by
      have h := Real.add_one_le_exp ((m : ℝ) / 100)
      linarith
    have hsmall_step : Real.exp (-(1 / 5 : ℝ) * (m : ℝ)) ≤
        Real.exp (-(1 / 50 : ℝ) * (m : ℝ)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    calc
      Real.exp (-(1 / 50 : ℝ) * (m : ℝ)) +
          Real.exp (-(1 / 50 : ℝ) * (m : ℝ)) +
          Real.exp (-(1 / 5 : ℝ) * (m : ℝ))
          ≤ 3 * Real.exp (-(1 / 50 : ℝ) * (m : ℝ)) := by linarith
      _ ≤ Real.exp ((m : ℝ) / 100) * Real.exp (-(1 / 50 : ℝ) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hexp3 (Real.exp_nonneg _)
      _ = Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) := by
            rw [← Real.exp_add]
            congr 1
            ring
  calc
    (1 / ((injSamples E0 m').card : ℝ)) *
      (∑ f ∈ injSamples E0 m',
        ∑ d ∈ freqRange m (Kcut Λ P m), psi m (Finset.univ.image f) d)
        = ∑ d ∈ freqRange m (Kcut Λ P m), avgPsi m m' E0 d := by
          simpa using havg_eq
    _ ≤ Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) := htotal.trans hfinal_le

end

end P312III
