import P312III.Thm4Configs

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

open Finset

noncomputable section

/-- The numerator `k = Q_U s(d) = ∑_{p∈U} (Q_U/p) d_p` as an integer. -/
def intRecipNum (U : Finset ℕ) (d : ℕ → ℤ) : ℤ :=
  ∑ p ∈ U, ((∏ q ∈ U.erase p, q : ℕ) : ℤ) * d p

lemma int_abs_cast_real_eq_natAbs (z : ℤ) :
    |((z : ℤ) : ℝ)| = ((z.natAbs : ℕ) : ℝ) := by
  by_cases hz : 0 ≤ z
  · have hzZ : z = (z.natAbs : ℤ) := by
      have h := int_abs_eq_natAbs z
      rwa [abs_of_nonneg hz] at h
    have hzR : ((z : ℤ) : ℝ) = ((z.natAbs : ℕ) : ℝ) := by
      rw [hzZ]; simp
    rw [hzR, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((z.natAbs : ℕ) : ℝ))]
  · have hzneg : z < 0 := lt_of_not_ge hz
    have hzZ : z = -((z.natAbs : ℕ) : ℤ) := by
      have h := int_abs_eq_natAbs z
      rw [abs_of_neg hzneg] at h
      linarith
    have hzR : ((z : ℤ) : ℝ) = -((z.natAbs : ℕ) : ℝ) := by
      rw [hzZ]; simp
    rw [hzR, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((z.natAbs : ℕ) : ℝ))]

lemma intRecipNum_cast_real {U : Finset ℕ} {d : ℕ → ℤ}
    (hprime : ∀ p ∈ U, p.Prime) :
    ((intRecipNum U d : ℤ) : ℝ) = (∏ q ∈ U, q : ℕ) * recipSumInt U d := by
  classical
  unfold intRecipNum recipSumInt
  rw [Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hpp : p.Prime := hprime p hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
  have hQZ : (((∏ q ∈ U, q : ℕ) : ℝ)) = (p : ℝ) * ((∏ q ∈ U.erase p, q : ℕ) : ℝ) := by
    have hQ : (∏ q ∈ U, q : ℕ) = (∏ q ∈ U.erase p, q : ℕ) * p :=
      (Finset.prod_erase_mul U (fun q => q) hp).symm
    rw [hQ]
    push_cast
    ring
  rw [hQZ]
  have hcast : ((d p : ℤ) : ℝ) = (d p : ℝ) := by simp
  rw [hcast]
  push_cast
  field_simp [ne_of_gt hp_pos]

/-- Modulo a prime `p ∈ U`, only the `p`-th summand of `intRecipNum` survives. -/
lemma intRecipNum_zmod_single {U : Finset ℕ} {d : ℕ → ℤ} {p : ℕ} (hp : p ∈ U) :
    ((intRecipNum U d : ℤ) : ZMod p) =
      ((∏ q ∈ U.erase p, q : ℕ) : ZMod p) * (d p : ZMod p) := by
  classical
  unfold intRecipNum
  rw [Int.cast_sum]
  rw [Finset.sum_eq_single p]
  · push_cast
    ring
  · intro q hq hqp
    simp only [Int.cast_mul, Int.cast_natCast]
    have hfactor : (((∏ r ∈ U.erase q, r : ℕ) : ZMod p)) = 0 := by
      rw [Nat.cast_prod]
      have hmem : p ∈ U.erase q := by
        rw [Finset.mem_erase]
        exact ⟨Ne.symm hqp, hp⟩
      exact Finset.prod_eq_zero hmem (by simp)
    rw [hfactor, zero_mul]
  · intro hnot
    exact absurd hp hnot

/-- The erased product is a unit modulo `p`. -/
lemma prod_erase_natCast_ne_zero {U : Finset ℕ} {p : ℕ}
    (hUprime : ∀ q ∈ U, q.Prime) (hpU : p ∈ U) :
    (((∏ q ∈ U.erase p, q : ℕ) : ZMod p)) ≠ 0 := by
  classical
  have hpp : p.Prime := hUprime p hpU
  letI : Fact p.Prime := ⟨hpp⟩
  rw [Nat.cast_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro q hq
  have hqmem := Finset.mem_erase.mp hq
  have hqp : q.Prime := hUprime q hqmem.2
  intro hzero
  have hdvd : (p : ℤ) ∣ (q : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (q : ℤ) p).mp (by simpa using hzero)
  have hdvd' : p ∣ q := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using this
  rcases hqp.eq_one_or_self_of_dvd p hdvd' with hp1 | hpq
  · have h2 := hpp.two_le
    omega
  · exact hqmem.1 hpq.symm

lemma prime_dvd_finset_prod_iff {p : ℕ} (hp : p.Prime) (B : Finset ℕ) :
    p ∣ ∏ q ∈ B, q ↔ ∃ q ∈ B, p ∣ q := by
  classical
  induction B using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      constructor
      · intro h
        exfalso
        have hle : p ≤ 1 := Nat.le_of_dvd (by norm_num) h
        have hp2 : 2 ≤ p := hp.two_le
        omega
      · rintro ⟨q, hq, _⟩
        simp at hq
  | insert a r ha ih =>
      rw [Finset.prod_insert ha, hp.dvd_mul]
      constructor
      · rintro (hpa | hpr)
        · exact ⟨a, Finset.mem_insert_self a r, hpa⟩
        · rcases ih.mp hpr with ⟨q, hq, hpq⟩
          exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩
      · rintro ⟨q, hq, hpq⟩
        rw [Finset.mem_insert] at hq
        rcases hq with rfl | hq'
        · exact Or.inl hpq
        · exact Or.inr (ih.mpr ⟨q, hq', hpq⟩)

/-- Product of an injective family of primes is injective on subsets. -/
lemma prod_primes_inj {F : Finset ℕ} (hFp : ∀ p ∈ F, p.Prime)
    {S T : Finset ℕ} (hS : S ⊆ F) (hT : T ⊆ F)
    (hprod : (∏ p ∈ S, p) = (∏ p ∈ T, p)) : S = T := by
  classical
  ext p
  constructor
  · intro hpS
    have hpp : p.Prime := hFp p (hS hpS)
    have hd1 : p ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem (fun q => q) hpS
    rw [hprod] at hd1
    rcases (prime_dvd_finset_prod_iff hpp T).mp hd1 with ⟨q, hqT, hpq⟩
    have hqp : q.Prime := hFp q (hT hqT)
    rcases hqp.eq_one_or_self_of_dvd p hpq with hp1 | hpq'
    · have hp2 : 2 ≤ p := hpp.two_le
      omega
    · rw [hpq']; exact hqT
  · intro hpT
    have hpp : p.Prime := hFp p (hT hpT)
    have hd1 : p ∣ ∏ q ∈ T, q := Finset.dvd_prod_of_mem (fun q => q) hpT
    rw [← hprod] at hd1
    rcases (prime_dvd_finset_prod_iff hpp S).mp hd1 with ⟨q, hqS, hpq⟩
    have hqp : q.Prime := hFp q (hS hqS)
    rcases hqp.eq_one_or_self_of_dvd p hpq with hp1 | hpq'
    · have hp2 : 2 ≤ p := hpp.two_le
      omega
    · rw [hpq']; exact hqS

lemma erase_prod_eq_mul_sdiff {S U : Finset ℕ} (hSU : S ⊆ U) {p : ℕ} (hp : p ∈ S) :
    (∏ r ∈ U.erase p, r) = (∏ r ∈ S.erase p, r) * (∏ r ∈ U \ S, r) := by
  classical
  have hsub : S.erase p ⊆ U.erase p := by
    intro x hx
    rw [Finset.mem_erase] at hx ⊢
    exact ⟨hx.1, hSU hx.2⟩
  have hdiff : U.erase p \ S.erase p = U \ S := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hxp, hxU⟩, hnot⟩
      exact ⟨hxU, fun hxS => hnot ⟨hxp, hxS⟩⟩
    · rintro ⟨hxU, hxnotS⟩
      refine ⟨⟨?_, hxU⟩, ?_⟩
      · intro hxp
        apply hxnotS
        rw [hxp]
        exact hp
      · intro hx
        exact hxnotS hx.2
  have hsplit := Finset.prod_sdiff (s₁ := S.erase p) (s₂ := U.erase p)
    (f := fun x : ℕ => x) hsub
  rw [hdiff] at hsplit
  rw [mul_comm]
  exact hsplit.symm

lemma int_eq_zero_of_abs_lt_prime_dvd {p : ℕ} {z : ℤ} (hp : p.Prime)
    (habs : |z| < (p : ℤ)) (hdvd : (p : ℤ) ∣ z) : z = 0 := by
  by_contra hne
  have hnatdvd : p ∣ z.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using this
  have hle : p ≤ z.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hnatdvd
  have habs_nat : (z.natAbs : ℤ) = |z| := (int_abs_eq_natAbs z).symm
  have hleZ : (p : ℤ) ≤ |z| := by
    rw [← habs_nat]
    exact_mod_cast hle
  linarith

lemma exists_primitive_pair {k k' : ℤ} (hk : k ≠ 0) (hk' : k' ≠ 0) :
    ∃ a a' ℓ : ℤ, 0 < a ∧ Nat.Coprime a.natAbs a'.natAbs ∧ ℓ ≠ 0 ∧
      k = ℓ * a ∧ k' = ℓ * a' := by
  have hgcd_pos : 0 < Int.gcd k k' := by
    rw [Int.gcd_def]
    exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hk)
  rcases Int.exists_gcd_one' (m := k) (n := k') hgcd_pos with
    ⟨g, b, b', hgpos, hgcd, hk_eq, hk'_eq⟩
  have hg_ne : (g : ℤ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  have hb_ne : b ≠ 0 := by
    intro hb0
    apply hk
    rw [hk_eq, hb0, zero_mul]
  have hb'_ne : b' ≠ 0 := by
    intro hb0
    apply hk'
    rw [hk'_eq, hb0, zero_mul]
  have hcop_b : Nat.Coprime b.natAbs b'.natAbs := by
    have h := hgcd
    rw [Int.gcd_def] at h
    exact h
  by_cases hbpos : 0 < b
  · refine ⟨b, b', (g : ℤ), hbpos, hcop_b, hg_ne, ?_, ?_⟩
    · simpa [mul_comm] using hk_eq
    · simpa [mul_comm] using hk'_eq
  · have hbneg : b < 0 := by
      have : b ≤ 0 := le_of_not_gt hbpos
      omega
    refine ⟨-b, -b', -(g : ℤ), by omega, ?_, ?_, ?_, ?_⟩
    · simpa using hcop_b
    · simpa using hg_ne
    · rw [hk_eq]
      ring
    · rw [hk'_eq]
      ring

lemma natAbs_max_decomp {k k' a a' ℓ : ℤ} (hk : k = ℓ * a) (hk' : k' = ℓ * a') :
    max k.natAbs k'.natAbs = ℓ.natAbs * max a.natAbs a'.natAbs := by
  rw [hk, hk', Int.natAbs_mul, Int.natAbs_mul]
  exact Nat.mul_max_mul_left (ℓ.natAbs) (a.natAbs) (a'.natAbs)

lemma intRecipNum_ne_zero {U : Finset ℕ} {d : ℕ → ℤ}
    (hUprime : ∀ p ∈ U, p.Prime)
    (hdnz : ∃ p ∈ U, d p ≠ 0)
    (hbound : ∀ p ∈ U, |d p| < (p : ℤ)) :
    intRecipNum U d ≠ 0 := by
  classical
  rcases hdnz with ⟨p0, hp0U, hp0d⟩
  have hp0p : p0.Prime := hUprime p0 hp0U
  letI : Fact p0.Prime := ⟨hp0p⟩
  have hA_ne : (((∏ q ∈ U.erase p0, q : ℕ) : ZMod p0)) ≠ 0 := by
    rw [Nat.cast_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    have hqmem := Finset.mem_erase.mp hq
    have hqp : q.Prime := hUprime q hqmem.2
    intro hzero
    have hdvd : (p0 : ℤ) ∣ (q : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (q : ℤ) p0).mp (by simpa using hzero)
    have hdvd' : p0 ∣ q := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa using this
    rcases hqp.eq_one_or_self_of_dvd p0 hdvd' with hp1 | hpq
    · have h2 := hp0p.two_le
      omega
    · exact hqmem.1 hpq.symm
  have hd_ne : ((d p0 : ℤ) : ZMod p0) ≠ 0 := by
    intro hzero
    have hdvd : (p0 : ℤ) ∣ d p0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (d p0) p0).mp hzero
    exact hp0d (int_eq_zero_of_abs_lt_prime_dvd hp0p (hbound p0 hp0U) hdvd)
  intro hk
  have hmod := intRecipNum_zmod_single (U := U) (d := d) hp0U
  rw [hk, Int.cast_zero] at hmod
  have hzero : (((∏ q ∈ U.erase p0, q : ℕ) : ZMod p0)) * (d p0 : ZMod p0) = 0 :=
    hmod.symm
  exact mul_ne_zero hA_ne hd_ne hzero

/-- Modulo `p`, the numerator `k` and the direction give the congruence
`a' d_p ≡ a d'_p`. -/
lemma dvd_cross_of_direction {U : Finset ℕ} {d d' : ℕ → ℤ} {p : ℕ}
    {a a' ℓ : ℤ} (hUprime : ∀ q ∈ U, q.Prime) (hpU : p ∈ U)
    (hk : intRecipNum U d = ℓ * a) (hk' : intRecipNum U d' = ℓ * a') :
    (p : ℤ) ∣ a' * d p - a * d' p := by
  classical
  letI : Fact p.Prime := ⟨hUprime p hpU⟩
  have hMne := prod_erase_natCast_ne_zero hUprime hpU
  have h1 := intRecipNum_zmod_single (U := U) (d := d) hpU
  have h2 := intRecipNum_zmod_single (U := U) (d := d') hpU
  rw [hk] at h1
  rw [hk'] at h2
  have h1' : (ℓ : ZMod p) * (a : ZMod p) =
      ((∏ q ∈ U.erase p, q : ℕ) : ZMod p) * (d p : ZMod p) := by
    simpa [Int.cast_mul] using h1
  have h2' : (ℓ : ZMod p) * (a' : ZMod p) =
      ((∏ q ∈ U.erase p, q : ℕ) : ZMod p) * (d' p : ZMod p) := by
    simpa [Int.cast_mul] using h2
  have hmul : (((∏ q ∈ U.erase p, q : ℕ) : ZMod p)) *
      ((a' : ZMod p) * (d p : ZMod p) - (a : ZMod p) * (d' p : ZMod p)) = 0 := by
    calc
      (((∏ q ∈ U.erase p, q : ℕ) : ZMod p)) *
          ((a' : ZMod p) * (d p : ZMod p) - (a : ZMod p) * (d' p : ZMod p))
          = (a' : ZMod p) * ((((∏ q ∈ U.erase p, q : ℕ) : ZMod p)) * (d p : ZMod p)) -
              (a : ZMod p) * ((((∏ q ∈ U.erase p, q : ℕ) : ZMod p)) * (d' p : ZMod p)) := by ring
      _ = (a' : ZMod p) * ((ℓ : ZMod p) * (a : ZMod p)) -
            (a : ZMod p) * ((ℓ : ZMod p) * (a' : ZMod p)) := by rw [← h1', ← h2']
      _ = 0 := by ring
  have hz : ((a' * d p - a * d' p : ℤ) : ZMod p) = 0 := by
    have h := (mul_eq_zero.mp hmul).resolve_left hMne
    simpa [Int.cast_sub, Int.cast_mul] using h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a' * d p - a * d' p) p).mp hz

/-- A pair of short integer differences supported on exactly `U`. -/
def PairOn (x : ℝ) (U : Finset ℕ) (B : ℕ) (d d' : ℕ → ℤ) : Prop :=
  (∀ p ∉ U, d p = 0) ∧
  (∀ p ∉ U, d' p = 0) ∧
  (∀ p ∈ U, |d p| ≤ (B : ℤ)) ∧
  (∀ p ∈ U, |d' p| ≤ (B : ℤ)) ∧
  (∀ p ∈ U, d p ≠ 0 ∨ d' p ≠ 0) ∧
  |recipSumInt U d| ≤ Dstar x * eta x ∧
  |recipSumInt U d'| ≤ Dstar x * eta x

/-- Linear independence of two integer vectors over `ℚ` (equivalently, no
nontrivial integer relation). -/
def LinIndep (d d' : ℕ → ℤ) : Prop :=
  ¬ ∃ a a' : ℤ, (a ≠ 0 ∨ a' ≠ 0) ∧ ∀ p, a * d p + a' * d' p = 0

/-- If the primitive direction is small enough, two short differences cannot
be linearly independent. -/
lemma not_linIndep_of_small_direction {x : ℝ} {U : Finset ℕ}
    {B p0 : ℕ} {d d' : ℕ → ℤ} {a a' ℓ : ℤ}
    (hp0_le : ∀ p ∈ U, p0 ≤ p)
    (hUprime : ∀ p ∈ U, p.Prime)
    (hpair : PairOn x U B d d')
    (ha_pos : 0 < a)
    (hk : intRecipNum U d = ℓ * a)
    (hk' : intRecipNum U d' = ℓ * a')
    (hsmall : 2 * max a.natAbs a'.natAbs * B < p0) :
    ¬ LinIndep d d' := by
  classical
  rintro hind
  have hzero : ∀ p, a' * d p + (-a) * d' p = 0 := by
    intro p
    by_cases hpU : p ∈ U
    · have hpp : p.Prime := hUprime p hpU
      have hbd := hpair.2.2.1 p hpU
      have hbd' := hpair.2.2.2.1 p hpU
      have hdvd := dvd_cross_of_direction (U := U) (d := d) (d' := d') (p := p)
        (a := a) (a' := a') (ℓ := ℓ) hUprime hpU hk hk'
      have ha_le_nat : a.natAbs ≤ max a.natAbs a'.natAbs := le_max_left _ _
      have ha'_le_nat : a'.natAbs ≤ max a.natAbs a'.natAbs := le_max_right _ _
      have ha_le : |a| ≤ (max a.natAbs a'.natAbs : ℤ) := by
        rw [int_abs_eq_natAbs]
        exact_mod_cast ha_le_nat
      have ha'_le : |a'| ≤ (max a.natAbs a'.natAbs : ℤ) := by
        rw [int_abs_eq_natAbs]
        exact_mod_cast ha'_le_nat
      have hBnn : (0 : ℤ) ≤ (B : ℤ) := by positivity
      have h1abs : |a' * d p| ≤ (max a.natAbs a'.natAbs : ℤ) * (B : ℤ) := by
        rw [abs_mul]
        exact mul_le_mul ha'_le hbd (abs_nonneg _) (by positivity)
      have h2abs : |a * d' p| ≤ (max a.natAbs a'.natAbs : ℤ) * (B : ℤ) := by
        rw [abs_mul]
        exact mul_le_mul ha_le hbd' (abs_nonneg _) (by positivity)
      have habsZ : |a' * d p - a * d' p| ≤
          2 * (max a.natAbs a'.natAbs : ℤ) * (B : ℤ) := by
        calc |a' * d p - a * d' p| ≤ |a' * d p| + |a * d' p| := abs_sub _ _
          _ ≤ (max a.natAbs a'.natAbs : ℤ) * (B : ℤ) +
              (max a.natAbs a'.natAbs : ℤ) * (B : ℤ) := add_le_add h1abs h2abs
          _ = 2 * (max a.natAbs a'.natAbs : ℤ) * (B : ℤ) := by ring
      have hsmallZ : 2 * (max a.natAbs a'.natAbs : ℤ) * (B : ℤ) < (p0 : ℤ) := by
        exact_mod_cast hsmall
      have hp0R : (p0 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp0_le p hpU
      have habs : |a' * d p - a * d' p| < (p : ℤ) := by linarith
      have hzero_cross : a' * d p - a * d' p = 0 :=
        int_eq_zero_of_abs_lt_prime_dvd hpp habs hdvd
      linarith
    · have hd : d p = 0 := hpair.1 p hpU
      have hd' : d' p = 0 := hpair.2.1 p hpU
      rw [hd, hd']; ring
  apply hind
  refine ⟨a', -a, Or.inr ?_, hzero⟩
  omega

lemma prod_lt_of_front_cards {F S T : Finset ℕ} {p0 l f : ℕ}
    (hFge : ∀ p ∈ F, p0 ≤ p) (hFlt : ∀ p ∈ F, p < 2 * p0)
    (hSF : S ⊆ F) (hTF : T ⊆ F) (hS_card : S.card = f) (hT_card : T.card = l - f)
    (hpow : (2 * p0) ^ (l - f) < p0 ^ f) :
    (∏ p ∈ T, p) < (∏ p ∈ S, p) := by
  have hTle : (∏ p ∈ T, p) ≤ (2 * p0) ^ (l - f) := by
    calc (∏ p ∈ T, p) ≤ ∏ _p ∈ T, (2 * p0) := by
          apply Finset.prod_le_prod
          intro p hp
          exact le_of_lt (hFlt p (hTF hp))
      _ = (2 * p0) ^ T.card := by rw [Finset.prod_const]
      _ = (2 * p0) ^ (l - f) := by rw [hT_card]
  have hSge : p0 ^ f ≤ (∏ p ∈ S, p) := by
    calc p0 ^ f = p0 ^ S.card := by rw [hS_card]
      _ = ∏ _p ∈ S, p0 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ S, p := by
          apply Finset.prod_le_prod
          intro p hp
          exact hFge p (hSF hp)
  exact lt_of_le_of_lt hTle (lt_of_lt_of_le hpow hSge)

/-- Two short-difference pairs with identical primitive direction, multiplier
and front values determine the same back product, provided the front product
dominates the back product. -/
lemma back_prod_eq_of_same_front_data {x : ℝ} {F S U U2 : Finset ℕ}
    {B p0 l f : ℕ} {d d' d2 d2' : ℕ → ℤ} {a a' ℓ : ℤ}
    (hFp : ∀ p ∈ F, p.Prime) (hFge : ∀ p ∈ F, p0 ≤ p)
    (hFlt : ∀ p ∈ F, p < 2 * p0) (hBlt : B < p0)
    (hSF : S ⊆ F) (hUF : U ⊆ F) (hU2F : U2 ⊆ F)
    (hSU : S ⊆ U) (hSU2 : S ⊆ U2)
    (hUcard : U.card = l) (hU2card : U2.card = l) (hScard : S.card = f)
    (hpow : (2 * p0) ^ (l - f) < p0 ^ f)
    (hpU : PairOn x U B d d') (hpU2 : PairOn x U2 B d2 d2')
    (hd_eq : ∀ p ∈ S, d p = d2 p) (hd'_eq : ∀ p ∈ S, d' p = d2' p)
    (hk : intRecipNum U d = ℓ * a) (hk' : intRecipNum U d' = ℓ * a')
    (hk2 : intRecipNum U2 d2 = ℓ * a) (hk2' : intRecipNum U2 d2' = ℓ * a') :
    (∏ p ∈ U \ S, p) = (∏ p ∈ U2 \ S, p) := by
  classical
  let M : ℕ := ∏ p ∈ S, p
  let V : ℕ := ∏ p ∈ U \ S, p
  let V2 : ℕ := ∏ p ∈ U2 \ S, p
  have hMpos : 0 < M := by
    dsimp [M]
    apply Finset.prod_pos
    intro p hp
    exact (hFp p (hSF hp)).pos
  have hVpos : 0 < V := by
    dsimp [V]
    apply Finset.prod_pos
    intro p hp
    exact (hFp p (hUF (Finset.mem_sdiff.mp hp).1)).pos
  have hV2pos : 0 < V2 := by
    dsimp [V2]
    apply Finset.prod_pos
    intro p hp
    exact (hFp p (hU2F (Finset.mem_sdiff.mp hp).1)).pos
  have hVltM : V < M := by
    dsimp [M, V]
    apply prod_lt_of_front_cards hFge hFlt hSF (Finset.sdiff_subset.trans hUF)
      hScard ?_ hpow
    rw [Finset.card_sdiff_of_subset hSU, hUcard, hScard]
  have hV2ltM : V2 < M := by
    dsimp [M, V2]
    apply prod_lt_of_front_cards hFge hFlt hSF (Finset.sdiff_subset.trans hU2F)
      hScard ?_ hpow
    rw [Finset.card_sdiff_of_subset hSU2, hU2card, hScard]
  have hdiff_dvd : ∀ p ∈ S, (p : ℤ) ∣ ((V : ℤ) - (V2 : ℤ)) := by
    intro p hpS
    have hpp : p.Prime := hFp p (hSF hpS)
    letI : Fact p.Prime := ⟨hpp⟩
    have hSprime : ∀ q ∈ S, q.Prime := fun q hq => hFp q (hSF hq)
    have hp_memU : p ∈ U := hSU hpS
    have hp_memU2 : p ∈ U2 := hSU2 hpS
    have hMne : (((∏ q ∈ S.erase p, q : ℕ) : ZMod p)) ≠ 0 :=
      prod_erase_natCast_ne_zero hSprime hpS
    let Mp : ZMod p := ((∏ q ∈ S.erase p, q : ℕ) : ZMod p)
    -- rewrite products over U.erase p and U2.erase p
    have heraseU : (((∏ q ∈ U.erase p, q : ℕ) : ZMod p)) =
        Mp * (V : ZMod p) := by
      dsimp only [Mp, V]
      rw [erase_prod_eq_mul_sdiff hSU hpS, Nat.cast_mul]
    have heraseU2 : (((∏ q ∈ U2.erase p, q : ℕ) : ZMod p)) =
        Mp * (V2 : ZMod p) := by
      dsimp only [Mp, V2]
      rw [erase_prod_eq_mul_sdiff hSU2 hpS, Nat.cast_mul]
    have hU1 : (ℓ : ZMod p) * (a : ZMod p) = Mp * (V : ZMod p) * (d p : ZMod p) := by
      have h := intRecipNum_zmod_single (U := U) (d := d) hp_memU
      rw [hk] at h
      have h' : (ℓ : ZMod p) * (a : ZMod p) =
          (((∏ q ∈ U.erase p, q : ℕ) : ZMod p)) * (d p : ZMod p) := by
        simpa [Int.cast_mul] using h
      rwa [heraseU] at h'
    have hU2_1 : (ℓ : ZMod p) * (a : ZMod p) = Mp * (V2 : ZMod p) * (d2 p : ZMod p) := by
      have h := intRecipNum_zmod_single (U := U2) (d := d2) hp_memU2
      rw [hk2] at h
      have h' : (ℓ : ZMod p) * (a : ZMod p) =
          (((∏ q ∈ U2.erase p, q : ℕ) : ZMod p)) * (d2 p : ZMod p) := by
        simpa [Int.cast_mul] using h
      rwa [heraseU2] at h'
    have hU1' : (ℓ : ZMod p) * (a' : ZMod p) = Mp * (V : ZMod p) * (d' p : ZMod p) := by
      have h := intRecipNum_zmod_single (U := U) (d := d') hp_memU
      rw [hk'] at h
      have h' : (ℓ : ZMod p) * (a' : ZMod p) =
          (((∏ q ∈ U.erase p, q : ℕ) : ZMod p)) * (d' p : ZMod p) := by
        simpa [Int.cast_mul] using h
      rwa [heraseU] at h'
    have hU2_1' : (ℓ : ZMod p) * (a' : ZMod p) = Mp * (V2 : ZMod p) * (d2' p : ZMod p) := by
      have h := intRecipNum_zmod_single (U := U2) (d := d2') hp_memU2
      rw [hk2'] at h
      have h' : (ℓ : ZMod p) * (a' : ZMod p) =
          (((∏ q ∈ U2.erase p, q : ℕ) : ZMod p)) * (d2' p : ZMod p) := by
        simpa [Int.cast_mul] using h
      rwa [heraseU2] at h'
    have hEq_d : Mp * (V : ZMod p) * (d p : ZMod p) =
        Mp * (V2 : ZMod p) * (d p : ZMod p) := by
      rw [← hU1, hU2_1, hd_eq p hpS]
    have hEq_d' : Mp * (V : ZMod p) * (d' p : ZMod p) =
        Mp * (V2 : ZMod p) * (d' p : ZMod p) := by
      rw [← hU1', hU2_1', hd'_eq p hpS]
    have hmul_d : Mp * (d p : ZMod p) * ((V : ZMod p) - (V2 : ZMod p)) = 0 := by
      calc Mp * (d p : ZMod p) * ((V : ZMod p) - (V2 : ZMod p))
          = Mp * (V : ZMod p) * (d p : ZMod p) - Mp * (V2 : ZMod p) * (d p : ZMod p) := by ring
        _ = 0 := sub_eq_zero.mpr hEq_d
    have hmul_d' : Mp * (d' p : ZMod p) * ((V : ZMod p) - (V2 : ZMod p)) = 0 := by
      calc Mp * (d' p : ZMod p) * ((V : ZMod p) - (V2 : ZMod p))
          = Mp * (V : ZMod p) * (d' p : ZMod p) - Mp * (V2 : ZMod p) * (d' p : ZMod p) := by ring
        _ = 0 := sub_eq_zero.mpr hEq_d'
    have hge_p : (p0 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hFge p (hUF hp_memU)
    have hBltZ : (B : ℤ) < (p0 : ℤ) := by exact_mod_cast hBlt
    have hdp_abs : |d p| < (p : ℤ) := by
      have h := hpU.2.2.1 p hp_memU
      linarith
    have hdp'_abs : |d' p| < (p : ℤ) := by
      have h := hpU.2.2.2.1 p hp_memU
      linarith
    have hVZ : (V : ZMod p) = (V2 : ZMod p) := by
      by_cases hdp0 : ((d p : ℤ) : ZMod p) = 0
      · have hdpzero : d p = 0 := by
          apply int_eq_zero_of_abs_lt_prime_dvd hpp hdp_abs
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd (d p) p).mp hdp0
        have hd'_ne_int : d' p ≠ 0 := by
          rcases hpU.2.2.2.2.1 p hp_memU with h | h
          · exact absurd hdpzero h
          · exact h
        have hdp'_ne : ((d' p : ℤ) : ZMod p) ≠ 0 := by
          intro h0
          apply hd'_ne_int
          apply int_eq_zero_of_abs_lt_prime_dvd hpp hdp'_abs
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd (d' p) p).mp h0
        have hprod_ne : Mp * (d' p : ZMod p) ≠ 0 := mul_ne_zero hMne hdp'_ne
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_d').resolve_left hprod_ne)
      · have hprod_ne : Mp * (d p : ZMod p) ≠ 0 := mul_ne_zero hMne hdp0
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_d).resolve_left hprod_ne)
    have hz : (((V : ℤ) - (V2 : ℤ) : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [hVZ, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((V : ℤ) - (V2 : ℤ)) p).mp hz
  let Δ : ℤ := (V : ℤ) - (V2 : ℤ)
  have hnat_dvd : M ∣ Δ.natAbs := by
    apply prod_primes_dvd (S := S) (fun p hp => hFp p (hSF hp))
    intro p hpS
    have h := Int.natAbs_dvd_natAbs.mpr (hdiff_dvd p hpS)
    simpa using h
  have hΔabs : Δ.natAbs < M := by
    have h1 : (0 : ℤ) < (V : ℤ) := by exact_mod_cast hVpos
    have h2 : (V : ℤ) < (M : ℤ) := by exact_mod_cast hVltM
    have h3 : (0 : ℤ) < (V2 : ℤ) := by exact_mod_cast hV2pos
    have h4 : (V2 : ℤ) < (M : ℤ) := by exact_mod_cast hV2ltM
    have habs : |Δ| < (M : ℤ) := by
      dsimp [Δ]
      rw [abs_lt]
      constructor <;> linarith
    have hnat : ((Δ.natAbs : ℕ) : ℤ) < (M : ℤ) := by
      rw [← int_abs_eq_natAbs Δ]
      exact habs
    exact_mod_cast hnat
  have hΔzero : Δ = 0 := by
    by_contra hne
    have hpos : 0 < Δ.natAbs := Int.natAbs_pos.mpr hne
    have hle : M ≤ Δ.natAbs := Nat.le_of_dvd hpos hnat_dvd
    omega
  have hVeq : V = V2 := by
    dsimp [Δ] at hΔzero
    omega
  simpa [V, V2] using hVeq

lemma union_eq_of_same_front_data {x : ℝ} {F S U U2 : Finset ℕ}
    {B p0 l f : ℕ} {d d' d2 d2' : ℕ → ℤ} {a a' ℓ : ℤ}
    (hFp : ∀ p ∈ F, p.Prime) (hFge : ∀ p ∈ F, p0 ≤ p)
    (hFlt : ∀ p ∈ F, p < 2 * p0) (hBlt : B < p0)
    (hSF : S ⊆ F) (hUF : U ⊆ F) (hU2F : U2 ⊆ F)
    (hSU : S ⊆ U) (hSU2 : S ⊆ U2)
    (hUcard : U.card = l) (hU2card : U2.card = l) (hScard : S.card = f)
    (hpow : (2 * p0) ^ (l - f) < p0 ^ f)
    (hpU : PairOn x U B d d') (hpU2 : PairOn x U2 B d2 d2')
    (hd_eq : ∀ p ∈ S, d p = d2 p) (hd'_eq : ∀ p ∈ S, d' p = d2' p)
    (hk : intRecipNum U d = ℓ * a) (hk' : intRecipNum U d' = ℓ * a')
    (hk2 : intRecipNum U2 d2 = ℓ * a) (hk2' : intRecipNum U2 d2' = ℓ * a') :
    U = U2 := by
  have hV := back_prod_eq_of_same_front_data
    hFp hFge hFlt hBlt hSF hUF hU2F hSU hSU2 hUcard hU2card hScard hpow
    hpU hpU2 hd_eq hd'_eq hk hk' hk2 hk2'
  have hback : U \ S = U2 \ S :=
    prod_primes_inj hFp (Finset.sdiff_subset.trans hUF)
      (Finset.sdiff_subset.trans hU2F) hV
  calc U = (U \ S) ∪ S := (Finset.sdiff_union_of_subset hSU).symm
    _ = S ∪ (U \ S) := Finset.union_comm _ _
    _ = S ∪ (U2 \ S) := by rw [hback]
    _ = (U2 \ S) ∪ S := Finset.union_comm _ _
    _ = U2 := Finset.sdiff_union_of_subset hSU2

/-- `U` is the union of supports of an independent pair of short differences. -/
def GoodUnion (x : ℝ) (F : Finset ℕ) (B l : ℕ) (U : Finset ℕ) : Prop :=
  U ⊆ F ∧ U.card = l ∧
    ∃ d d' : ℕ → ℤ, PairOn x U B d d' ∧ LinIndep d d'

lemma PairOn_swap {x : ℝ} {U : Finset ℕ} {B : ℕ} {d d' : ℕ → ℤ}
    (h : PairOn x U B d d') : PairOn x U B d' d := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨h2, h1, h4, h3, fun p hp => (h5 p hp).symm, h7, h6⟩

lemma pair_ne_zero_of_pairOn {x : ℝ} {U : Finset ℕ} {B : ℕ} {d d' : ℕ → ℤ}
    (hp : PairOn x U B d d') {p : ℕ} (hpU : p ∈ U) :
    (d p, d' p) ≠ zeroPair := by
  intro h0
  rcases hp.2.2.2.2.1 p hpU with h | h
  · exact h (congrArg Prod.fst h0)
  · exact h (congrArg Prod.snd h0)

/-- Bundled witness data for one union set. -/
structure FrontWitness where
  d : ℕ → ℤ
  d' : ℕ → ℤ
  c : ℤ × ℤ
  ell : ℤ

/-- All `l`-element subsets of `F` that are unions of supports of independent
short differences. -/
noncomputable def goodUnions (x : ℝ) (F : Finset ℕ) (B l : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (F.powersetCard l).filter fun U => GoodUnion x F B l U

/-- Extend values on a subset `S ⊆ F` to a function on the subtype `F`,
setting zero outside `S`. -/
noncomputable def frontExtend (F S : Finset ℕ) (vals : ℕ → ℤ × ℤ) : F → ℤ × ℤ :=
  fun p => if (p : ℕ) ∈ S then vals (p : ℕ) else zeroPair

lemma support_frontExtend_image {F S : Finset ℕ} {vals : ℕ → ℤ × ℤ}
    (hSF : S ⊆ F) (hnz : ∀ p ∈ S, vals p ≠ zeroPair) :
    (Finset.univ.filter fun p : F => frontExtend F S vals p ≠ zeroPair).image Subtype.val = S := by
  classical
  ext p
  constructor
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    have hne := (Finset.mem_filter.mp ha).2
    by_contra hnot
    apply hne
    dsimp [frontExtend]
    rw [if_neg hnot]
  · intro hpS
    refine Finset.mem_image.mpr ⟨⟨p, hSF hpS⟩, ?_, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [frontExtend]
    rw [if_pos hpS]
    exact hnz p hpS

lemma mem_goodFronts_of_frontExtend {F : Finset ℕ} {B f : ℕ} {S : Finset ℕ}
    {c : ℤ × ℤ} {vals : ℕ → ℤ × ℤ}
    (hSF : S ⊆ F) (hScard : S.card = f)
    (hnz : ∀ p ∈ S, vals p ≠ zeroPair)
    (hmem : ∀ p ∈ S, vals p ∈ dirValsAt p B c.1 c.2) :
    frontExtend F S vals ∈ goodFronts F B f c := by
  classical
  have hvals : frontExtend F S vals ∈ frontValues F B c := by
    apply Fintype.mem_piFinset.mpr
    intro p
    by_cases hp : (p : ℕ) ∈ S
    · dsimp [frontExtend]
      rw [if_pos hp]
      exact Finset.mem_insert_of_mem (hmem (p : ℕ) hp)
    · dsimp [frontExtend]
      rw [if_neg hp]
      exact Finset.mem_insert_self _ _
  have hcard :
      (Finset.univ.filter fun p : F => frontExtend F S vals p ≠ zeroPair).card = f := by
    rw [← hScard]
    have himg := support_frontExtend_image (F := F) (S := S) (vals := vals) hSF hnz
    have hcardimg := Finset.card_image_of_injective
      (s := Finset.univ.filter fun p : F => frontExtend F S vals p ≠ zeroPair)
      (f := Subtype.val) (fun a b hab => Subtype.ext hab)
    rw [himg] at hcardimg
    exact hcardimg.symm
  apply Finset.mem_filter.mpr
  exact ⟨hvals, hcard⟩

/-- Deterministic counting bound for good union sets in one primitive-direction
range and with bounded multipliers. -/
lemma card_goodUnions_le {x : ℝ} {F : Finset ℕ} {B p0 l f : ℕ}
    {Ds : Finset (ℤ × ℤ)} {Lmult : ℕ} (G : Finset (Finset ℕ))
    (hG_pow : ∀ U ∈ G, U ∈ F.powersetCard l)
    (hFp : ∀ p ∈ F, p.Prime) (hFge : ∀ p ∈ F, p0 ≤ p)
    (hFlt : ∀ p ∈ F, p < 2 * p0) (hBlt : B < p0)
    (hpow : (2 * p0) ^ (l - f) < p0 ^ f) (hfl : f ≤ l)
    (hassign : ∀ U, U ∈ G →
      ∃ d d' : ℕ → ℤ, ∃ c ∈ Ds, ∃ ℓ : ℤ,
        PairOn x U B d d' ∧ LinIndep d d' ∧ |ℓ| ≤ (Lmult : ℤ) ∧
          intRecipNum U d = ℓ * c.1 ∧ intRecipNum U d' = ℓ * c.2) :
    G.card ≤
      (2 * Lmult + 1) * ∑ c ∈ Ds, (goodFronts F B f c).card := by
  classical
  have hUF_of : ∀ U ∈ G, U ⊆ F := by
    intro U hU
    exact (Finset.mem_powersetCard.mp (hG_pow U hU)).1
  have hUcard_of : ∀ U ∈ G, U.card = l := by
    intro U hU
    exact (Finset.mem_powersetCard.mp (hG_pow U hU)).2
  have hSexists : ∀ U (hU : U ∈ G), ∃ S : Finset ℕ, S ⊆ U ∧ S.card = f := by
    intro U hU
    have hcard : f ≤ U.card := by rw [hUcard_of U hU]; exact hfl
    obtain ⟨S, hSU, hSc⟩ := Finset.exists_subset_card_eq (s := U) hcard
    exact ⟨S, hSU, hSc⟩
  let sdata : Finset ℕ → Finset ℕ := fun U =>
    if hU : U ∈ G then Classical.choose (hSexists U hU) else ∅
  have hSdata_spec : ∀ U (hU : U ∈ G), sdata U ⊆ U ∧ (sdata U).card = f := by
    intro U hU
    dsimp only [sdata]
    rw [dif_pos hU]
    exact Classical.choose_spec (hSexists U hU)
  have hpack : ∀ U (hU : U ∈ G), ∃ w : FrontWitness,
      PairOn x U B w.d w.d' ∧ LinIndep w.d w.d' ∧ w.c ∈ Ds ∧
        |w.ell| ≤ (Lmult : ℤ) ∧
        intRecipNum U w.d = w.ell * w.c.1 ∧
        intRecipNum U w.d' = w.ell * w.c.2 := by
    intro U hU
    rcases hassign U hU with ⟨d, d', c, hc, ℓ, hpair, hind, hle, hk, hk'⟩
    exact ⟨⟨d, d', c, ℓ⟩, hpair, hind, hc, hle, hk, hk'⟩
  let data : Finset ℕ → FrontWitness := fun U =>
    if hU : U ∈ G then Classical.choose (hpack U hU)
    else ⟨fun _ => 0, fun _ => 0, (0, 0), 0⟩
  have hdata_spec : ∀ U (hU : U ∈ G),
      PairOn x U B (data U).d (data U).d' ∧ LinIndep (data U).d (data U).d' ∧
        (data U).c ∈ Ds ∧ |(data U).ell| ≤ (Lmult : ℤ) ∧
        intRecipNum U (data U).d = (data U).ell * (data U).c.1 ∧
        intRecipNum U (data U).d' = (data U).ell * (data U).c.2 := by
    intro U hU
    have hdata_eq : data U = Classical.choose (hpack U hU) := by
      dsimp only [data]
      rw [dif_pos hU]
    rw [hdata_eq]
    exact Classical.choose_spec (hpack U hU)
  let cOf : Finset ℕ → ℤ × ℤ := fun U => (data U).c
  let ellOf : Finset ℕ → ℤ := fun U => (data U).ell
  let vOf : Finset ℕ → F → ℤ × ℤ := fun U =>
    frontExtend F (sdata U) (fun p => ((data U).d p, (data U).d' p))
  have hv_mem : ∀ U (hU : U ∈ G), vOf U ∈ goodFronts F B f (cOf U) := by
    intro U hU
    have hspec := hdata_spec U hU
    have hSspec := hSdata_spec U hU
    have hpair := hspec.1
    have hUF : U ⊆ F := hUF_of U hU
    have hSsubU : sdata U ⊆ U := hSspec.1
    have hSF : sdata U ⊆ F := hSsubU.trans hUF
    have hScard : (sdata U).card = f := hSspec.2
    have hvals_nz : ∀ p ∈ sdata U,
        ((fun p => ((data U).d p, (data U).d' p)) p) ≠ zeroPair := by
      intro p hpS
      exact pair_ne_zero_of_pairOn hpair (hSsubU hpS)
    have hvals_mem : ∀ p ∈ sdata U,
        ((fun p => ((data U).d p, (data U).d' p)) p) ∈
          dirValsAt p B (cOf U).1 (cOf U).2 := by
      intro p hpS
      have hpU : p ∈ U := hSsubU hpS
      have hpp : p.Prime := hFp p (hUF hpU)
      have hpair_ne := pair_ne_zero_of_pairOn hpair hpU
      have hbd := hpair.2.2.1 p hpU
      have hbd' := hpair.2.2.2.1 p hpU
      unfold dirValsAt
      rw [dite_eq_left hpp, Finset.mem_filter]
      refine ⟨?_, hpair_ne, ?_⟩
      · rw [dirBox, Finset.mem_product]
        constructor
        · rw [Finset.mem_Icc]
          exact abs_le.mp hbd
        · rw [Finset.mem_Icc]
          exact abs_le.mp hbd'
      · have hUprime : ∀ q ∈ U, q.Prime := fun q hq => hFp q (hUF hq)
        have hk := hspec.2.2.2.2.1
        have hk' := hspec.2.2.2.2.2
        have hdvd := dvd_cross_of_direction (U := U) (d := (data U).d)
          (d' := (data U).d') (p := p) (a := (cOf U).1) (a' := (cOf U).2)
          (ℓ := (data U).ell) hUprime hpU hk hk'
        have hz : ((((cOf U).2 * (data U).d p - (cOf U).1 * (data U).d' p : ℤ)) :
            ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
        simpa [Int.cast_sub, Int.cast_mul] using hz
    exact mem_goodFronts_of_frontExtend hSF hScard hvals_nz hvals_mem
  have hmap_c : Set.MapsTo cOf (G : Set (Finset ℕ)) (Ds : Set (ℤ × ℤ)) := by
    intro U hU
    exact (hdata_spec U hU).2.2.1
  have hcardG : G.card = ∑ c ∈ Ds, (G.filter fun U => cOf U = c).card :=
    Finset.card_eq_sum_card_fiberwise hmap_c
  have hfiber_le : ∀ c ∈ Ds,
      (G.filter fun U => cOf U = c).card ≤
        (2 * Lmult + 1) * (goodFronts F B f c).card := by
    intro c hcDs
    let Fib : Finset (Finset ℕ) := G.filter fun U => cOf U = c
    let T : Finset (ℤ × (F → ℤ × ℤ)) :=
      Finset.Icc (-(Lmult : ℤ)) (Lmult : ℤ) ×ˢ goodFronts F B f c
    have hmaps : Set.MapsTo (fun U => (ellOf U, vOf U)) (Fib : Set _) (T : Set _) := by
      intro U hU
      have hUf := Finset.mem_filter.mp hU
      have hUG : U ∈ G := hUf.1
      have hcEq : cOf U = c := hUf.2
      apply Finset.mem_product.mpr
      constructor
      · rw [Finset.mem_Icc]
        have hle := (hdata_spec U hUG).2.2.2.1
        exact abs_le.mp hle
      · have hv := hv_mem U hUG
        rw [hcEq] at hv
        exact hv
    have hinj : Set.InjOn (fun U => (ellOf U, vOf U)) (Fib : Set _) := by
      intro U1 hU1 U2 hU2 heq
      have hU1f := Finset.mem_filter.mp hU1
      have hU2f := Finset.mem_filter.mp hU2
      have hU1G : U1 ∈ G := hU1f.1
      have hU2G : U2 ∈ G := hU2f.1
      have hc1 : cOf U1 = c := hU1f.2
      have hc2 : cOf U2 = c := hU2f.2
      have hv_eq : vOf U1 = vOf U2 := congrArg Prod.snd heq
      have hell_eq : ellOf U1 = ellOf U2 := congrArg Prod.fst heq
      have hS1spec := hSdata_spec U1 hU1G
      have hS2spec := hSdata_spec U2 hU2G
      have hpair1 := (hdata_spec U1 hU1G).1
      have hpair2 := (hdata_spec U2 hU2G).1
      have hSF1 : sdata U1 ⊆ F := hS1spec.1.trans (hUF_of U1 hU1G)
      have hSF2 : sdata U2 ⊆ F := hS2spec.1.trans (hUF_of U2 hU2G)
      have hnz1 : ∀ p ∈ sdata U1,
          ((fun p => ((data U1).d p, (data U1).d' p)) p) ≠ zeroPair :=
        fun p hp => pair_ne_zero_of_pairOn hpair1 (hS1spec.1 hp)
      have hnz2 : ∀ p ∈ sdata U2,
          ((fun p => ((data U2).d p, (data U2).d' p)) p) ≠ zeroPair :=
        fun p hp => pair_ne_zero_of_pairOn hpair2 (hS2spec.1 hp)
      have himg1 := support_frontExtend_image (F := F) (S := sdata U1)
        (vals := fun p => ((data U1).d p, (data U1).d' p)) hSF1 hnz1
      have himg2 := support_frontExtend_image (F := F) (S := sdata U2)
        (vals := fun p => ((data U2).d p, (data U2).d' p)) hSF2 hnz2
      have hsupp_eq :
          (Finset.univ.filter fun p : F => vOf U1 p ≠ zeroPair) =
            (Finset.univ.filter fun p : F => vOf U2 p ≠ zeroPair) := by
        rw [hv_eq]
      have hSeq : sdata U1 = sdata U2 := by
        rw [← himg1, ← himg2, hsupp_eq]
      have hd_eq : ∀ p ∈ sdata U1, (data U1).d p = (data U2).d p := by
        intro p hpS
        have hpF : p ∈ F := hSF1 hpS
        have hpS2 : p ∈ sdata U2 := by rw [← hSeq]; exact hpS
        have h1 : vOf U1 ⟨p, hpF⟩ = ((data U1).d p, (data U1).d' p) := by
          dsimp only [vOf, frontExtend]
          rw [if_pos hpS]
        have h2 : vOf U2 ⟨p, hpF⟩ = ((data U2).d p, (data U2).d' p) := by
          dsimp only [vOf, frontExtend]
          rw [if_pos hpS2]
        have hpt : vOf U1 ⟨p, hpF⟩ = vOf U2 ⟨p, hpF⟩ := by rw [hv_eq]
        rw [h1, h2] at hpt
        exact (Prod.ext_iff.mp hpt).1
      have hd'_eq : ∀ p ∈ sdata U1, (data U1).d' p = (data U2).d' p := by
        intro p hpS
        have hpF : p ∈ F := hSF1 hpS
        have hpS2 : p ∈ sdata U2 := by rw [← hSeq]; exact hpS
        have h1 : vOf U1 ⟨p, hpF⟩ = ((data U1).d p, (data U1).d' p) := by
          dsimp only [vOf, frontExtend]
          rw [if_pos hpS]
        have h2 : vOf U2 ⟨p, hpF⟩ = ((data U2).d p, (data U2).d' p) := by
          dsimp only [vOf, frontExtend]
          rw [if_pos hpS2]
        have hpt : vOf U1 ⟨p, hpF⟩ = vOf U2 ⟨p, hpF⟩ := by rw [hv_eq]
        rw [h1, h2] at hpt
        exact (Prod.ext_iff.mp hpt).2
      have hcU1 : (data U1).c = c := hc1
      have hcU2 : (data U2).c = c := hc2
      have hellval : (data U1).ell = (data U2).ell := hell_eq
      have hk1 : intRecipNum U1 (data U1).d = (data U1).ell * c.1 := by
        have h := (hdata_spec U1 hU1G).2.2.2.2.1
        simpa [hcU1] using h
      have hk1' : intRecipNum U1 (data U1).d' = (data U1).ell * c.2 := by
        have h := (hdata_spec U1 hU1G).2.2.2.2.2
        simpa [hcU1] using h
      have hk2 : intRecipNum U2 (data U2).d = (data U1).ell * c.1 := by
        have h := (hdata_spec U2 hU2G).2.2.2.2.1
        rw [hellval]
        simpa [hcU2] using h
      have hk2' : intRecipNum U2 (data U2).d' = (data U1).ell * c.2 := by
        have h := (hdata_spec U2 hU2G).2.2.2.2.2
        rw [hellval]
        simpa [hcU2] using h
      have hSU1 : sdata U1 ⊆ U1 := hS1spec.1
      have hSU2 : sdata U1 ⊆ U2 := by
        rw [hSeq]
        exact hS2spec.1
      exact union_eq_of_same_front_data (S := sdata U1) (U := U1) (U2 := U2)
        hFp hFge hFlt hBlt hSF1 (hUF_of U1 hU1G) (hUF_of U2 hU2G)
        hSU1 hSU2 (hUcard_of U1 hU1G) (hUcard_of U2 hU2G) hS1spec.2 hpow
        hpair1 hpair2 hd_eq hd'_eq hk1 hk1' hk2 hk2'
    have hIcc_card : (Finset.Icc (-(Lmult : ℤ)) (Lmult : ℤ)).card = 2 * Lmult + 1 := by
      rw [Int.card_Icc]
      have hsub : ((Lmult : ℤ) + 1 - (-(Lmult : ℤ))) = ((2 * Lmult + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hsub, Int.toNat_natCast]
    have hcardT : T.card = (2 * Lmult + 1) * (goodFronts F B f c).card := by
      dsimp only [T]
      rw [Finset.card_product, hIcc_card]
    have hle := Finset.card_le_card_of_injOn (fun U => (ellOf U, vOf U)) hmaps hinj
    calc Fib.card ≤ T.card := hle
      _ = (2 * Lmult + 1) * (goodFronts F B f c).card := hcardT
  calc G.card = ∑ c ∈ Ds, (G.filter fun U => cOf U = c).card := hcardG
    _ ≤ ∑ c ∈ Ds, (2 * Lmult + 1) * (goodFronts F B f c).card :=
          Finset.sum_le_sum hfiber_le
    _ = (2 * Lmult + 1) * ∑ c ∈ Ds, (goodFronts F B f c).card := by
          rw [Finset.mul_sum]

/-- All primitive positive integer directions with sup norm at most `Qhi`. -/
noncomputable def primDirUpTo (Qhi : ℕ) : Finset (ℤ × ℤ) :=
  (dirBox Qhi).filter fun c : ℤ × ℤ =>
    0 < c.1 ∧ Nat.Coprime c.1.natAbs c.2.natAbs

/-- Primitive positive directions with sup norm in `[Qlo, Qhi]`. -/
noncomputable def primRange (Qlo Qhi : ℕ) : Finset (ℤ × ℤ) :=
  (primDirUpTo Qhi).filter fun c : ℤ × ℤ =>
    Qlo ≤ max c.1.natAbs c.2.natAbs

lemma mem_primRange_props {Qlo Qhi : ℕ} {c : ℤ × ℤ} (hc : c ∈ primRange Qlo Qhi) :
    0 < c.1 ∧ Nat.Coprime c.1.natAbs c.2.natAbs ∧
      Qlo ≤ max c.1.natAbs c.2.natAbs ∧
      max c.1.natAbs c.2.natAbs ≤ Qhi := by
  unfold primRange primDirUpTo at hc
  rw [Finset.mem_filter] at hc
  have hc' := hc.1
  rw [Finset.mem_filter] at hc'
  have hbox := Finset.mem_product.mp hc'.1
  have h1 : c.1.natAbs ≤ Qhi := int_natAbs_le_of_mem_Icc hbox.1
  have h2 : c.2.natAbs ≤ Qhi := int_natAbs_le_of_mem_Icc hbox.2
  exact ⟨hc'.2.1, hc'.2.2, hc.2, max_le h1 h2⟩

/-- Every good union set produces a primitive direction and a nonzero
multiplier. -/
lemma exists_direction_prim {x : ℝ} {F U : Finset ℕ} {B l p0 : ℕ}
    (hU : GoodUnion x F B l U)
    (hFp : ∀ p ∈ F, p.Prime) (hFge : ∀ p ∈ F, p0 ≤ p) (hBlt : B < p0) :
    ∃ d d' : ℕ → ℤ, ∃ c : ℤ × ℤ, ∃ ℓ : ℤ,
      PairOn x U B d d' ∧ LinIndep d d' ∧
        0 < c.1 ∧ Nat.Coprime c.1.natAbs c.2.natAbs ∧ ℓ ≠ 0 ∧
        intRecipNum U d = ℓ * c.1 ∧ intRecipNum U d' = ℓ * c.2 := by
  classical
  rcases hU with ⟨hUF, hUcard, d, d', hpair, hind⟩
  have hUprime : ∀ p ∈ U, p.Prime := fun p hp => hFp p (hUF hp)
  have hdnz : ∃ p ∈ U, d p ≠ 0 := by
    by_contra hnot
    have hzero : ∀ p ∈ U, d p = 0 := by
      intro p hp
      by_contra hne
      exact hnot ⟨p, hp, hne⟩
    apply hind
    refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    intro p
    by_cases hp : p ∈ U
    · simp [hzero p hp]
    · simp [hpair.1 p hp]
  have hd'nz : ∃ p ∈ U, d' p ≠ 0 := by
    by_contra hnot
    have hzero : ∀ p ∈ U, d' p = 0 := by
      intro p hp
      by_contra hne
      exact hnot ⟨p, hp, hne⟩
    apply hind
    refine ⟨0, 1, Or.inr one_ne_zero, ?_⟩
    intro p
    by_cases hp : p ∈ U
    · simp [hzero p hp]
    · simp [hpair.2.1 p hp]
  have hboundd : ∀ p ∈ U, |d p| < (p : ℤ) := by
    intro p hpU
    have hpp : p.Prime := hUprime p hpU
    have h1 := hpair.2.2.1 p hpU
    have hBltZ : (B : ℤ) < (p0 : ℤ) := by exact_mod_cast hBlt
    have hp0Z : (p0 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hFge p (hUF hpU)
    have hp_posZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hpp.pos
    linarith
  have hboundd' : ∀ p ∈ U, |d' p| < (p : ℤ) := by
    intro p hpU
    have hpp : p.Prime := hUprime p hpU
    have h1 := hpair.2.2.2.1 p hpU
    have hBltZ : (B : ℤ) < (p0 : ℤ) := by exact_mod_cast hBlt
    have hp0Z : (p0 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hFge p (hUF hpU)
    have hp_posZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hpp.pos
    linarith
  have hkne : intRecipNum U d ≠ 0 := intRecipNum_ne_zero hUprime hdnz hboundd
  have hk'ne : intRecipNum U d' ≠ 0 := intRecipNum_ne_zero hUprime hd'nz hboundd'
  obtain ⟨a, a', ℓ, ha, hcop, hℓ, hkeq, hk'eq⟩ :=
    exists_primitive_pair hkne hk'ne
  exact ⟨d, d', (a, a'), ℓ, hpair, hind, ha, hcop, hℓ, hkeq, hk'eq⟩

/-- Upper bound on the absolute value of `intRecipNum U d` from the short-sum
condition. -/
lemma abs_intRecipNum_le {x : ℝ} {F U : Finset ℕ} {B l p0 : ℕ}
    {d : ℕ → ℤ} (hx : 0 < x) (hUF : U ⊆ F) (hUcard : U.card = l)
    (hFp : ∀ p ∈ F, p.Prime) (hFlt : ∀ p ∈ F, p < 2 * p0)
    (hpair : PairOn x U B d d') :
    |((intRecipNum U d : ℤ) : ℝ)| ≤
      (2 * p0 : ℝ) ^ l * Dstar x * eta x := by
  classical
  have hUprime : ∀ p ∈ U, p.Prime := fun p hp => hFp p (hUF hp)
  have hcast := intRecipNum_cast_real (U := U) (d := d) hUprime
  have hQle : (∏ q ∈ U, q : ℕ) ≤ (2 * p0) ^ l := by
    calc (∏ q ∈ U, q : ℕ) ≤ ∏ _q ∈ U, (2 * p0) := by
          apply Finset.prod_le_prod
          intro p hp
          exact le_of_lt (hFlt p (hUF hp))
      _ = (2 * p0) ^ U.card := by rw [Finset.prod_const]
      _ = (2 * p0) ^ l := by rw [hUcard]
  have hQpos : (0 : ℝ) ≤ ((∏ q ∈ U, q : ℕ) : ℝ) := by positivity
  have hDη : 0 ≤ Dstar x * eta x := by
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    have hD : 0 ≤ Dstar x := by
      unfold Dstar
      exact Real.rpow_nonneg hx0 _
    have hη : 0 ≤ eta x := le_of_lt (Real.exp_pos (-x))
    exact mul_nonneg hD hη
  have habs_real : |((intRecipNum U d : ℤ) : ℝ)| ≤
      (2 * p0 : ℝ) ^ l * Dstar x * eta x := by
    rw [hcast, abs_mul]
    have h1 : |((∏ q ∈ U, q : ℕ) : ℝ)| = ((∏ q ∈ U, q : ℕ) : ℝ) :=
      abs_of_nonneg hQpos
    rw [h1]
    have h2 : |recipSumInt U d| ≤ Dstar x * eta x := hpair.2.2.2.2.2.1
    calc ((∏ q ∈ U, q : ℕ) : ℝ) * |recipSumInt U d|
        ≤ ((2 * p0) ^ l : ℝ) * |recipSumInt U d| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          exact_mod_cast hQle
      _ ≤ ((2 * p0) ^ l : ℝ) * (Dstar x * eta x) := by
          apply mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 * p0 : ℝ) ^ l * Dstar x * eta x := by ring
  exact habs_real

/-- The multiplier is bounded by `K / Qlo` when the primitive direction has
sup norm at least `Qlo` and both coordinates of `k` are bounded by `K`. -/
lemma abs_multiplier_le_Kdiv {k k' a a' ℓ : ℤ} {K : ℝ} {Qlo : ℕ}
    (hkabs : |((k : ℤ) : ℝ)| ≤ K) (hk'abs : |((k' : ℤ) : ℝ)| ≤ K)
    (hk : k = ℓ * a) (hk' : k' = ℓ * a')
    (hQpos : 0 < (Qlo : ℝ))
    (hqlo : Qlo ≤ max a.natAbs a'.natAbs) :
    |(ℓ : ℝ)| ≤ K / (Qlo : ℝ) := by
  have hdecomp := natAbs_max_decomp (k := k) (k' := k') (a := a) (a' := a') (ℓ := ℓ) hk hk'
  have hqge : (Qlo : ℝ) ≤ max ((a.natAbs : ℕ) : ℝ) ((a'.natAbs : ℕ) : ℝ) := by
    rw [← Nat.cast_max]
    exact_mod_cast hqlo
  have hqpos : 0 < max ((a.natAbs : ℕ) : ℝ) ((a'.natAbs : ℕ) : ℝ) :=
    lt_of_lt_of_le hQpos hqge
  have hℓ_abs : |(ℓ : ℝ)| = ((ℓ.natAbs : ℕ) : ℝ) := int_abs_cast_real_eq_natAbs ℓ
  have hdecompR : max ((k.natAbs : ℕ) : ℝ) ((k'.natAbs : ℕ) : ℝ) =
      ((ℓ.natAbs : ℕ) : ℝ) *
        max ((a.natAbs : ℕ) : ℝ) ((a'.natAbs : ℕ) : ℝ) := by
    rw [← Nat.cast_max, ← Nat.cast_max, hdecomp]
    push_cast
    ring
  have hq_eq : |(ℓ : ℝ)| *
        max ((a.natAbs : ℕ) : ℝ) ((a'.natAbs : ℕ) : ℝ) =
      max ((k.natAbs : ℕ) : ℝ) ((k'.natAbs : ℕ) : ℝ) := by
    rw [hℓ_abs]
    exact hdecompR.symm
  have hk_nat_abs : ((k.natAbs : ℕ) : ℝ) = |((k : ℤ) : ℝ)| :=
    (int_abs_cast_real_eq_natAbs k).symm
  have hk'_nat_abs : ((k'.natAbs : ℕ) : ℝ) = |((k' : ℤ) : ℝ)| :=
    (int_abs_cast_real_eq_natAbs k').symm
  have hmax_le : max ((k.natAbs : ℕ) : ℝ) ((k'.natAbs : ℕ) : ℝ) ≤ K := by
    rw [hk_nat_abs, hk'_nat_abs]
    exact max_le hkabs hk'abs
  have hmul_le : |(ℓ : ℝ)| *
        max ((a.natAbs : ℕ) : ℝ) ((a'.natAbs : ℕ) : ℝ) ≤ K := by
    rw [hq_eq]; exact hmax_le
  have hℓ_nn : 0 ≤ |(ℓ : ℝ)| := abs_nonneg _
  have hQle : |(ℓ : ℝ)| * (Qlo : ℝ) ≤ K := by
    have := mul_le_mul_of_nonneg_left hqge hℓ_nn
    linarith
  rw [le_div_iff₀ hQpos]
  exact hQle

end

end P312III
