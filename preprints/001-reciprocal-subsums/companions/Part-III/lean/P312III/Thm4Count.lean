import P312III.Thm4Average
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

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

/-- The `k`-th elementary symmetric sum of weights `w` on `F`. -/
def esym (F : Finset ℕ) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ F.powersetCard k, ∏ p ∈ S, w p

lemma esym_nonneg {F : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ p ∈ F, 0 ≤ w p) (k : ℕ) :
    0 ≤ esym F w k := by
  apply Finset.sum_nonneg
  intro S hS
  apply Finset.prod_nonneg
  intro p hp
  exact hw p ((Finset.mem_powersetCard.mp hS).1 hp)

lemma esym_succ_insert {F : Finset ℕ} {w : ℕ → ℝ} {a : ℕ} (ha : a ∉ F) (k : ℕ) :
    esym (insert a F) w (k + 1) = esym F w (k + 1) + w a * esym F w k := by
  classical
  unfold esym
  rw [Finset.powersetCard_succ_insert ha k]
  rw [Finset.sum_union]
  · congr 1
    rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      have hnot : a ∉ S := by
        have hSsub : S ⊆ F := (Finset.mem_powersetCard.mp hS).1
        intro haS
        exact ha (hSsub haS)
      rw [Finset.prod_insert hnot]
    · intro S hS T hT hST
      have hSa : a ∉ S := by
        have hSsub : S ⊆ F := (Finset.mem_powersetCard.mp hS).1
        intro haS; exact ha (hSsub haS)
      have hTa : a ∉ T := by
        have hTsub : T ⊆ F := (Finset.mem_powersetCard.mp hT).1
        intro haT; exact ha (hTsub haT)
      have := congrArg (fun X : Finset ℕ => X.erase a) hST
      simpa [Finset.erase_insert hSa, Finset.erase_insert hTa] using this
  · rw [Finset.disjoint_left]
    intro S hS hSimg
    rcases Finset.mem_image.mp hSimg with ⟨T, hT, hTS⟩
    rw [← hTS] at hS
    have hsub : insert a T ⊆ F := (Finset.mem_powersetCard.mp hS).1
    exact ha (hsub (Finset.mem_insert_self a T))

/-- The first two terms in the binomial expansion give a lower bound for
`(S+w)^k`. -/
lemma pow_add_ge_two_terms (S w : ℝ) (hS : 0 ≤ S) (hw : 0 ≤ w) {k : ℕ} (hk : 1 ≤ k) :
    S ^ k + (k : ℝ) * w * S ^ (k - 1) ≤ (S + w) ^ k := by
  rw [add_pow]
  let f : ℕ → ℝ := fun m => S ^ m * w ^ (k - m) * (Nat.choose k m : ℝ)
  let pairs : Finset ℕ := ({k - 1, k} : Finset ℕ)
  have hsub : pairs ⊆ Finset.range (k + 1) := by
    intro m hm
    simp only [pairs, Finset.mem_insert, Finset.mem_singleton] at hm
    rw [Finset.mem_range]
    rcases hm with rfl | rfl <;> omega
  have hnonneg : ∀ m ∈ Finset.range (k + 1), m ∉ pairs → 0 ≤ f m := by
    intro m hm hnot
    dsimp only [f]
    positivity
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have hdist : k - 1 ≠ k := by omega
  have hpairs : (∑ m ∈ pairs, f m) = S ^ k + (k : ℝ) * w * S ^ (k - 1) := by
    dsimp only [pairs]
    rw [Finset.sum_pair hdist]
    have h1 : k - (k - 1) = 1 := by omega
    have h2 : k - k = 0 := by omega
    have hchoose : Nat.choose k (k - 1) = k := by
      rw [Nat.choose_symm (by omega : 1 ≤ k)]
      exact Nat.choose_one_right k
    simp only [f, h1, h2, pow_one, pow_zero, mul_one, hchoose, Nat.choose_self, Nat.cast_one]
    ring
  calc S ^ k + (k : ℝ) * w * S ^ (k - 1)
      = ∑ m ∈ pairs, f m := hpairs.symm
    _ ≤ ∑ m ∈ Finset.range (k + 1),
          S ^ m * w ^ (k - m) * (Nat.choose k m : ℝ) := hsum

/-- Elementary symmetric sum bound by the power of the total sum divided by
`k!`. -/
lemma esym_le_pow_div_fact {F : Finset ℕ} {w : ℕ → ℝ}
    (hw : ∀ p ∈ F, 0 ≤ w p) (k : ℕ) :
    esym F w k ≤ (∑ p ∈ F, w p) ^ k / (Nat.factorial k : ℝ) := by
  classical
  revert hw k
  induction F using Finset.induction_on with
  | empty =>
      intro hw k
      by_cases hk : k = 0
      · subst k
        simp [esym]
      · have hempty : (∅ : Finset ℕ).powersetCard k = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro S hS
          rw [Finset.mem_powersetCard] at hS
          have hS0 : S = ∅ := Finset.subset_empty.mp hS.1
          rw [hS0] at hS
          simp at hS
          exact hk hS.symm
        simp [esym, hempty, hk]
  | insert a F ha ih =>
      intro hw k
      rcases k with _ | k
      · simp [esym]
      · rw [esym_succ_insert ha k]
        have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a F)
        have hwF : ∀ p ∈ F, 0 ≤ w p :=
          fun p hp => hw p (Finset.mem_insert_of_mem hp)
        have hsum_insert : (∑ p ∈ insert a F, w p) = (∑ p ∈ F, w p) + w a := by
          rw [Finset.sum_insert ha, add_comm]
        rw [hsum_insert]
        set S : ℝ := ∑ p ∈ F, w p
        have hS : 0 ≤ S := Finset.sum_nonneg hwF
        have ih_k : esym F w (k + 1) ≤ S ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
          simpa [S] using ih hwF (k + 1)
        have ih_k' : esym F w k ≤ S ^ k / (Nat.factorial k : ℝ) := by
          simpa [S] using ih hwF k
        have hfac_pos : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) := by
          exact_mod_cast Nat.factorial_pos (k + 1)
        have hfac_pos' : (0 : ℝ) < (Nat.factorial k : ℝ) := by
          exact_mod_cast Nat.factorial_pos k
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hmul : w a * esym F w k ≤ w a * (S ^ k / (Nat.factorial k : ℝ)) :=
          mul_le_mul_of_nonneg_left ih_k' hwa
        have hpow := pow_add_ge_two_terms S (w a) hS hwa (k := k + 1) (by omega)
        have hcast_fac : ((Nat.factorial (k + 1) : ℕ) : ℝ) =
            ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        have hcombine :
            S ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) +
                w a * (S ^ k / (Nat.factorial k : ℝ)) =
              (S ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * w a * S ^ k) /
                (Nat.factorial (k + 1) : ℝ) := by
          rw [hcast_fac]
          field_simp [ne_of_gt hfac_pos', ne_of_gt hk1_pos]
        have hdiv_le :
            (S ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * w a * S ^ k) /
                (Nat.factorial (k + 1) : ℝ) ≤
              (S + w a) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
          apply div_le_div_of_nonneg_right hpow (le_of_lt hfac_pos)
        calc esym F w (k + 1) + w a * esym F w k
            ≤ S ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) +
                w a * (S ^ k / (Nat.factorial k : ℝ)) := by
              exact add_le_add ih_k hmul
          _ = (S ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * w a * S ^ k) /
                (Nat.factorial (k + 1) : ℝ) := hcombine
          _ ≤ (S + w a) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := hdiv_le

/-- Projective representatives wrapped to depend on `p` without typeclass
assumptions. -/
noncomputable def projRepAt (p : ℕ) : Finset (ZMod p × ZMod p) :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    projRep p
  else ∅

/-- Projective class of an integer pair, wrapped to depend on `p` without
typeclass assumptions. -/
noncomputable def projClassAt (p : ℕ) (c : ℤ × ℤ) : ZMod p × ZMod p :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    projClass p (c.1 : ZMod p) (c.2 : ZMod p)
  else (0, 0)

lemma projRepAt_prime {p : ℕ} (hp : p.Prime) :
    projRepAt p = @projRep p ⟨hp⟩ := by
  unfold projRepAt
  rw [dite_eq_left hp]

lemma projClassAt_prime {p : ℕ} (hp : p.Prime) (c : ℤ × ℤ) :
    projClassAt p c = @projClass p ⟨hp⟩ (c.1 : ZMod p) (c.2 : ZMod p) := by
  unfold projClassAt
  rw [dite_eq_left hp]

lemma projClassAt_mem {p : ℕ} (hp : p.Prime) {c : ℤ × ℤ}
    (hcop : Nat.Coprime c.1.natAbs c.2.natAbs) :
    projClassAt p c ∈ projRepAt p := by
  rw [projClassAt_prime hp, projRepAt_prime hp]
  letI : Fact p.Prime := ⟨hp⟩
  apply mem_projRep_class
  exact zmod_pair_ne_zero_of_coprime hp hcop

/-- Equal projective classes force the cross product to vanish modulo `p`. -/
lemma cross_zmod_eq_zero_of_projClass_eq {p : ℕ} [Fact p.Prime]
    {r s r' s' : ZMod p} (h1 : (r, s) ≠ (0, 0)) (h2 : (r', s') ≠ (0, 0))
    (heq : projClass p r s = projClass p r' s') :
    r * s' - r' * s = 0 := by
  classical
  unfold projClass at heq
  by_cases hr : r = 0
  · rw [if_pos hr] at heq
    by_cases hr' : r' = 0
    · rw [if_pos hr'] at heq
      simp [hr, hr']
    · rw [if_neg hr'] at heq
      have hf : (0 : ZMod p) = 1 := congrArg Prod.fst heq
      exact absurd hf zero_ne_one
  · rw [if_neg hr] at heq
    by_cases hr' : r' = 0
    · rw [if_pos hr'] at heq
      have hf : (1 : ZMod p) = 0 := congrArg Prod.fst heq
      exact absurd hf.symm zero_ne_one
    · rw [if_neg hr'] at heq
      have hsecond : s * r⁻¹ = s' * r'⁻¹ := congrArg Prod.snd heq
      have hmul : s * r' = s' * r := by
        calc s * r' = (s * r⁻¹) * (r * r') := by
              field_simp [hr]
          _ = (s' * r'⁻¹) * (r * r') := by rw [hsecond]
          _ = s' * r := by field_simp [hr']
      calc r * s' - r' * s = r * s' - s * r' := by ring
        _ = 0 := by rw [mul_comm r s', hmul, sub_self]

/-- Two primitive pairs with positive first coordinate and vanishing cross
product are equal. -/
lemma eq_of_cross_eq_zero {a a' b b' : ℤ}
    (ha : 0 < a) (hb : 0 < b)
    (hca : Nat.Coprime a.natAbs a'.natAbs)
    (hcb : Nat.Coprime b.natAbs b'.natAbs)
    (h : a * b' - b * a' = 0) : (a, a') = (b, b') := by
  classical
  have hEq : a * b' = b * a' := sub_eq_zero.mp h
  have hdiv : a ∣ b := by
    apply Int.dvd_of_dvd_mul_right_of_gcd_one (b := a') (c := b)
    · rw [mul_comm a' b]
      exact ⟨b', hEq.symm⟩
    · rw [Int.gcd_def]
      exact hca.gcd_eq_one
  rcases hdiv with ⟨k, hk⟩
  have hk_pos : 0 < k := by
    have hb' : 0 < b := hb
    rw [hk] at hb'
    nlinarith
  have ha_ne : a ≠ 0 := by omega
  have hb'_eq : b' = a' * k := by
    have hh : a * b' = a * (a' * k) := by
      rw [hEq, hk]
      ring
    exact mul_left_cancel₀ ha_ne hh
  have hk_dvd : k.natAbs ∣ Nat.gcd b.natAbs b'.natAbs := by
    apply Nat.dvd_gcd
    · rw [hk, Int.natAbs_mul]
      exact ⟨a.natAbs, by ring⟩
    · rw [hb'_eq, Int.natAbs_mul]
      exact ⟨a'.natAbs, by ring⟩
  rw [hcb.gcd_eq_one] at hk_dvd
  have hk_abs : k.natAbs = 1 := Nat.dvd_one.mp hk_dvd
  have hk_one : k = 1 := by
    have h_abs : |k| = (1 : ℤ) := by
      rw [int_abs_eq_natAbs, hk_abs]
      simp
    rw [abs_of_pos hk_pos] at h_abs
    exact h_abs
  have hb_eq : b = a := by
    rw [hk, hk_one, mul_one]
  have hb'_eq' : b' = a' := by
    rw [hb'_eq, hk_one, mul_one]
  exact Prod.ext hb_eq.symm hb'_eq'.symm

/-- General injection bound: sum of products of weights over a finite set of
objects injectively mapped to tuples of projective representatives. -/
lemma sum_prod_le_prod_sum
    {D : Type*} [DecidableEq D]
    (Ds : Finset D) (B : Finset ℕ)
    (g : (p : ℕ) → D → ZMod p × ZMod p)
    (rep : (p : ℕ) → Finset (ZMod p × ZMod p))
    (f : (p : ℕ) → ZMod p × ZMod p → ℝ)
    (hmaps : ∀ p ∈ B, ∀ c ∈ Ds, g p c ∈ rep p)
    (hinj : ∀ c ∈ Ds, ∀ c' ∈ Ds, (∀ p ∈ B, g p c = g p c') → c = c')
    (hf : ∀ p ∈ B, ∀ x, 0 ≤ f p x) :
    (∑ c ∈ Ds, ∏ p ∈ B, f p (g p c)) ≤
      ∏ p ∈ B, ∑ x ∈ rep p, f p x := by
  classical
  revert hmaps hinj hf
  revert Ds
  induction B using Finset.induction_on with
  | empty =>
      intro Ds hmaps hinj hf
      rw [Finset.prod_empty]
      have hcard : Ds.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro c hc c' hc'
        apply hinj c hc c' hc'
        intro p hp
        simp at hp
      have hsum : (∑ c ∈ Ds, ∏ p ∈ (∅ : Finset ℕ), f p (g p c)) = (Ds.card : ℝ) := by
        calc (∑ c ∈ Ds, ∏ p ∈ (∅ : Finset ℕ), f p (g p c))
            = ∑ _c ∈ Ds, (1 : ℝ) := by
                apply Finset.sum_congr rfl
                intro c hc
                rw [Finset.prod_empty]
          _ = (Ds.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum]
      exact_mod_cast hcard
  | insert a B ha ih =>
      intro Ds hmaps hinj hf
      have hmapsB : ∀ p ∈ B, ∀ c ∈ Ds, g p c ∈ rep p :=
        fun p hp c hc => hmaps p (Finset.mem_insert_of_mem hp) c hc
      have hfB : ∀ p ∈ B, ∀ x, 0 ≤ f p x :=
        fun p hp x => hf p (Finset.mem_insert_of_mem hp) x
      have hprod_insert : (∏ p ∈ insert a B, ∑ x ∈ rep p, f p x) =
          (∑ x ∈ rep a, f a x) * (∏ p ∈ B, ∑ x ∈ rep p, f p x) := by
        rw [Finset.prod_insert ha]
      rw [hprod_insert]
      have hLHS : (∑ c ∈ Ds, ∏ p ∈ insert a B, f p (g p c)) =
          ∑ c ∈ Ds, f a (g a c) * ∏ p ∈ B, f p (g p c) := by
        apply Finset.sum_congr rfl
        intro c hc
        rw [Finset.prod_insert ha]
      rw [hLHS]
      have hfiber := Finset.sum_fiberwise_of_maps_to (s := Ds) (t := rep a)
        (g := fun c => g a c) (f := fun c => f a (g a c) * ∏ p ∈ B, f p (g p c))
        (fun c hc => hmaps a (Finset.mem_insert_self a B) c hc)
      rw [← hfiber]
      calc
        (∑ x ∈ rep a, ∑ c ∈ Ds.filter (fun c => g a c = x),
            f a (g a c) * ∏ p ∈ B, f p (g p c))
            ≤ ∑ x ∈ rep a, f a x * (∏ p ∈ B, ∑ y ∈ rep p, f p y) := by
              apply Finset.sum_le_sum
              intro x hx
              let Dsx := Ds.filter fun c => g a c = x
              have hsum_fiber :
                  (∑ c ∈ Dsx, f a (g a c) * ∏ p ∈ B, f p (g p c)) =
                    f a x * (∑ c ∈ Dsx, ∏ p ∈ B, f p (g p c)) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro c hc
                have hc' := Finset.mem_filter.mp hc
                have hga : g a c = x := hc'.2
                rw [hga]
              rw [hsum_fiber]
              have hmaps_x : ∀ p ∈ B, ∀ c ∈ Dsx, g p c ∈ rep p := by
                intro p hp c hc
                exact hmapsB p hp c (Finset.mem_filter.mp hc).1
              have hinj_x : ∀ c ∈ Dsx, ∀ c' ∈ Dsx,
                  (∀ p ∈ B, g p c = g p c') → c = c' := by
                intro c hc c' hc' hEq
                apply hinj c (Finset.mem_filter.mp hc).1 c' (Finset.mem_filter.mp hc').1
                intro p hp
                rw [Finset.mem_insert] at hp
                rcases hp with rfl | hpB
                · exact (Finset.mem_filter.mp hc).2.trans (Finset.mem_filter.mp hc').2.symm
                · exact hEq p hpB
              have hih_x := ih Dsx hmaps_x hinj_x hfB
              apply mul_le_mul_of_nonneg_left hih_x
              exact hf a (Finset.mem_insert_self a B) x
        _ = (∑ x ∈ rep a, f a x) * (∏ p ∈ B, ∑ y ∈ rep p, f p y) := by
              rw [Finset.sum_mul]

/-- `dirClassSqSum` wrapped to depend on `p` without typeclass assumptions. -/
noncomputable def dirClassSqSumAt (B p : ℕ) : ℝ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    dirClassSqSum p B
  else 0

lemma dirClassSqSumAt_prime {B p : ℕ} (hp : p.Prime) :
    dirClassSqSumAt B p = @dirClassSqSum p B ⟨hp⟩ := by
  unfold dirClassSqSumAt
  rw [dite_eq_left hp]

lemma sum_projRepAt_dirCount_sq {B p : ℕ} (hp : p.Prime) :
    (∑ x ∈ projRepAt p, (dirCount p B x.1 x.2 : ℝ) ^ 2) =
      dirClassSqSumAt B p := by
  rw [dirClassSqSumAt_prime hp, projRepAt_prime hp]
  letI : Fact p.Prime := ⟨hp⟩
  exact (dirClassSqSum_eq_sum_projRep (p := p) (H := B)).symm

/-- Sum of squared local lattice counts over directions, bounded by the product
of the projective square sums over a small set of primes. -/
lemma sum_prod_dirCount_sq_le {F : Finset ℕ} {B0 : ℕ} {Bset : Finset ℕ}
    {j p0 Qhi : ℕ} {Ds : Finset (ℤ × ℤ)}
    (hFp : ∀ p ∈ F, p.Prime) (hFge : ∀ p ∈ F, p0 ≤ p)
    (hBsub : Bset ⊆ F) (hBcard : Bset.card = j)
    (hDs_prim : ∀ c ∈ Ds, 0 < c.1 ∧ Nat.Coprime c.1.natAbs c.2.natAbs)
    (hDs_bound : ∀ c ∈ Ds, max c.1.natAbs c.2.natAbs ≤ Qhi)
    (hprod : 8 * Qhi ^ 2 < p0 ^ j) :
    (∑ c ∈ Ds, ∏ p ∈ Bset, ((dirCountAt B0 c.1 c.2 p : ℝ) ^ 2)) ≤
      ∏ p ∈ Bset, dirClassSqSumAt B0 p := by
  classical
  let g : (p : ℕ) → (ℤ × ℤ) → ZMod p × ZMod p :=
    fun p c => projClassAt p c
  let rep : (p : ℕ) → Finset (ZMod p × ZMod p) := fun p => projRepAt p
  let f : (p : ℕ) → ZMod p × ZMod p → ℝ :=
    fun p x => (dirCount p B0 x.1 x.2 : ℝ) ^ 2
  have hmaps : ∀ p ∈ Bset, ∀ c ∈ Ds, g p c ∈ rep p := by
    intro p hp c hc
    have hpp : p.Prime := hFp p (hBsub hp)
    exact projClassAt_mem hpp (hDs_prim c hc).2
  have hinj : ∀ c ∈ Ds, ∀ c' ∈ Ds,
      (∀ p ∈ Bset, g p c = g p c') → c = c' := by
    intro c hc c' hc' hEq
    have hcprim := hDs_prim c hc
    have hc'prim := hDs_prim c' hc'
    let Δ : ℤ := c.1 * c'.2 - c'.1 * c.2
    have hΔ_dvd : ∀ p ∈ Bset, p ∣ Δ.natAbs := by
      intro p hp
      have hpp : p.Prime := hFp p (hBsub hp)
      letI : Fact p.Prime := ⟨hpp⟩
      have hpeq : @projClass p ⟨hpp⟩ (c.1 : ZMod p) (c.2 : ZMod p) =
          @projClass p ⟨hpp⟩ (c'.1 : ZMod p) (c'.2 : ZMod p) := by
        have h := hEq p hp
        simpa [g, projClassAt_prime hpp] using h
      have h1 : ((c.1 : ZMod p), (c.2 : ZMod p)) ≠ (0, 0) :=
        zmod_pair_ne_zero_of_coprime hpp hcprim.2
      have h2 : ((c'.1 : ZMod p), (c'.2 : ZMod p)) ≠ (0, 0) :=
        zmod_pair_ne_zero_of_coprime hpp hc'prim.2
      have hcross := cross_zmod_eq_zero_of_projClass_eq h1 h2 hpeq
      have hΔ_zmod : ((Δ : ℤ) : ZMod p) = 0 := by
        dsimp [Δ]
        push_cast
        exact hcross
      have hpdvd : (p : ℤ) ∣ Δ :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd Δ p).mp hΔ_zmod
      have h := Int.natAbs_dvd_natAbs.mpr hpdvd
      simpa using h
    have hP_dvd : (∏ p ∈ Bset, p) ∣ Δ.natAbs :=
      prod_primes_dvd (fun p hp => hFp p (hBsub hp)) hΔ_dvd
    by_cases hΔ0 : Δ = 0
    · have hcross : c.1 * c'.2 - c'.1 * c.2 = 0 := hΔ0
      exact eq_of_cross_eq_zero hcprim.1 hc'prim.1 hcprim.2 hc'prim.2 hcross
    · exfalso
      have hΔpos : 0 < Δ.natAbs := Int.natAbs_pos.mpr hΔ0
      have hP_le : (∏ p ∈ Bset, p) ≤ Δ.natAbs := Nat.le_of_dvd hΔpos hP_dvd
      have hP_ge : p0 ^ j ≤ ∏ p ∈ Bset, p := by
        have hle : ∏ p ∈ Bset, p0 ≤ ∏ p ∈ Bset, p := by
          apply Finset.prod_le_prod
          intro p hp; exact hFge p (hBsub hp)
        rw [Finset.prod_const, hBcard] at hle
        exact hle
      have hΔ_bound : Δ.natAbs ≤ 2 * Qhi ^ 2 := by
        have hc1 : |c.1| ≤ (Qhi : ℤ) := by
          rw [int_abs_eq_natAbs]
          have : c.1.natAbs ≤ Qhi := le_trans (le_max_left _ _) (hDs_bound c hc)
          exact_mod_cast this
        have hc2 : |c.2| ≤ (Qhi : ℤ) := by
          rw [int_abs_eq_natAbs]
          have : c.2.natAbs ≤ Qhi := le_trans (le_max_right _ _) (hDs_bound c hc)
          exact_mod_cast this
        have hc'1 : |c'.1| ≤ (Qhi : ℤ) := by
          rw [int_abs_eq_natAbs]
          have : c'.1.natAbs ≤ Qhi := le_trans (le_max_left _ _) (hDs_bound c' hc')
          exact_mod_cast this
        have hc'2 : |c'.2| ≤ (Qhi : ℤ) := by
          rw [int_abs_eq_natAbs]
          have : c'.2.natAbs ≤ Qhi := le_trans (le_max_right _ _) (hDs_bound c' hc')
          exact_mod_cast this
        have hQnn : (0 : ℤ) ≤ (Qhi : ℤ) := by exact_mod_cast Nat.zero_le Qhi
        have h1 : |c.1 * c'.2| ≤ (Qhi : ℤ) ^ 2 := by
          rw [abs_mul]
          calc |c.1| * |c'.2| ≤ (Qhi : ℤ) * (Qhi : ℤ) :=
                mul_le_mul hc1 hc'2 (abs_nonneg _) hQnn
            _ = (Qhi : ℤ) ^ 2 := by ring
        have h2 : |c'.1 * c.2| ≤ (Qhi : ℤ) ^ 2 := by
          rw [abs_mul]
          calc |c'.1| * |c.2| ≤ (Qhi : ℤ) * (Qhi : ℤ) :=
                mul_le_mul hc'1 hc2 (abs_nonneg _) hQnn
            _ = (Qhi : ℤ) ^ 2 := by ring
        have hZ : |Δ| ≤ 2 * (Qhi : ℤ) ^ 2 := by
          dsimp [Δ]
          calc |c.1 * c'.2 - c'.1 * c.2| ≤ |c.1 * c'.2| + |c'.1 * c.2| := abs_sub _ _
            _ ≤ (Qhi : ℤ) ^ 2 + (Qhi : ℤ) ^ 2 := add_le_add h1 h2
            _ = 2 * (Qhi : ℤ) ^ 2 := by ring
        have hZnat : ((Δ.natAbs : ℕ) : ℤ) ≤ ((2 * Qhi ^ 2 : ℕ) : ℤ) := by
          rw [← int_abs_eq_natAbs Δ]
          simpa using hZ
        exact_mod_cast hZnat
      have hcontra : 8 * Qhi ^ 2 < 2 * Qhi ^ 2 := by
        calc 8 * Qhi ^ 2 < p0 ^ j := hprod
          _ ≤ ∏ p ∈ Bset, p := hP_ge
          _ ≤ Δ.natAbs := hP_le
          _ ≤ 2 * Qhi ^ 2 := hΔ_bound
      have hle' : 2 * Qhi ^ 2 ≤ 8 * Qhi ^ 2 := by nlinarith [Nat.zero_le Qhi]
      omega
  have hf : ∀ p ∈ Bset, ∀ x, 0 ≤ f p x := by
    intro p hp x
    positivity
  have hmain := sum_prod_le_prod_sum (Ds := Ds) (B := Bset) (g := g) (rep := rep) (f := f)
    hmaps hinj hf
  -- rewrite left side
  have hLHS : (∑ c ∈ Ds, ∏ p ∈ Bset, ((dirCountAt B0 c.1 c.2 p : ℝ) ^ 2)) =
      ∑ c ∈ Ds, ∏ p ∈ Bset, f p (g p c) := by
    apply Finset.sum_congr rfl
    intro c hc
    apply Finset.prod_congr rfl
    intro p hp
    have hpp : p.Prime := hFp p (hBsub hp)
    letI : Fact p.Prime := ⟨hpp⟩
    have hne : ((c.1 : ZMod p), (c.2 : ZMod p)) ≠ (0, 0) :=
      zmod_pair_ne_zero_of_coprime hpp (hDs_prim c hc).2
    dsimp [f, g]
    rw [dirCountAt_prime hpp, projClassAt_prime hpp]
    rw [← dirCount_projClass (p := p) B0 (c.1 : ZMod p) (c.2 : ZMod p) hne]
  rw [hLHS]
  calc (∑ c ∈ Ds, ∏ p ∈ Bset, f p (g p c))
      ≤ ∏ p ∈ Bset, ∑ x ∈ rep p, f p x := hmain
    _ = ∏ p ∈ Bset, dirClassSqSumAt B0 p := by
          apply Finset.prod_congr rfl
          intro p hp
          have hpp : p.Prime := hFp p (hBsub hp)
          exact sum_projRepAt_dirCount_sq (B := B0) hpp

/-- Existence of an ordered partition of a set of size `f` into blocks of
sizes `j, j, f - 2j`. -/
lemma exists_partition_triple {S : Finset ℕ} {f j : ℕ}
    (hcard : S.card = f) (h2j : 2 * j ≤ f) :
    ∃ B1 B2 T : Finset ℕ,
      B1 ⊆ S ∧ B2 ⊆ S ∧ T ⊆ S ∧
      B1.card = j ∧ B2.card = j ∧ T.card = f - 2 * j ∧
      Disjoint B1 B2 ∧ Disjoint B1 T ∧ Disjoint B2 T ∧
      B1 ∪ B2 ∪ T = S := by
  classical
  have hjf : j ≤ S.card := by omega
  obtain ⟨B1, hB1sub, hB1card⟩ := Finset.exists_subset_card_eq (s := S) hjf
  let R := S \ B1
  have hRcard : R.card = f - j := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset hB1sub, hcard, hB1card]
  have hjR : j ≤ R.card := by omega
  obtain ⟨B2, hB2subR, hB2card⟩ := Finset.exists_subset_card_eq (s := R) hjR
  have hB2sub : B2 ⊆ S :=
    fun p hp => (Finset.mem_sdiff.mp (hB2subR hp)).1
  have hdisj12 : Disjoint B1 B2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_sdiff.mp (hB2subR hp2)).2 hp1
  let T := S \ (B1 ∪ B2)
  have hB12sub : B1 ∪ B2 ⊆ S := Finset.union_subset hB1sub hB2sub
  have hTsub : T ⊆ S := Finset.sdiff_subset
  have hunion : B1 ∪ B2 ∪ T = S := by
    ext p
    constructor
    · intro hp
      rcases Finset.mem_union.mp hp with hp12 | hpT
      · rcases Finset.mem_union.mp hp12 with hp1 | hp2
        · exact hB1sub hp1
        · exact hB2sub hp2
      · exact (Finset.mem_sdiff.mp hpT).1
    · intro hp
      by_cases h12 : p ∈ B1 ∪ B2
      · rw [Finset.mem_union]; exact Or.inl h12
      · rw [Finset.mem_union]
        exact Or.inr (Finset.mem_sdiff.mpr ⟨hp, h12⟩)
  have hTcard : T.card = f - 2 * j := by
    dsimp [T]
    rw [Finset.card_sdiff_of_subset hB12sub]
    have hUcard : (B1 ∪ B2).card = j + j := by
      rw [Finset.card_union_of_disjoint hdisj12, hB1card, hB2card]
    rw [hUcard, hcard]
    omega
  have hdisj1T : Disjoint B1 T := by
    rw [Finset.disjoint_left]
    intro p hp1 hpT
    exact (Finset.mem_sdiff.mp hpT).2 (Finset.mem_union_left _ hp1)
  have hdisj2T : Disjoint B2 T := by
    rw [Finset.disjoint_left]
    intro p hp2 hpT
    exact (Finset.mem_sdiff.mp hpT).2 (Finset.mem_union_right _ hp2)
  exact ⟨B1, B2, T, hB1sub, hB2sub, hTsub, hB1card, hB2card, hTcard,
    hdisj12, hdisj1T, hdisj2T, hunion⟩

lemma prod_partition_eq {r : ℕ → ℝ} {B1 B2 T S : Finset ℕ}
    (hdisj12 : Disjoint B1 B2) (hdisj1T : Disjoint B1 T)
    (hdisj2T : Disjoint B2 T) (hunion : B1 ∪ B2 ∪ T = S) :
    (∏ p ∈ S, r p) =
      (∏ p ∈ B1, r p) * (∏ p ∈ B2, r p) * (∏ p ∈ T, r p) := by
  rw [← hunion]
  have hdisjU : Disjoint (B1 ∪ B2) T := by
    rw [Finset.disjoint_left]
    intro p hpU hpT
    rw [Finset.mem_union] at hpU
    rcases hpU with hp1 | hp2
    · exact Finset.disjoint_left.mp hdisj1T hp1 hpT
    · exact Finset.disjoint_left.mp hdisj2T hp2 hpT
  rw [Finset.prod_union hdisjU, Finset.prod_union hdisj12]

/-- Bound on an elementary symmetric sum by splitting `f` slots into blocks
of sizes `j`, `j` and `f - 2j`, using AM-GM on the two equal blocks. -/
lemma esym_le_choose_mul {F : Finset ℕ} {r : ℕ → ℝ}
    (hr : ∀ p, 0 ≤ r p) {f j : ℕ} (h2j : 2 * j ≤ f) :
    esym F r f ≤
      (Nat.choose F.card j : ℝ) *
        esym F (fun p => (r p) ^ 2) j *
        esym F r (f - 2 * j) := by
  classical
  let Pj : Finset (Finset ℕ) := F.powersetCard j
  let PT : Finset (Finset ℕ) := F.powersetCard (f - 2 * j)
  let W : Finset ℕ → ℝ := fun S => ∏ p ∈ S, r p
  let A : Finset (Finset ℕ) := F.powersetCard f
  let Triples : Finset ((Finset ℕ × Finset ℕ) × Finset ℕ) := (Pj ×ˢ Pj) ×ˢ PT
  let G : ((Finset ℕ × Finset ℕ) × Finset ℕ) → ℝ :=
    fun t => W t.1.1 * W t.1.2 * W t.2
  have hW_nonneg : ∀ S, 0 ≤ W S := by
    intro S
    apply Finset.prod_nonneg
    intro p hp
    exact hr p
  have hex_part : ∀ S ∈ A, ∃ t ∈ Triples, G t = W S ∧
      t.1.1 ∪ t.1.2 ∪ t.2 = S := by
    intro S hSA
    have hSsub : S ⊆ F := (Finset.mem_powersetCard.mp hSA).1
    have hScard : S.card = f := (Finset.mem_powersetCard.mp hSA).2
    obtain ⟨B1, B2, T, hB1S, hB2S, hTS, hB1c, hB2c, hTc, hd12, hd1T, hd2T, hun⟩ :=
      exists_partition_triple hScard h2j
    refine ⟨((B1, B2), T), ?_, ?_, hun⟩
    · apply Finset.mem_product.mpr
      constructor
      · apply Finset.mem_product.mpr
        constructor
        · exact Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hB1S hSsub, hB1c⟩
        · exact Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hB2S hSsub, hB2c⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hTS hSsub, hTc⟩
    · dsimp [G, W]
      exact (prod_partition_eq (r := r) hd12 hd1T hd2T hun).symm
  let φ : Finset ℕ → ((Finset ℕ × Finset ℕ) × Finset ℕ) := fun S =>
    if h : S ∈ A then Classical.choose (hex_part S h) else ((∅, ∅), ∅)
  have hφ_mem : ∀ S ∈ A, φ S ∈ Triples := by
    intro S hS
    dsimp only [φ]
    rw [dif_pos hS]
    exact (Classical.choose_spec (hex_part S hS)).1
  have hφ_w : ∀ S ∈ A, G (φ S) = W S := by
    intro S hS
    dsimp only [φ]
    rw [dif_pos hS]
    exact (Classical.choose_spec (hex_part S hS)).2.1
  have hφ_union : ∀ S ∈ A, (φ S).1.1 ∪ (φ S).1.2 ∪ (φ S).2 = S := by
    intro S hS
    dsimp only [φ]
    rw [dif_pos hS]
    exact (Classical.choose_spec (hex_part S hS)).2.2
  have hφ_inj : Set.InjOn φ (A : Set (Finset ℕ)) := by
    intro S hS S' hS' heq
    have hu := hφ_union S hS
    have hu' := hφ_union S' hS'
    rw [← hu, ← hu', heq]
  have himg_sub : A.image φ ⊆ Triples := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨S, hS, rfl⟩
    exact hφ_mem S hS
  have hstep1 : (∑ S ∈ A, W S) ≤ ∑ t ∈ Triples, G t := by
    have hsum_image : (∑ S ∈ A, W S) = ∑ t ∈ A.image φ, G t := by
      calc (∑ S ∈ A, W S) = ∑ S ∈ A, G (φ S) := by
            apply Finset.sum_congr rfl
            intro S hS
            exact (hφ_w S hS).symm
        _ = ∑ t ∈ A.image φ, G t := by
            exact (Finset.sum_image (s := A) (g := φ) hφ_inj).symm
    rw [hsum_image]
    apply Finset.sum_le_sum_of_subset_of_nonneg himg_sub
    intro t htT htNot
    dsimp [G]
    exact mul_nonneg (mul_nonneg (hW_nonneg _) (hW_nonneg _)) (hW_nonneg _)
  have hTriple_eq : (∑ t ∈ Triples, G t) =
      ∑ B1 ∈ Pj, ∑ B2 ∈ Pj, ∑ T ∈ PT, W B1 * W B2 * W T := by
    dsimp only [Triples, G]
    rw [Finset.sum_product, Finset.sum_product]
  have hAM : ∀ B1 ∈ Pj, ∀ B2 ∈ Pj, ∀ T ∈ PT,
      W B1 * W B2 * W T ≤
        ((W B1) ^ 2 * W T + (W B2) ^ 2 * W T) / 2 := by
    intro B1 h1 B2 h2 T hT
    have hw1 : 0 ≤ W B1 := hW_nonneg B1
    have hw2 : 0 ≤ W B2 := hW_nonneg B2
    have hwt : 0 ≤ W T := hW_nonneg T
    nlinarith [sq_nonneg (W B1 - W B2)]
  let Sum1 := ∑ B1 ∈ Pj, ∑ B2 ∈ Pj, ∑ T ∈ PT, (W B1) ^ 2 * W T
  let Sum2 := ∑ B1 ∈ Pj, ∑ B2 ∈ Pj, ∑ T ∈ PT, (W B2) ^ 2 * W T
  have hAMsum :
      (∑ B1 ∈ Pj, ∑ B2 ∈ Pj, ∑ T ∈ PT, W B1 * W B2 * W T) ≤
        (Sum1 + Sum2) / 2 := by
    calc
      (∑ B1 ∈ Pj, ∑ B2 ∈ Pj, ∑ T ∈ PT, W B1 * W B2 * W T)
          ≤ ∑ B1 ∈ Pj, ∑ B2 ∈ Pj, ∑ T ∈ PT,
              ((W B1) ^ 2 * W T + (W B2) ^ 2 * W T) / 2 := by
            apply Finset.sum_le_sum
            intro B1 h1
            apply Finset.sum_le_sum
            intro B2 h2
            apply Finset.sum_le_sum
            intro T hT
            exact hAM B1 h1 B2 h2 T hT
      _ = (Sum1 + Sum2) / 2 := by
            dsimp only [Sum1, Sum2]
            simp_rw [add_div]
            simp_rw [Finset.sum_add_distrib]
            simp_rw [← Finset.sum_div]
  let ET := ∑ T ∈ PT, W T
  let EJ := ∑ B1 ∈ Pj, (W B1) ^ 2
  have hSum1 : Sum1 = ((Pj.card : ℝ) * ET) * EJ := by
    dsimp only [Sum1]
    have hinner : ∀ B1 : Finset ℕ,
        (∑ B2 ∈ Pj, ∑ T ∈ PT, (W B1) ^ 2 * W T) =
          (Pj.card : ℝ) * ((W B1) ^ 2 * ET) := by
      intro B1
      have hTsum : (∑ T ∈ PT, (W B1) ^ 2 * W T) = (W B1) ^ 2 * ET := by
        dsimp only [ET]
        rw [Finset.mul_sum]
      calc
        (∑ B2 ∈ Pj, ∑ T ∈ PT, (W B1) ^ 2 * W T)
            = ∑ _B2 ∈ Pj, ((W B1) ^ 2 * ET) := by
              apply Finset.sum_congr rfl
              intro B2 hB2
              exact hTsum
        _ = (Pj.card : ℝ) * ((W B1) ^ 2 * ET) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    calc
      (∑ B1 ∈ Pj, ∑ B2 ∈ Pj, ∑ T ∈ PT, (W B1) ^ 2 * W T)
          = ∑ B1 ∈ Pj, (Pj.card : ℝ) * ((W B1) ^ 2 * ET) := by
            apply Finset.sum_congr rfl
            intro B1 hB1
            exact hinner B1
      _ = ((Pj.card : ℝ) * ET) * EJ := by
            rw [← Finset.mul_sum]
            have hsumEJ : (∑ B1 ∈ Pj, (W B1) ^ 2 * ET) = ET * EJ := by
              rw [← Finset.sum_mul, mul_comm]
            rw [hsumEJ]
            ring
  have hSum2 : Sum2 = ((Pj.card : ℝ) * ET) * EJ := by
    dsimp only [Sum2]
    have hTsum : ∀ B2 : Finset ℕ,
        (∑ T ∈ PT, (W B2) ^ 2 * W T) = (W B2) ^ 2 * ET := by
      intro B2
      dsimp only [ET]
      rw [Finset.mul_sum]
    calc
      (∑ B1 ∈ Pj, ∑ B2 ∈ Pj, ∑ T ∈ PT, (W B2) ^ 2 * W T)
          = ∑ B1 ∈ Pj, ∑ B2 ∈ Pj, (W B2) ^ 2 * ET := by
            apply Finset.sum_congr rfl
            intro B1 hB1
            apply Finset.sum_congr rfl
            intro B2 hB2
            exact hTsum B2
      _ = ∑ B1 ∈ Pj, (EJ * ET) := by
            apply Finset.sum_congr rfl
            intro B1 hB1
            dsimp only [EJ]
            rw [Finset.sum_mul]
      _ = ((Pj.card : ℝ) * ET) * EJ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
  have hcardPj : Pj.card = Nat.choose F.card j := by
    dsimp only [Pj]
    exact Finset.card_powersetCard j F
  have hEJ : EJ = esym F (fun p => (r p) ^ 2) j := by
    dsimp only [EJ, Pj, esym]
    apply Finset.sum_congr rfl
    intro B hB
    have hsq : (∏ p ∈ B, r p) ^ 2 = ∏ p ∈ B, (r p) ^ 2 := by
      rw [sq, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      ring
    exact hsq
  have hET : ET = esym F r (f - 2 * j) := rfl
  have hfinal : (∑ B1 ∈ Pj, ∑ B2 ∈ Pj, ∑ T ∈ PT, W B1 * W B2 * W T) ≤
      (Nat.choose F.card j : ℝ) *
        esym F (fun p => (r p) ^ 2) j *
        esym F r (f - 2 * j) := by
    have hAM3 := hAMsum
    rw [hSum1, hSum2] at hAM3
    calc (∑ B1 ∈ Pj, ∑ B2 ∈ Pj, ∑ T ∈ PT, W B1 * W B2 * W T)
        ≤ ((Pj.card : ℝ) * ET * EJ + (Pj.card : ℝ) * ET * EJ) / 2 := hAM3
      _ = (Nat.choose F.card j : ℝ) *
            esym F (fun p => (r p) ^ 2) j *
            esym F r (f - 2 * j) := by
          rw [hcardPj, hEJ, hET]
          ring
  calc esym F r f = ∑ S ∈ A, W S := rfl
    _ ≤ ∑ t ∈ Triples, G t := hstep1
    _ = ∑ B1 ∈ Pj, ∑ B2 ∈ Pj, ∑ T ∈ PT, W B1 * W B2 * W T := hTriple_eq
    _ ≤ (Nat.choose F.card j : ℝ) *
          esym F (fun p => (r p) ^ 2) j *
          esym F r (f - 2 * j) := hfinal

/-- Combined bound for the sum over directions of the weighted front
configurations. -/
lemma sum_esym_dirCount_le {F : Finset ℕ} {B0 : ℕ} {Ds : Finset (ℤ × ℤ)}
    {p0 Qhi f j : ℕ} {Smax Ravg : ℝ}
    (hFp : ∀ p ∈ F, p.Prime) (hFge : ∀ p ∈ F, p0 ≤ p)
    (hFne : F.Nonempty)
    (hDs_prim : ∀ c ∈ Ds, 0 < c.1 ∧ Nat.Coprime c.1.natAbs c.2.natAbs)
    (hDs_bound : ∀ c ∈ Ds, max c.1.natAbs c.2.natAbs ≤ Qhi)
    (hprod : 8 * Qhi ^ 2 < p0 ^ j)
    (h2j : 2 * j ≤ f)
    (hSmax : ∀ p ∈ F, dirClassSqSumAt B0 p ≤ Smax) (hSmax_nn : 0 ≤ Smax)
    (hRavg : ∀ c ∈ Ds,
      (∑ p ∈ F, (dirCountAt B0 c.1 c.2 p : ℝ)) ≤ (F.card : ℝ) * Ravg)
    (hRavg_nn : 0 ≤ Ravg) :
    (∑ c ∈ Ds, esym F (fun p => (dirCountAt B0 c.1 c.2 p : ℝ)) f) ≤
      (Nat.choose F.card j : ℝ) *
        (((F.card : ℝ) * Smax) ^ j / (Nat.factorial j : ℝ)) *
        (((F.card : ℝ) * Ravg) ^ (f - 2 * j) /
          (Nat.factorial (f - 2 * j) : ℝ)) := by
  classical
  let M : ℝ := (F.card : ℝ)
  let r : (ℤ × ℤ) → ℕ → ℝ := fun c p => (dirCountAt B0 c.1 c.2 p : ℝ)
  have hr_nonneg : ∀ c, ∀ p, 0 ≤ r c p := by
    intro c p; dsimp [r]; positivity
  have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
  have hTle : f - 2 * j ≤ f := by omega
  have hfac_pos : (0 : ℝ) < (Nat.factorial (f - 2 * j) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (f - 2 * j)
  have hfacj_pos : (0 : ℝ) < (Nat.factorial j : ℝ) := by
    exact_mod_cast Nat.factorial_pos j
  have hchoose_nn : (0 : ℝ) ≤ (Nat.choose F.card j : ℝ) := by positivity
  -- Step A: bound `esym F (r c)^2 j` sum over c
  have hsumEJ :
      (∑ c ∈ Ds, esym F (fun p => (r c p) ^ 2) j) ≤
        ((F.card : ℝ) * Smax) ^ j / (Nat.factorial j : ℝ) := by
    have hswap :
        (∑ c ∈ Ds, esym F (fun p => (r c p) ^ 2) j) =
          ∑ B1 ∈ F.powersetCard j, ∑ c ∈ Ds,
            ∏ p ∈ B1, (r c p) ^ 2 := by
      dsimp only [esym]
      rw [Finset.sum_comm]
    rw [hswap]
    have hprodBound :
        (∑ B1 ∈ F.powersetCard j, ∑ c ∈ Ds,
            ∏ p ∈ B1, (r c p) ^ 2) ≤
          esym F (fun _ : ℕ => Smax) j := by
      dsimp only [esym]
      apply Finset.sum_le_sum
      intro B1 hB1
      have hB1sub : B1 ⊆ F := (Finset.mem_powersetCard.mp hB1).1
      have hB1card : B1.card = j := (Finset.mem_powersetCard.mp hB1).2
      have h1 := sum_prod_dirCount_sq_le (F := F) (B0 := B0) (Bset := B1)
        (j := j) (p0 := p0) (Qhi := Qhi) (Ds := Ds)
        hFp hFge hB1sub hB1card hDs_prim hDs_bound hprod
      have hsum_eq : (∑ c ∈ Ds, ∏ p ∈ B1, (r c p) ^ 2) =
          ∑ c ∈ Ds, ∏ p ∈ B1, ((dirCountAt B0 c.1 c.2 p : ℝ) ^ 2) := rfl
      rw [hsum_eq]
      refine h1.trans ?_
      have hnonneg : ∀ p ∈ B1, 0 ≤ dirClassSqSumAt B0 p := by
        intro p hp
        have hpp : p.Prime := hFp p (hB1sub hp)
        have h1 := sum_projRepAt_dirCount_sq (B := B0) hpp
        rw [dirClassSqSumAt_prime hpp] at h1 ⊢
        rw [← h1]
        apply Finset.sum_nonneg
        intro x hx
        positivity
      have h2 : (∏ p ∈ B1, dirClassSqSumAt B0 p) ≤
          ∏ p ∈ B1, Smax := by
        apply Finset.prod_le_prod₀ hnonneg
        intro p hp
        exact hSmax p (hB1sub hp)
      simpa using h2
    refine hprodBound.trans ?_
    have hpow := esym_le_pow_div_fact (F := F) (w := fun _ : ℕ => Smax)
      (fun p hp => hSmax_nn) j
    rwa [Finset.sum_const, nsmul_eq_mul] at hpow
  -- Step B: pointwise bound for each direction
  have hpoint : ∀ c ∈ Ds,
      esym F (r c) f ≤
        (Nat.choose F.card j : ℝ) *
          (((F.card : ℝ) * Ravg) ^ (f - 2 * j) /
            (Nat.factorial (f - 2 * j) : ℝ)) *
          esym F (fun p => (r c p) ^ 2) j := by
    intro c hc
    have h1 := esym_le_choose_mul (F := F) (r := r c) (hr := hr_nonneg c) h2j
    have hsumR : (∑ p ∈ F, r c p) ≤ M * Ravg := by
      simpa [M, r] using hRavg c hc
    have hpow_le : (∑ p ∈ F, r c p) ^ (f - 2 * j) ≤ (M * Ravg) ^ (f - 2 * j) := by
      apply pow_le_pow_left₀ (Finset.sum_nonneg fun p hp => hr_nonneg c p)
      exact hsumR
    have hET : esym F (r c) (f - 2 * j) ≤
        (M * Ravg) ^ (f - 2 * j) / (Nat.factorial (f - 2 * j) : ℝ) := by
      refine (esym_le_pow_div_fact (F := F) (w := r c)
        (fun p hp => hr_nonneg c p) (f - 2 * j)).trans ?_
      exact div_le_div_of_nonneg_right hpow_le (le_of_lt hfac_pos)
    have hej_nn : 0 ≤ esym F (fun p => (r c p) ^ 2) j := by
      apply esym_nonneg
      intro p hp
      have := hr_nonneg c p
      positivity
    have h2 := mul_le_mul_of_nonneg_left hET
      (mul_nonneg hchoose_nn hej_nn)
    calc esym F (r c) f
        ≤ (Nat.choose F.card j : ℝ) * esym F (fun p => (r c p) ^ 2) j *
            esym F (r c) (f - 2 * j) := h1
      _ ≤ (Nat.choose F.card j : ℝ) * esym F (fun p => (r c p) ^ 2) j *
            ((M * Ravg) ^ (f - 2 * j) / (Nat.factorial (f - 2 * j) : ℝ)) := h2
      _ = (Nat.choose F.card j : ℝ) *
            (((F.card : ℝ) * Ravg) ^ (f - 2 * j) /
              (Nat.factorial (f - 2 * j) : ℝ)) *
            esym F (fun p => (r c p) ^ 2) j := by
          dsimp [M]; ring
  -- Step C: sum and combine
  have hsum_point :
      (∑ c ∈ Ds, esym F (r c) f) ≤
        (Nat.choose F.card j : ℝ) *
          (((F.card : ℝ) * Ravg) ^ (f - 2 * j) /
            (Nat.factorial (f - 2 * j) : ℝ)) *
          (∑ c ∈ Ds, esym F (fun p => (r c p) ^ 2) j) := by
    calc
      (∑ c ∈ Ds, esym F (r c) f)
          ≤ ∑ c ∈ Ds, (Nat.choose F.card j : ℝ) *
              (((F.card : ℝ) * Ravg) ^ (f - 2 * j) /
                (Nat.factorial (f - 2 * j) : ℝ)) *
              esym F (fun p => (r c p) ^ 2) j := Finset.sum_le_sum hpoint
      _ = (Nat.choose F.card j : ℝ) *
            (((F.card : ℝ) * Ravg) ^ (f - 2 * j) /
              (Nat.factorial (f - 2 * j) : ℝ)) *
            (∑ c ∈ Ds, esym F (fun p => (r c p) ^ 2) j) := by
          rw [Finset.mul_sum]
  have hK_nonneg : (0 : ℝ) ≤ (Nat.choose F.card j : ℝ) *
      (((F.card : ℝ) * Ravg) ^ (f - 2 * j) /
        (Nat.factorial (f - 2 * j) : ℝ)) := by
    apply mul_nonneg hchoose_nn
    apply div_nonneg
    · positivity
    · exact le_of_lt hfac_pos
  have hfinal := hsum_point.trans (by
    apply mul_le_mul_of_nonneg_left hsumEJ hK_nonneg)
  calc (∑ c ∈ Ds, esym F (fun p => (dirCountAt B0 c.1 c.2 p : ℝ)) f)
      = ∑ c ∈ Ds, esym F (r c) f := rfl
    _ ≤ (Nat.choose F.card j : ℝ) *
          (((F.card : ℝ) * Ravg) ^ (f - 2 * j) /
            (Nat.factorial (f - 2 * j) : ℝ)) *
          (((F.card : ℝ) * Smax) ^ j / (Nat.factorial j : ℝ)) := hfinal
    _ = (Nat.choose F.card j : ℝ) *
          (((F.card : ℝ) * Smax) ^ j / (Nat.factorial j : ℝ)) *
          (((F.card : ℝ) * Ravg) ^ (f - 2 * j) /
            (Nat.factorial (f - 2 * j) : ℝ)) := by ring

end

end P312III
