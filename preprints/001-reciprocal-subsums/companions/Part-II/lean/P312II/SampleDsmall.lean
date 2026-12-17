module

public import P312II.SampleAverage
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public section

open scoped BigOperators Classical

namespace P312II

noncomputable section

set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

lemma prod_dvd_of_prime_dvd {S : Finset ℕ} {N : ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ N) :
    (∏ p ∈ S, p) ∣ N := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hpa : a.Prime := hprime a (Finset.mem_insert_self a s)
      have hps : ∀ p ∈ s, p.Prime :=
        fun p hp => hprime p (Finset.mem_insert_of_mem hp)
      have hds : ∀ p ∈ s, p ∣ N :=
        fun p hp => hdvd p (Finset.mem_insert_of_mem hp)
      have hih : (∏ p ∈ s, p) ∣ N := ih hps hds
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
        apply Nat.Coprime.prod_right
        intro p hp
        exact (Nat.coprime_primes hpa (hps p hp)).mpr
          (fun h => ha (h ▸ hp))
      exact hcop.mul_dvd_of_dvd_of_dvd
        (hdvd a (Finset.mem_insert_self a s)) hih

lemma card_le_ceil_of_prime_dvd (S : Finset ℕ) {N : ℕ} {x y : ℝ}
    (hN : 0 < N) (hy : 0 < y) (hprime : ∀ p ∈ S, p.Prime)
    (hpexp : ∀ p ∈ S, Real.exp y ≤ (p : ℝ))
    (hdvd : ∀ p ∈ S, p ∣ N)
    (hNle : (N : ℝ) ≤ Real.exp (4 * x)) :
    S.card ≤ Nat.ceil (4 * x / y) := by
  have hdvdprod : (∏ p ∈ S, p) ∣ N :=
    prod_dvd_of_prime_dvd hprime hdvd
  have hleN : (∏ p ∈ S, p) ≤ N := Nat.le_of_dvd hN hdvdprod
  have hprodge : Real.exp (y * (S.card : ℝ)) ≤ (∏ p ∈ S, (p : ℝ)) := by
    calc
      Real.exp (y * (S.card : ℝ)) = (Real.exp y) ^ S.card := by
        rw [mul_comm, Real.exp_nat_mul]
      _ = ∏ p ∈ S, Real.exp y := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ S, (p : ℝ) :=
          Finset.prod_le_prod₀ (fun p hp => (Real.exp_pos y).le)
            (fun p hp => hpexp p hp)
  have hleRN : (∏ p ∈ S, (p : ℝ)) ≤ (N : ℝ) := by
    have hc : ((∏ p ∈ S, p : ℕ) : ℝ) = ∏ p ∈ S, (p : ℝ) := by
      push_cast
      rfl
    rw [← hc]
    exact_mod_cast hleN
  have hexp : Real.exp (y * (S.card : ℝ)) ≤ Real.exp (4 * x) :=
    hprodge.trans (hleRN.trans hNle)
  have hmul : y * (S.card : ℝ) ≤ 4 * x := Real.exp_le_exp.mp hexp
  have hdiv : (S.card : ℝ) ≤ 4 * x / y := by
    rw [le_div_iff₀ hy]
    linarith
  exact_mod_cast hdiv.trans (Nat.le_ceil (4 * x / y))

lemma fiber_smallResidueSet_card_le
    (P : Finset ℕ) (R : ℝ) (q U : ℕ) (x y : ℝ) (r : ℤ)
    (hprime : ∀ p ∈ P, p.Prime)
    (hpexp : ∀ p ∈ P, Real.exp y ≤ (p : ℝ))
    (hy : 0 < y) (hR0 : 0 ≤ R) (hRU : Nat.floor R ≤ U)
    (hq : 2 * U < q)
    (hqR : (q : ℝ) + R ≤ Real.exp (4 * x))
    (hr : |r| ≤ (Nat.floor R : ℤ)) :
    ((smallResidueSet P R q).filter
      (fun p => ZMod.valMinAbs (q : ZMod p) = r)).card ≤
      Nat.ceil (4 * x / y) := by
  classical
  let F : ℕ := Nat.floor R
  let D : ℤ := (q : ℤ) - r
  have hrle : -(F : ℤ) ≤ r := (abs_le.mp hr).1
  have hrle' : r ≤ (F : ℤ) := (abs_le.mp hr).2
  have hDpos : 0 < D := by
    have hFU : (F : ℤ) ≤ (U : ℤ) := by exact_mod_cast hRU
    have hq' : ((2 * U : ℕ) : ℤ) < (q : ℤ) := by exact_mod_cast hq
    dsimp [D]
    omega
  have hDle : D ≤ (q : ℤ) + (F : ℤ) := by
    dsimp [D]
    linarith
  let N : ℕ := D.natAbs
  have hN : 0 < N := Int.natAbs_pos.mpr (ne_of_gt hDpos)
  have hND : (N : ℤ) = D := by
    dsimp [N]
    exact Int.natAbs_of_nonneg hDpos.le
  have hNleNat : N ≤ q + F := by
    have hz : (N : ℤ) ≤ ((q + F : ℕ) : ℤ) := by
      rw [hND]
      have hcast : ((q + F : ℕ) : ℤ) = (q : ℤ) + (F : ℤ) := by push_cast; rfl
      rw [hcast]
      exact hDle
    exact_mod_cast hz
  have hNleReal : (N : ℝ) ≤ Real.exp (4 * x) := by
    have hFR : (F : ℝ) ≤ R := by
      dsimp [F]
      exact Nat.floor_le hR0
    have hNF : (N : ℝ) ≤ (q : ℝ) + R := by
      have hqF : (N : ℝ) ≤ (q : ℝ) + (F : ℝ) := by exact_mod_cast hNleNat
      linarith
    exact hNF.trans hqR
  apply card_le_ceil_of_prime_dvd (S := (smallResidueSet P R q).filter
      (fun p => ZMod.valMinAbs (q : ZMod p) = r)) hN hy
  · intro p hp
    exact hprime p (by
      have h1 := (Finset.mem_filter.mp hp).1
      exact (Finset.mem_filter.mp h1).1)
  · intro p hp
    exact hpexp p (by
      have h1 := (Finset.mem_filter.mp hp).1
      exact (Finset.mem_filter.mp h1).1)
  · intro p hp
    have hval : ZMod.valMinAbs (q : ZMod p) = r := (Finset.mem_filter.mp hp).2
    have hz : ((r : ℤ) : ZMod p) = (q : ZMod p) := by
      rw [← hval]
      exact ZMod.coe_valMinAbs _
    have hzero : (((q : ℤ) - r : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_sub]
      simp only [Int.cast_natCast]
      rw [hz]
      exact sub_self _
    have hdvdInt : (p : ℤ) ∣ D := by
      dsimp [D]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((q : ℤ) - r) p).mp hzero
    have hnat := (Int.natCast_dvd (m := p) (n := D)).mp hdvdInt
    simpa [N] using hnat
  · exact hNleReal

lemma smallResidueSet_card_le
    (P : Finset ℕ) (R : ℝ) (q U : ℕ) (x y : ℝ)
    (hprime : ∀ p ∈ P, p.Prime)
    (hpexp : ∀ p ∈ P, Real.exp y ≤ (p : ℝ))
    (hy : 0 < y) (hR0 : 0 ≤ R) (hRU : Nat.floor R ≤ U)
    (hq : 2 * U < q)
    (hqR : (q : ℝ) + R ≤ Real.exp (4 * x)) :
    (smallResidueSet P R q).card ≤
      (2 * Nat.floor R + 1) * Nat.ceil (4 * x / y) := by
  classical
  let F : ℕ := Nat.floor R
  let f : ℕ → ℤ := fun p => ZMod.valMinAbs (q : ZMod p)
  let S : Finset ℕ := smallResidueSet P R q
  have hcard := Finset.card_eq_sum_card_image f S
  rw [hcard]
  have himage_sub : S.image f ⊆ Finset.Icc (-(F : ℤ)) F := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨p0, hp0, rfl⟩
    have hboundnat : (f p0).natAbs ≤ F := by
      dsimp [S, f, smallResidueSet] at hp0 ⊢
      exact (Finset.mem_filter.mp hp0).2
    have hbound : |f p0| ≤ (F : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hboundnat
    exact Finset.mem_Icc.mpr (abs_le.mp hbound)
  have himagecard : (S.image f).card ≤ 2 * F + 1 := by
    have hle := Finset.card_le_card himage_sub
    have hicc : (Finset.Icc (-(F : ℤ)) F).card = 2 * F + 1 := by
      rw [Int.card_Icc]
      omega
    simpa [hicc] using hle
  calc
    ∑ r ∈ S.image f, (S.filter (fun p => f p = r)).card
        ≤ ∑ _r ∈ S.image f, Nat.ceil (4 * x / y) := by
          apply Finset.sum_le_sum
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨p0, hp0, rfl⟩
          have hboundnat : (f p0).natAbs ≤ F := by
            dsimp [S, f, smallResidueSet] at hp0 ⊢
            exact (Finset.mem_filter.mp hp0).2
          have hbound : |f p0| ≤ (F : ℤ) := by
            rw [Int.abs_eq_natAbs]
            exact_mod_cast hboundnat
          dsimp [S]
          exact fiber_smallResidueSet_card_le P R q U x y (f p0)
            hprime hpexp hy hR0 hRU hq hqR hbound
    _ = (S.image f).card * Nat.ceil (4 * x / y) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          norm_num
    _ ≤ (2 * F + 1) * Nat.ceil (4 * x / y) := by
          simpa [Nat.mul_comm] using Nat.mul_le_mul_left (Nat.ceil (4 * x / y)) himagecard

end

end P312II
