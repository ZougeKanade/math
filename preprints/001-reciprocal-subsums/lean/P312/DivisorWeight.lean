module

public import P312.DivisorDef
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-! We count labelled occurrences of prime factors by the multiset powerset.
Repeated submultisets only increase the weighted upper bound. -/

@[expose] public section

open Finset

namespace P312

private lemma weighted_powerset (S : Multiset ℕ) (z : ℝ) :
    (S.powerset.map (fun t => z ^ t.card)).sum = (1+z)^S.card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons p S ih =>
    rw [Multiset.powerset_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
    simp only [Function.comp_def, Multiset.card_cons, pow_succ, Multiset.sum_map_mul_right, ih]
    ring

private lemma set_weight (S : Multiset ℕ) (z : ℝ) (hz : 0 ≤ z)
    (A : Finset (Multiset ℕ)) (ha : ∀ t ∈ A, t ≤ S) :
    (∑ t ∈ A, z ^ t.card) ≤ (1+z)^S.card := by
  classical
  rw [← weighted_powerset, Finset.sum_multiset_map_count]
  have hs : A ⊆ S.powerset.toFinset := fun t ht =>
    Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr (ha t ht))
  apply (sum_le_sum_of_subset_of_nonneg hs (fun t _ _ => pow_nonneg hz t.card)).trans
  apply sum_le_sum
  intro t ht
  have hp := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ht)
  rw [nsmul_eq_mul]
  apply le_mul_of_one_le_left (pow_nonneg hz _)
  exact_mod_cast (show 1 ≤ S.powerset.count t from hp)

private def pf (n : ℕ) : Multiset ℕ := n.primeFactorsList

private lemma pf_prod {n : ℕ} (hn : 0 < n) : (pf n).prod = n := by
  simpa [pf] using Nat.prod_primeFactorsList hn.ne'

private lemma large_count {u q : ℕ} (hu : 0 < u) (hq : 0 < q)
    {x : ℝ} (hx : (q : ℝ) ≤ Real.exp (3*x)) :
    (((pf q).filter (u < ·)).card : ℝ) * Real.log u ≤ 3*x := by
  let S := (pf q).filter (u < ·)
  have hd : S.prod ∣ q := by
    rw [← pf_prod hq]
    exact Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)
  have hp : u ^ S.card ≤ S.prod :=
    Multiset.pow_card_le_prod (fun p hp => (Multiset.mem_filter.mp hp).2.le)
  have he : (u : ℝ)^S.card ≤ q := by exact_mod_cast hp.trans (Nat.le_of_dvd hq hd)
  have hlog := Real.log_le_log (by positivity) (he.trans hx)
  rwa [Real.log_pow, Real.log_exp] at hlog

/-- If the weighted count of all labelled factors is small enough, a bound
on the number of prime factors of a divisor gives a bound on family size. -/
theorem count_short_divisors {u q : ℕ} (hu : 1 < u) (hq : 0 < q)
    {x B m : ℝ} (hx : (q : ℝ) ≤ Real.exp (3*x)) (hB : 1 ≤ B)
    (hm : 3*x ≤ m * B * Real.log u)
    (F : Finset ℕ) (hF : ∀ n ∈ F, Rough u n ∧ n ∣ q ∧ (n.primeFactorsList.length : ℝ) ≤ m) :
    (F.card : ℝ) ≤ Real.exp (m * (Real.log B + 1)) := by
  classical
  let S := (pf q).filter (u < ·)
  have hB' := zero_lt_one.trans_le hB
  have hu' := Real.log_pos (show (1 : ℝ) < u by exact_mod_cast hu)
  have hc : (S.card : ℝ) ≤ m*B :=
    le_of_mul_le_mul_right ((large_count (by omega : 0 < u) hq hx).trans hm) hu'
  have hf : ∀ t ∈ F.image pf, t ≤ S := by
    intro t ht
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
    obtain ⟨hr, hd, _⟩ := hF n hn
    have hs : pf n ≤ pf q :=
      Multiset.coe_le.mpr (Nat.primeFactorsList_sublist_of_dvd hd hq.ne').subperm
    have he : (pf n).filter (u < ·) = pf n := by
      apply Multiset.filter_eq_self.mpr
      intro p hp
      have hp' : p ∈ n.primeFactorsList := by simpa [pf] using hp
      exact hr.2 p (Nat.prime_of_mem_primeFactorsList hp') (Nat.dvd_of_mem_primeFactorsList hp')
    exact he ▸ Multiset.filter_le_filter (u < ·) hs
  have hinj : Set.InjOn pf F := by
    intro n hn l hl he
    exact (pf_prod (hF n hn).1.1).symm.trans
      ((congrArg Multiset.prod he).trans (pf_prod (hF l hl).1.1))
  have hw := set_weight S B⁻¹ (by positivity) (F.image pf) hf
  rw [sum_image hinj] at hw
  have hsum : (F.card : ℝ) * Real.exp (-(m * Real.log B)) ≤ Real.exp m := by
    calc
      _ = ∑ _n ∈ F, Real.exp (-(m * Real.log B)) := by simp
      _ ≤ ∑ n ∈ F, B⁻¹ ^ (pf n).card := by
        apply sum_le_sum
        intro n hn
        have hl : ((pf n).card : ℝ) ≤ m := by simpa [pf] using (hF n hn).2.2
        have h := mul_le_mul_of_nonneg_right hl (Real.log_nonneg hB)
        apply (Real.exp_le_exp.mpr (neg_le_neg h)).trans_eq
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hB', inv_pow]
      _ ≤ _ := hw
      _ ≤ Real.exp (S.card * B⁻¹) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp B⁻¹]) _
      _ ≤ Real.exp m := Real.exp_le_exp.mpr (by
        rw [← div_eq_mul_inv]
        exact (div_le_iff₀ hB').mpr hc)
  rw [Real.exp_neg, ← div_eq_mul_inv] at hsum
  apply ((div_le_iff₀ (Real.exp_pos _)).mp hsum).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

end P312
