module

public import P312.Rough
public import Mathlib.Data.Nat.Factors

/-! The mean number of prime factors above a cutoff, with repetitions.
A two-prime product and the rough harmonic bound save a square root.
This suffices in the many-factor tail, without a Mertens estimate. -/

@[expose] public section
namespace P312
open Finset

private theorem ordered_inj {a b c d : ℕ} (ha : a.Prime) (hc : c.Prime)
    (hd : d.Prime) (hab : a ≤ b) (hcd : c ≤ d) (he : a*b = c*d) : a = c ∧ b = d := by
  have aux {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
      (hqr : q ≤ r) (hdv : p ∣ q*r) : q ≤ p := by
    rcases hp.dvd_mul.mp hdv with h|h
    · exact (Nat.prime_dvd_prime_iff_eq hp hq |>.mp h).symm.le
    · exact hqr.trans (Nat.prime_dvd_prime_iff_eq hp hr |>.mp h).symm.le
  have hle := aux ha hc hd hcd (he ▸ dvd_mul_right a b : a ∣ c*d)
  have hac : a = c := by
    rcases ha.dvd_mul.mp (show a ∣ c*d from he ▸ dvd_mul_right a b) with h|h
    · exact (Nat.prime_dvd_prime_iff_eq ha hc).mp h
    · have e := (Nat.prime_dvd_prime_iff_eq ha hd).mp h
      subst d
      rw [mul_comm c a] at he
      have e' := Nat.eq_of_mul_eq_mul_left ha.pos he
      omega
  subst c
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left ha.pos he⟩

theorem rough_prime_square {u Z : ℕ} (hu : 1 < u) (hz : 0 < Z) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ u < p ∧ p ≤ Z) :
    (∑ p ∈ S, (p:ℝ)⁻¹)^2 ≤ 2 * ((1 + 2 * Real.log Z + Real.log u) / Real.log u) := by
  let A := S ×ˢ S
  let f := fun z : ℕ × ℕ => z.1*z.2
  let T := A.image f
  have rough (p) (hp : p ∈ S) : Rough u p := by
    obtain ⟨h,h₁,_⟩ := hs p hp
    refine ⟨h.pos,fun q hq hqp => ?_⟩
    rwa [(Nat.prime_dvd_prime_iff_eq hq h).mp hqp]
  have ht : ∀ n ∈ T, Rough u n ∧ n ≤ Z^2 := by
    intro n hn
    obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hn
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact ⟨(rough _ ha).mul (rough _ hb), by
      rw [sq]
      exact Nat.mul_le_mul (hs _ ha).2.2 (hs _ hb).2.2⟩
  let B := A.filter (fun z => z.1 ≤ z.2)
  let C := A.filter (fun z => ¬ z.1 ≤ z.2)
  have inj (a b) (ha : a ∈ B) (hb : b ∈ B) (he : f a = f b) : a = b := by
    obtain ⟨ha₁,ha₂⟩ := mem_filter.mp ha
    obtain ⟨hb₁,hb₂⟩ := mem_filter.mp hb
    obtain ⟨hb₃,hb₄⟩ := mem_product.mp hb₁
    obtain ⟨h₁,h₂⟩ := ordered_inj (hs _ (mem_product.mp ha₁).1).1 (hs _ hb₃).1
      (hs _ hb₄).1 ha₂ hb₂ he
    exact Prod.ext h₁ h₂
  have sw (z) (hz' : z ∈ C) : z.swap ∈ B := by
    obtain ⟨h,g⟩ := mem_filter.mp hz'
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h₂,h₁⟩,(lt_of_not_ge g).le⟩
  have injC : Set.InjOn f C := by
    intro a ha b hb he
    have e := inj _ _ (sw a ha) (sw b hb)
      ((mul_comm a.2 a.1).trans (he.trans (mul_comm b.1 b.2)))
    simpa using congrArg Prod.swap e
  have bound (D : Finset (ℕ × ℕ)) (hD : D ⊆ A) (hi : Set.InjOn f D) :
      (∑ z ∈ D, (f z : ℝ)⁻¹) ≤ ∑ n ∈ T, (n:ℝ)⁻¹ := by
    have h := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (n:ℝ)⁻¹)
      (image_mono (f := f) hD) (fun _ _ _ => by positivity)
    rwa [sum_image hi] at h
  have h := add_le_add (bound B (filter_subset _ _) (fun {_} ha {_} hb => inj _ _ ha hb))
    (bound C (filter_subset _ _) injC)
  unfold B C at h
  rw [sum_filter_add_sum_filter_not] at h
  have hT := rough_harm hu (pow_pos hz 2) T ht
  rw [Nat.cast_pow,Real.log_pow] at hT
  norm_num at hT
  have he : (∑ p ∈ S, (p:ℝ)⁻¹)^2 = ∑ z ∈ A, (f z : ℝ)⁻¹ := by
    rw [sq, sum_mul]
    simp only [A, f, sum_product, mul_sum, Nat.cast_mul, mul_inv]
  rw [he]
  linarith

theorem factor_count_sum {p : ℕ} (hp : p.Prime) (Z : ℕ) (S : Finset ℕ)
    (hs : ∀ n ∈ S, 0 < n ∧ n ≤ Z) :
    (∑ n ∈ S, n.primeFactorsList.count p) ≤ 2 * (Z / p) := by
  induction Z using Nat.strong_induction_on generalizing S with
  | ind Z ih =>
    by_cases hz : Z = 0
    · have he : S = ∅ := eq_empty_iff_forall_notMem.mpr (by
        intro n hn
        have := hs n hn
        omega)
      simp [he]
    let T := S.filter (fun n => p ∣ n)
    let f := fun n : ℕ => n / p
    let U := T.image f
    have ef (n) (hn : n ∈ T) : p * f n = n := Nat.mul_div_cancel' (mem_filter.mp hn).2
    have hi : Set.InjOn f T := fun a ha b hb e =>
      (ef a ha).symm.trans ((congrArg (p * ·) e).trans (ef b hb))
    have hu (m) (hm : m ∈ U) : 0 < m ∧ m ≤ Z/p := by
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
      obtain ⟨h₁,h₂⟩ := hs n (mem_filter.mp hn).1
      refine ⟨Nat.pos_of_ne_zero (fun he => ?_),Nat.div_le_div_right h₂⟩
      have := ef n hn
      rw [he,mul_zero] at this
      omega
    have hcard : U.card ≤ Z/p := by
      have hsub : U ⊆ Icc 1 (Z/p) := fun m hm => mem_Icc.mpr (hu m hm)
      simpa using card_le_card hsub
    have hrec := ih (Z/p) (Nat.div_lt_self (by omega) hp.one_lt) U hu
    have hdiv : 2 * ((Z/p)/p) ≤ Z/p :=
      le_trans (Nat.mul_le_mul_right _ hp.two_le) (Nat.mul_div_le _ _)
    calc
      _ = ∑ n ∈ T, n.primeFactorsList.count p := by
        symm
        apply sum_subset (filter_subset _ _)
        intro n hn hnot
        exact List.count_eq_zero_of_not_mem (fun h =>
          hnot (mem_filter.mpr ⟨hn,Nat.dvd_of_mem_primeFactorsList h⟩))
      _ = ∑ m ∈ U, (1 + m.primeFactorsList.count p) := by
        unfold U
        rw [sum_image hi]
        refine sum_congr rfl fun n hn => ?_
        have hm := (hu _ (mem_image_of_mem f hn)).1
        have e := Nat.perm_primeFactorsList_mul hp.ne_zero hm.ne'
        rw [ef n hn,Nat.primeFactorsList_prime hp] at e
        simpa [Nat.add_comm] using e.count_eq p
      _ ≤ _ := by rw [sum_add_distrib]; simp only [sum_const,smul_eq_mul,mul_one]; omega

theorem many_rough {u Z : ℕ} (hu : 1 < u) (hz : 0 < Z) {s : ℝ} (hpos : 0 < s)
    (S : Finset ℕ) (hs : ∀ n ∈ S, Rough u n ∧ n ≤ Z ∧ s ≤ n.primeFactorsList.length) :
    (S.card : ℝ) ≤ 2 * Z *
      Real.sqrt (2 * ((1 + 2 * Real.log Z + Real.log u) / Real.log u)) / s := by
  let P := (Icc 1 Z).filter (fun p => p.Prime ∧ u < p)
  have hp (p) (h : p ∈ P) : p.Prime ∧ u < p ∧ p ≤ Z :=
    ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2,(mem_Icc.mp (mem_filter.mp h).1).2⟩
  have eq (n) (hn : n ∈ S) :
      (∑ p ∈ P, (n.primeFactorsList.count p : ℝ)) = n.primeFactorsList.length := by
    have h := (hs n hn).1
    have e := Multiset.sum_count_eq_card (s := P) (m := (n.primeFactorsList : Multiset ℕ)) (by
      intro p hpn
      have hmem : p ∈ n.primeFactorsList := hpn
      have hpr := Nat.prime_of_mem_primeFactorsList hmem
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,(Nat.le_of_mem_primeFactorsList hmem).trans
        (hs n hn).2.1⟩,hpr,h.2 _ hpr (Nat.dvd_of_mem_primeFactorsList hmem)⟩)
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast (by simpa using e)
  apply (le_div_iff₀ hpos).2
  calc
    _ = ∑ _n ∈ S, s := by simp
    _ ≤ ∑ n ∈ S, ∑ p ∈ P, (n.primeFactorsList.count p : ℝ) :=
      sum_le_sum fun n hn => (hs n hn).2.2.trans_eq (eq n hn).symm
    _ ≤ ∑ p ∈ P, 2 * Z * (p:ℝ)⁻¹ := by
      rw [sum_comm]
      refine sum_le_sum fun p hpp => ?_
      have h := factor_count_sum (hp p hpp).1 Z S (fun n hn =>
        ⟨(hs n hn).1.1,(hs n hn).2.1⟩)
      rw [← Nat.cast_sum,← div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast (hp p hpp).1.pos :
        (0:ℝ) < p)]
      exact_mod_cast (Nat.mul_le_mul_right p h).trans
        (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self Z p))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
        (rough_prime_square hu hz P hp)) (by positivity)

end P312
