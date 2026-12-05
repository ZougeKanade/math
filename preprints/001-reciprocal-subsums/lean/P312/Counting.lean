module

public import P312.Basic
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting denominators and prime divisors

We deduce Chebyshev's upper bound from the elementary primorial inequality.
The prime divisor estimate with a lower cutoff is non-asymptotic.
-/

namespace P312

open Filter

/-- Every distinct denominator of a stable multiset contributes less than one. -/
theorem mass_le_card_support {x : ℝ} {s : Multiset ℕ} (hs : Stable x s) :
    mass s ≤ (s.toFinset.card : ℝ) := by
  rw [mass, Finset.sum_multiset_map_count]
  calc
    _ ≤ ∑ _n ∈ s.toFinset, (1 : ℝ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hn2, _, hc⟩ := hs n (Multiset.mem_toFinset.mp hn)
      have hn0 : 0 < n := by omega
      have hc' : (s.count n : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (hc.le.trans (Nat.minFac_le hn0))
      rw [nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ (by exact_mod_cast hn0 : (0 : ℝ) < n),
        one_mul]
      exact hc'
    _ = _ := by simp

/-- The logarithms of distinct prime divisors fit inside the logarithmic budget. -/
theorem prime_divisor_log_sum {q : ℕ} {u : ℝ} (hq : 0 < q) (hqu : (q : ℝ) ≤ Real.exp u)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p ∣ q) :
    (∑ p ∈ s, Real.log (p : ℝ)) ≤ u := by
  have hd : (∏ p ∈ s, p) ∣ q :=
    Finset.prod_primes_dvd q (fun p hp => (hs p hp).1.prime) (fun p hp => (hs p hp).2)
  have hp0 : ∀ p ∈ s, (0 : ℝ) < p := by
    intro p hp
    exact_mod_cast (hs p hp).1.pos
  have hle : (∏ p ∈ s, (p : ℝ)) ≤ (q : ℝ) := by
    simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_dvd hq hd)
  rw [← Real.log_prod (fun p hp => (hp0 p hp).ne')]
  exact (Real.log_le_log (Finset.prod_pos hp0) (hle.trans hqu)).trans_eq (Real.log_exp u)

/-- Count only the distinct prime divisors at least `exp y`. -/
theorem large_prime_divisors {q : ℕ} {u y : ℝ} (hq : 0 < q)
    (hqu : (q : ℝ) ≤ Real.exp u) (hy : 0 < y) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ∣ q ∧ Real.exp y ≤ (p : ℝ)) :
    (s.card : ℝ) ≤ u / y := by
  apply (le_div_iff₀ hy).2
  calc
    _ = ∑ _p ∈ s, y := by simp
    _ ≤ ∑ p ∈ s, Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      simpa using Real.log_le_log (Real.exp_pos y) (hs p hp).2.2
    _ ≤ u := prime_divisor_log_sum hq hqu s fun p hp => ⟨(hs p hp).1, (hs p hp).2.1⟩

/-- Chebyshev's upper bound in a form for finite sets. We only need the
elementary primorial inequality. Split at `exp (4 log t / 5)`. -/
theorem prime_set_bound :
    ∃ X : ℝ, ∀ t : ℝ, X ≤ t → ∀ s : Finset ℕ,
      (∀ p ∈ s, p.Prime ∧ (p : ℝ) ≤ t) → (s.card : ℝ) ≤ 3 * t / Real.log t := by
  refine ⟨Real.exp 100, ?_⟩
  intro t ht s hs
  have ht0 := (Real.exp_pos 100).trans_le ht
  have hL : 100 ≤ Real.log t := by simpa using Real.log_le_log (Real.exp_pos 100) ht
  have hl : 0 < Real.log t := by linarith
  let y := 4 * Real.log t / 5
  have hy : 0 < y := by unfold y; positivity
  have hc : Real.exp y ≤ t / (2 * Real.log t) := by
    have he : 2 * Real.log t ≤ Real.exp (Real.log t / 5) := by
      nlinarith [Real.quadratic_le_exp_of_nonneg (show 0 ≤ Real.log t / 5 by positivity)]
    apply (le_div_iff₀ (by positivity : 0 < 2 * Real.log t)).mpr
    refine (mul_le_mul_of_nonneg_left he (Real.exp_pos y).le).trans_eq ?_
    rw [← Real.exp_add, show y + Real.log t / 5 = Real.log t by unfold y; ring, Real.exp_log ht0]
  have hprim : (primorial ⌊t⌋₊ : ℝ) ≤ Real.exp (2 * t) := by
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hpow : (primorial ⌊t⌋₊ : ℝ) ≤ (4 : ℝ)^⌊t⌋₊ := by
      exact_mod_cast primorial_le_four_pow ⌊t⌋₊
    refine hpow.trans ?_
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_pow, Real.log_exp]
    exact (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans
      (by linarith [Nat.floor_le ht0.le])
  let small := fun p : ℕ => (p : ℝ) ≤ Real.exp y
  have ha : ((s.filter small).card : ℝ) ≤ Real.exp y := by
    have hsub : s.filter small ⊆ Finset.Icc 1 ⌊Real.exp y⌋₊ := by
      intro p hp
      obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(hs p hm).1.one_le, Nat.le_floor hp⟩
    have hcard := Finset.card_le_card hsub
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (Real.exp_pos y).le)
  have hb := large_prime_divisors (primorial_pos _) hprim hy (s.filter (fun p => ¬small p))
    (by
      intro p hp
      obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hp
      have hm' : p ∈ (primorial ⌊t⌋₊).primeFactors := by
        rw [primeFactors_primorial]
        exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hs p hm).2, (hs p hm).1⟩
      exact ⟨(hs p hm).1, (Nat.mem_primeFactors.mp hm').2.1, (lt_of_not_ge hp).le⟩)
  rw [← Finset.card_filter_add_card_filter_not small, Nat.cast_add]
  refine (add_le_add (ha.trans hc) hb).trans_eq ?_
  unfold y
  field_simp
  ring

/-- Stable prime terms up to the cutoff used in the reduction have linear mass. -/
theorem small_prime : ∃ C : ℝ, 0 < C ∧ ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ s : Multiset ℕ,
    Stable x s → (∀ n ∈ s, n.Prime ∧ (n : ℝ) ≤ x * Real.log x) → mass s ≤ C * x := by
  obtain ⟨X, hX⟩ := prime_set_bound
  refine ⟨3, by norm_num, max X (Real.exp 1), ?_⟩
  intro x hx s hs hp
  obtain ⟨hxX, hxe⟩ := max_le_iff.mp hx
  have hx0 := (Real.exp_pos 1).trans_le hxe
  have hl : 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 1) hxe
  have hxx : x ≤ x * Real.log x := by
    simpa using mul_le_mul_of_nonneg_left hl hx0.le
  have hll := Real.log_le_log hx0 hxx
  calc
    _ ≤ (s.toFinset.card : ℝ) := mass_le_card_support hs
    _ ≤ 3 * (x * Real.log x) / Real.log (x * Real.log x) :=
      hX _ (hxX.trans hxx) _ (fun p hm => hp p (Multiset.mem_toFinset.mp hm))
    _ ≤ 3 * x := by
      apply (div_le_iff₀ (by linarith : 0 < Real.log (x * Real.log x))).2
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hll (by positivity)

/-- Split at `x`. Chebyshev counts the smaller primes and the product bounds the rest. -/
theorem prime_divisors : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 0 < q →
    (q : ℝ) ≤ Real.exp (5 * x) → (q.primeFactors.card : ℝ) ≤ 8 * x / Real.log x := by
  obtain ⟨X, hX⟩ := prime_set_bound
  refine ⟨max X 2, ?_⟩
  intro x hx q hq hqu
  obtain ⟨hxX, hx2⟩ := max_le_iff.mp hx
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  let small := fun p : ℕ => (p : ℝ) ≤ x
  have ha := hX x hxX (q.primeFactors.filter small) (by
    intro p hp
    obtain ⟨hm, hpx⟩ := Finset.mem_filter.mp hp
    exact ⟨(Nat.mem_primeFactors.mp hm).1, hpx⟩)
  have hb := large_prime_divisors hq hqu hl (q.primeFactors.filter (fun p => ¬small p)) (by
    intro p hp
    obtain ⟨hm, hpx⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hm
    rw [Real.exp_log hx0]
    exact ⟨hpr, hd, (lt_of_not_ge hpx).le⟩)
  rw [← Finset.card_filter_add_card_filter_not small, Nat.cast_add]
  refine (add_le_add ha hb).trans_eq ?_
  ring

end P312
