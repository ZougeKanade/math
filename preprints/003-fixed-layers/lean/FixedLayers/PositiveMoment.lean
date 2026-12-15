module

public import FixedLayers.RealModel
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # An elementary second moment for the variable singular factor

The majorant expands over subsets of the prime divisors. For each subset,
count all multiples of its product. This suffices to turn a loss measured
in prime pairs into a positive proportion of targets given an upper sieve.
-/

@[expose] public section
noncomputable section
open Finset Filter
namespace FixedLayers.Density

def odds (n : ℕ) := n.primeFactors.filter (2 < ·)

def factor (n : ℕ) : ℝ := ∏ p ∈ odds n, (1+1/((p:ℝ)-2))

theorem factor_nonneg (n : ℕ) : 0 ≤ factor n := by
  apply prod_nonneg
  intro p hp
  have hx : 2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
  have := sub_pos.mpr hx
  positivity

theorem local_square (p : ℕ) (hp : 2 < p) :
    (1+1/((p:ℝ)-2))^2 ≤ 1+9/(p:ℝ) := by
  have h : 3 ≤ (p:ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
  have h' : 0 < (p:ℝ)-2 := by linarith
  have hp' : 0 < (p:ℝ) := by linarith
  have he : 1/((p:ℝ)-2) ≤ 1 := (div_le_one h').mpr (by linarith)
  have hf : 1/((p:ℝ)-2) ≤ 3/(p:ℝ) :=
    (div_le_div_iff₀ h' hp').mpr (by linarith)
  have hg : 0 ≤ 1/((p:ℝ)-2) := by positivity
  rw [show (9:ℝ)/p = 3 * (3/p) by ring]
  nlinarith [mul_nonneg hg (sub_nonneg.mpr he)]

def amp (s : Finset ℕ) : ℝ := ∏ p ∈ s, (9:ℝ)/p

def divisor (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

theorem amp_nonneg (s : Finset ℕ) : 0 ≤ amp s :=
  prod_nonneg fun _ _ => by positivity

theorem square_bound {n L : ℕ} (hn : n ∈ Ioc 0 L) :
    factor n ^ 2 ≤ ∑ s ∈ (Ioc 0 L).powerset, if divisor s ∣ n then amp s else 0 := by
  unfold factor
  rw [← prod_pow,← sum_filter]
  refine le_trans (Finset.prod_le_prod₀ (s := odds n)
    (f := fun p : ℕ => (1+1/((p:ℝ)-2))^2) (g := fun p : ℕ => 1+(9:ℝ)/(p:ℝ))
    (fun p _ => by positivity) ?_) ?_
  · intro p hp
    exact local_square p (mem_filter.mp hp).2
  rw [prod_one_add]
  apply sum_le_sum_of_subset_of_nonneg _ (fun s _ _ => amp_nonneg s)
  intro s hs
  have hsub : s ⊆ n.primeFactors :=
    (mem_powerset.mp hs).trans (filter_subset _ _)
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩
  · intro p hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp (hsub hp)
    exact mem_Ioc.mpr ⟨hpr.pos,(Nat.le_of_dvd (mem_Ioc.mp hn).1 hd).trans (mem_Ioc.mp hn).2⟩
  · exact (prod_dvd_prod_of_subset s n.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd n)

theorem multiple_cost (L : ℕ) (s : Finset ℕ) :
    (∑ n ∈ Ioc 0 L, if divisor s ∣ n then amp s else 0) ≤
      (L:ℝ) * ∏ p ∈ s, (9:ℝ)/p^2 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
  refine (mul_le_mul_of_nonneg_right Nat.cast_div_le (amp_nonneg s)).trans_eq ?_
  rw [div_mul_eq_mul_div, mul_div_assoc, divisor, Nat.cast_prod, amp, ← prod_div_distrib]
  congr 1
  exact prod_congr rfl fun p _ => by rw [sq,div_mul_eq_div_div]

def momentConstant : ℝ := Real.exp (∑' n : ℕ, (9:ℝ)/n^2)

theorem moment_pos : 0 < momentConstant := Real.exp_pos _

theorem product_bound (s : Finset ℕ) :
    (∏ p ∈ s, (1+(9:ℝ)/p^2)) ≤ momentConstant := by
  have h : Summable (fun n : ℕ => (9:ℝ)/n^2) := by
    simpa [div_eq_mul_inv] using
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (9:ℝ)
  refine (Finset.prod_le_prod₀ (s := s)
    (f := fun p : ℕ => 1+(9:ℝ)/(p:ℝ)^2)
    (g := fun p : ℕ => Real.exp ((9:ℝ)/(p:ℝ)^2))
    (fun _ _ => by positivity)
    (fun p _ => show 1+(9:ℝ)/(p:ℝ)^2 ≤ Real.exp ((9:ℝ)/(p:ℝ)^2) from
      (add_comm _ _).trans_le (Real.add_one_le_exp _))).trans ?_
  rw [← Real.exp_sum]
  exact Real.exp_le_exp.mpr (h.sum_le_tsum _ (fun _ _ => by positivity))

theorem second_moment (L : ℕ) :
    (∑ n ∈ Ioc 0 L, factor n ^ 2) ≤ (L:ℝ) * momentConstant := by
  refine (sum_le_sum fun _ hn => square_bound hn).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun s _ => multiple_cost L s).trans ?_
  rw [← mul_sum, ← prod_one_add]
  exact mul_le_mul_of_nonneg_left (product_bound _) (Nat.cast_nonneg _)

theorem target_moment {Y : ℝ} (hY : 1 ≤ Y) {E : Finset ℕ} (hE : E ⊆ targets Y) :
    (∑ n ∈ E, factor n ^ 2) ≤ 3 * momentConstant * Y := by
  have hs : E ⊆ Ioc 0 ⌈2*Y⌉₊ := by
    intro n hn
    obtain ⟨hr,_,hy,_⟩ := mem_filter.mp (hE hn)
    have hp : 0 < (n:ℝ) := by linarith
    exact mem_Ioc.mpr ⟨by exact_mod_cast hp,(mem_range.mp hr).le⟩
  have hu := Nat.ceil_lt_add_one (show 0 ≤ 2*Y by linarith)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
    ((second_moment _).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right (show (⌈2*Y⌉₊:ℝ) ≤ 3*Y by linarith) moment_pos.le]

def limitFactor (A δ : ℝ) : ℝ := 6*A*momentConstant/δ

theorem limit_pos {A δ : ℝ} (hA : 0 < A) (hd : 0 < δ) : 0 < limitFactor A δ := by
  have := moment_pos
  unfold limitFactor
  positivity

theorem truncate {A δ Y : ℝ} (hA : 0 < A) (hd : 0 < δ) (hY : 1 ≤ Y)
    {E : Finset ℕ} (hE : E ⊆ targets Y)
    (h : δ*Y ≤ A * ∑ n ∈ E, factor n) :
    δ/(2*A*limitFactor A δ)*Y ≤
      ((E.filter fun n => factor n ≤ limitFactor A δ).card : ℝ) := by
  let T := limitFactor A δ
  have ht : 0 < T := limit_pos hA hd
  have he : (A/T)*(3*momentConstant) = δ/2 := by
    have := moment_pos
    unfold T limitFactor
    field_simp
    <;> ring
  have hu : A * ∑ n ∈ E, factor n ≤
      ((E.filter fun n => factor n ≤ T).card : ℝ) * (A*T) +
      (A/T) * (∑ n ∈ E, factor n^2) := by
    rw [mul_sum,← nsmul_eq_mul,← sum_const,sum_filter,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro n _
    split
    · rename_i hn
      exact (mul_le_mul_of_nonneg_left hn hA.le).trans
        (le_add_of_nonneg_right (by positivity))
    · rename_i hn
      rw [zero_add,div_mul_eq_mul_div,le_div_iff₀ ht]
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hn) (mul_pos hA ht).le,
        mul_le_mul_of_nonneg_left (le_of_not_ge hn) (mul_nonneg hA.le (factor_nonneg n))]
  have hh := mul_le_mul_of_nonneg_left (target_moment hY hE) (div_pos hA ht).le
  rw [← mul_assoc,he] at hh
  change δ/(2*A*T)*Y ≤ ((E.filter fun n => factor n ≤ T).card : ℝ)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*A*T)]
  nlinarith only [h,hu,hh]

end FixedLayers.Density
