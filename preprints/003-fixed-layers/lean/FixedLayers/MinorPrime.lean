module

public import FixedLayers.MinorInput
public import Mathlib.NumberTheory.Chebyshev

/-! # Uniform logarithmically weighted prime sums on every subinterval -/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped Topology
namespace FixedLayers.Transfer.Minor

variable {H X ξ : ℝ} {a : ℤ} {q M : ℕ}

def primeLog (m : ℕ) : ℝ := if m.Prime then Real.log m else 0

theorem primeLog_nonneg (m : ℕ) : 0 ≤ primeLog m := by
  unfold primeLog
  split
  · rename_i h
    exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl

theorem primeLog_le {m : ℕ} (hm : 0 < m) : primeLog m ≤ Real.log m := by
  unfold primeLog
  split
  · exact le_rfl
  · exact Real.log_nonneg (by exact_mod_cast hm)

/-- Proper prime powers cost no more than the Chebyshev difference. -/
theorem prime_correction (ξ : ℝ) (N : ℕ) (hn : 1 ≤ N) :
    ‖(∑ k ∈ Ioc 0 N, (primeLog k : ℂ) * phase (ξ*k)) -
      ∑ k ∈ Ioc 0 N, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * phase (ξ*k)‖ ≤
        2 * Real.sqrt N * Real.log N := by
  have hp (k : ℕ) : primeLog k ≤ ArithmeticFunction.vonMangoldt k := by
    by_cases h : k.Prime
    · simp [primeLog,h,ArithmeticFunction.vonMangoldt_apply_prime h]
    · simp [primeLog,h]
  rw [norm_sub_rev, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, phase_norm, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hp _))]
  have he : (∑ k ∈ Ioc 0 N, (ArithmeticFunction.vonMangoldt k - primeLog k)) =
      Chebyshev.psi N - Chebyshev.theta N := by
    simp [sum_sub_distrib,Chebyshev.psi,Chebyshev.theta,primeLog,sum_filter]
  rw [he]
  exact Chebyshev.psi_sub_theta_le (by exact_mod_cast hn)

/-- Reduce all three Vaughan terms to one power saving in H. -/
theorem envelope_le {N Q : ℝ} (h : 1 ≤ H) (hn : 0 ≤ N) (hnx : N ≤ X)
    (hq : H^64 ≤ Q) (hu : Q ≤ X/H^64) :
    envelope N Q ≤ 3 * (X/H^24) := by
  have hh : 0 < H := by linarith
  have hx : 0 ≤ X := hn.trans hnx
  have hq' : 0 ≤ Q := (by positivity : 0 ≤ H^64).trans hq
  have hp (i j : ℕ) (hij : i ≤ j) : H^i ≤ H^j := pow_le_pow_right₀ h hij
  have hx' : H^120 ≤ X :=
    (hp 120 128 (by decide)).trans (by
      rw [show H^128 = H^64*H^64 by ring]
      exact (le_div_iff₀ (by positivity)).mp (hq.trans hu))
  have h₁ : N / Real.sqrt Q ≤ X/H^24 := by
    have hv : H^24 ≤ Real.sqrt Q := by
      apply (Real.le_sqrt (by positivity) hq').mpr
      rw [← pow_mul]
      exact (hp _ _ (by decide : 24 * 2 ≤ 64)).trans hq
    exact div_le_div₀ hx hnx (by positivity) hv
  have h₂ : N ^ (4/5 : ℝ) ≤ X/H^24 := by
    have hv : H^24 ≤ X ^ (1/5 : ℝ) := by
      have he := Real.rpow_le_rpow (by positivity) hx' (by norm_num : (0 : ℝ) ≤ 1/5)
      rw [← Real.rpow_natCast_mul (by positivity), show (120 : ℕ) * (1/5 : ℝ) = 24 by norm_num,
        Real.rpow_ofNat] at he
      exact he
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul (Real.rpow_le_rpow hn hnx (by norm_num : (0 : ℝ) ≤ 4/5)) hv
      (by positivity) (by positivity)).trans ?_
    have hxpos : 0 < X := lt_of_lt_of_le (by positivity) hx'
    rw [← Real.rpow_add hxpos, show (4/5 : ℝ)+1/5 = 1 by norm_num, Real.rpow_one]
  have h₃ : Real.sqrt (N*Q) ≤ X/H^24 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (mul_le_mul hnx hu hq' hx).trans ?_⟩
    calc
      _ ≤ X * (X/H^48) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hx (by positivity) (hp 48 64 (by decide))) hx
      _ = _ := by field_simp
  unfold envelope
  linarith

theorem prime_budget {N Q : ℝ} (h : 20000 ≤ H) (hn : 0 ≤ N) (hnx : N ≤ X)
    (hl : 0 ≤ Real.log N) (hlog : Real.log N ≤ H)
    (hq : H^64 ≤ Q) (hu : Q ≤ X/H^64) :
    2 * Real.sqrt N * Real.log N + 16200 * (Real.log N)^4 * envelope N Q ≤ X/H^18 := by
  have hh : 0 < H := by linarith
  have h1 : 1 ≤ H := by linarith
  have hx : 0 ≤ X := hn.trans hnx
  have hr : Real.sqrt N ≤ X/H^24 := by
    have hX : H^48 ≤ X := by
      refine (pow_le_pow_right₀ h1 (by decide : 48 ≤ 128)).trans ?_
      rw [show H^128 = H^64*H^64 by ring]
      exact (le_div_iff₀ (by positivity)).mp (hq.trans hu)
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, hnx.trans ?_⟩
    rw [div_pow, ← pow_mul, le_div_iff₀ (by positivity), sq]
    exact mul_le_mul_of_nonneg_left hX hx
  have he := envelope_le h1 hn hnx hq hu
  have hpow : H ≤ H^4 := le_self_pow₀ h1 (by decide)
  have hc : 48602 ≤ H^2 := by nlinarith
  calc
    _ ≤ 2 * (X/H^24) * H^4 + 16200 * H^4 * (3 * (X/H^24)) := by
      have hs : 0 ≤ envelope N Q := by unfold envelope; positivity
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) (hlog.trans hpow) hl (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hlog 4) (by norm_num))
          he hs (by positivity))
    _ = 48602 * X / H^20 := by field_simp; ring
    _ ≤ _ := by
      calc
        _ ≤ H^2 * X / H^20 := by gcongr
        _ = _ := by field_simp

def vaughanAt (N : ℕ) : Prop :=
  ∀ (ξ : ℝ) (a : ℤ) (q : ℕ), Near ξ a q → q ≤ N →
    ‖∑ k ∈ Ioc 0 N, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * phase (ξ*k)‖ ≤
      16200 * (Real.log N)^4 * envelope N q

theorem prime_prefix (h : Near ξ a q) (hH : 20000 ≤ H) (hx : 0 < X)
    (hq : H^64 ≤ (q : ℝ)) (hu : (q : ℝ) ≤ X/H^64) (hl : Real.log X ≤ H)
    (hv : ∀ N : ℕ, q ≤ N → vaughanAt N) (N : ℕ) (hnx : (N : ℝ) ≤ X) :
    ‖∑ k ∈ Ioc 0 N, (primeLog k : ℂ) * phase (ξ*k)‖ ≤ X/H^18 := by
  have hh : 0 < H := by linarith
  have h1 : 1 ≤ H := by linarith
  by_cases hn : q ≤ N
  · have hn' := h.pos.trans_le hn
    have hnr : (1 : ℝ) ≤ N := by exact_mod_cast hn'
    have hlog := (Real.log_le_log (by linarith) hnx).trans hl
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add (prime_correction ξ N hn')
      (hv N hn ξ a q h hn)).trans ?_)
    exact prime_budget hH (by positivity) hnx (Real.log_nonneg hnr) hlog hq hu
  calc
    _ ≤ ∑ _k ∈ Ioc 0 N, H := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
      obtain ⟨hk,hk'⟩ := mem_Ioc.mp hk
      rw [norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (primeLog_nonneg _)]
      exact (primeLog_le hk).trans ((Real.log_le_log (by positivity)
        ((Nat.cast_le.mpr hk').trans hnx)).trans hl)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, Nat.card_Ioc, tsub_zero]
      have hN : (N : ℝ) ≤ q := by exact_mod_cast (le_of_lt (lt_of_not_ge hn))
      refine (mul_le_mul_of_nonneg_right (hN.trans hu) hh.le).trans ?_
      calc
        _ = X / H^63 := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_left hx.le (by positivity)
          (pow_le_pow_right₀ h1 (by decide))

theorem Segment.prime {s : Finset ℕ} (hs : Segment M s) (h : Near ξ a q)
    (hH : 20000 ≤ H) (hx : 0 < X) (hq : H^64 ≤ (q : ℝ)) (hu : (q : ℝ) ≤ X/H^64)
    (hl : Real.log X ≤ H) (hv : ∀ N : ℕ, q ≤ N → vaughanAt N) (hm : (M : ℝ) ≤ X) :
    ‖∑ k ∈ s, (primeLog k : ℂ) * exponential ξ k‖ ≤ 2*(X/H^18) := by
  rcases s.eq_empty_or_nonempty with rfl|hne
  · simp only [sum_empty,norm_zero]
    positivity
  obtain ⟨L,U,hL,hLU,hU,rfl⟩ := hs.endpoints hne
  have hsub : Ioc 0 (L-1) ⊆ Ioc 0 U := Ioc_subset_Ioc le_rfl (by omega)
  have he : Icc L U = Ioc 0 U \ Ioc 0 (L-1) := by
    ext i
    constructor
    · intro hi
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
      exact mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨by omega,h₂⟩,
        fun h => by have := (mem_Ioc.mp h).2; omega⟩
    · intro hi
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
      obtain ⟨hi,hU'⟩ := mem_Ioc.mp h₁
      exact mem_Icc.mpr ⟨le_of_not_gt fun h => h₂ (mem_Ioc.mpr ⟨hi,by omega⟩),hU'⟩
  simp_rw [exp_phase]
  rw [he, sum_sdiff_eq_sub hsub, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (prime_prefix h hH hx hq hu hl hv U ((Nat.cast_le.mpr hU).trans hm))
    (prime_prefix h hH hx hq hu hl hv (L-1)
      ((Nat.cast_le.mpr (by omega : L-1 ≤ M)).trans hm)))

end FixedLayers.Transfer.Minor
