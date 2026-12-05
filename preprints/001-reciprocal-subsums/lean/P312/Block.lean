module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Single-block Fourier decay. Pair two copies of the geometric sum with a
shift k. At least half the terms overlap, and in each pair the two phases
are separated by an angle between d/2 and π. This works also for r = 1.
-/

public section

open Finset
open scoped Real

namespace P312

@[expose] noncomputable def blockChar (θ : ℝ) (r : ℕ) (b : ℝ) : ℂ :=
  ((1 - θ : ℝ) : ℂ) + (θ : ℂ) *
    ((∑ j ∈ range (r + 1), Complex.exp ((b : ℂ) * Complex.I) ^ j) /
      (((r + 1 : ℕ) : ℝ) : ℂ))

private lemma shift_exists {r : ℕ} {a d : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ π) (hd : d ≤ 1) (hdr : d ≤ r * a) :
    ∃ k : ℕ, 2 * k ≤ r + 1 ∧ d / 2 ≤ k * a ∧ k * a ≤ π := by
  let m := (r + 1) / 2
  have hm : r ≤ 2 * m := by dsimp [m]; omega
  have H : ∃ k : ℕ, d / 2 ≤ k * a := by
    have h : (r : ℝ) ≤ 2 * m := by exact_mod_cast hm
    exact ⟨m, by nlinarith [mul_le_mul_of_nonneg_right h ha]⟩
  let k := Nat.find H
  have hm' : (r : ℝ) ≤ 2 * m := by exact_mod_cast hm
  have hk : k ≤ m := Nat.find_min' H (by nlinarith [mul_le_mul_of_nonneg_right hm' ha])
  refine ⟨k, by dsimp [m] at hk; omega, Nat.find_spec H, ?_⟩
  by_cases h : k ≤ 1
  · have h' : (k : ℝ) ≤ 1 := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' ha]
  have hp : (k - 1 : ℕ) < Nat.find H := by change k - 1 < k; omega
  have hl : ((k - 1 : ℕ) : ℝ) * a < d / 2 := lt_of_not_ge (Nat.find_min H hp)
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hl
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  nlinarith [mul_le_mul_of_nonneg_right h2 ha, Real.two_le_pi]

private lemma pair_bound {u d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hl : d / 2 ≤ |u|) (hu : |u| ≤ π) :
    ‖1 + Complex.exp ((u : ℂ) * Complex.I)‖ ≤ 2 - d ^ 2 / 32 := by
  let z := Complex.exp ((u : ℂ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I u
  have hsq : ‖1 + z‖ ^ 2 = 2 + 2 * z.re := by
    have h := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at h
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    nlinarith
  have hcos : z.re ≤ 1 - d ^ 2 / 16 := by
    rw [show z.re = Real.cos u from Complex.exp_ofReal_mul_I_re u]
    rw [← Real.cos_abs]
    apply (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hu hl).trans
    have ha : |d / 2| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
    have hc := le_of_abs_le (Real.cos_bound ha)
    have hp := pow_le_pow_of_le_one (abs_nonneg (d / 2)) ha (by decide : 2 ≤ 4)
    rw [sq_abs] at hp
    nlinarith
  change ‖1 + z‖ ≤ _
  linarith [sq_nonneg (‖1 + z‖ - 2)]

private lemma shifted_sum (z : ℂ) (hz : ‖z‖ = 1) (n k : ℕ)
    (hk : 2 * k ≤ n) {e : ℝ} (he : 0 ≤ e) (hp : ‖1 + z ^ k‖ ≤ 2 - e) :
    ‖∑ j ∈ range n, z ^ j‖ ≤ n * (1 - e / 4) := by
  let m := n - k
  let S (l t : ℕ) := ∑ j ∈ range l, z ^ (t + j)
  have hS (l t : ℕ) : ‖S l t‖ ≤ (l : ℝ) := by
    exact (norm_sum_le _ _).trans (by simp [norm_pow, hz])
  have hpair : ‖S m 0 + S m k‖ ≤ (m : ℝ) * (2 - e) := by
    unfold S
    rw [← sum_add_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ range m, (2 - e) := by
        apply sum_le_sum
        intro j _
        rw [zero_add, pow_add, ← one_add_mul, norm_mul, norm_pow, hz, one_pow, mul_one]
        exact hp
      _ = _ := by simp [mul_sub]
  have hsplit (l t : ℕ) (h : l + t = n) : (∑ j ∈ range n, z ^ j) = S l 0 + S t l := by
    subst n
    simp only [S, zero_add, sum_range_add]
  have heq : (2 : ℂ) * (∑ j ∈ range n, z ^ j) =
      S m 0 + S m k + (S k 0 + S k m) := by
    rw [two_mul, hsplit m k (by dsimp [m]; omega)]
    have h := (hsplit m k (by dsimp [m]; omega)).symm.trans
      (hsplit k m (by dsimp [m]; omega))
    rw [show S m k = S m 0 + S k m - S k 0 from by rw [h]; ring]
    ring
  have hnorm := congrArg norm heq
  rw [norm_mul, Complex.norm_ofNat] at hnorm
  have hm : k ≤ m := by dsimp [m]; omega
  have hmk : m + k = n := by dsimp [m]; omega
  have hm' : (k : ℝ) ≤ m := by exact_mod_cast hm
  have hmk' : (m : ℝ) + k = n := by exact_mod_cast hmk
  have h₁ := norm_add_le (S m 0 + S m k) (S k 0 + S k m)
  have h₂ := norm_add_le (S k 0) (S k m)
  nlinarith [hS k 0, hS k m, mul_le_mul_of_nonneg_right hm' he,
    congrArg (fun x : ℝ => x * e) hmk']

/-- A uniform block bound with explicit constant, for any lower scale d. -/
theorem blockChar_bound {θ b d : ℝ} {r : ℕ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hb : |b| ≤ π) (hd : 0 ≤ d) (hd' : d ≤ 1) (hdr : d ≤ r * |b|) :
    ‖blockChar θ r b‖ ≤ Real.exp (-(θ * d ^ 2 / 128)) := by
  obtain ⟨k, hk, hl, hu⟩ := shift_exists (abs_nonneg b) hb hd' hdr
  let z := Complex.exp ((b : ℂ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I b
  have heq : z ^ k = Complex.exp ((((k : ℝ) * b : ℝ) : ℂ) * Complex.I) := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    push_cast
    rw [mul_assoc]
  have hp : ‖1 + z ^ k‖ ≤ 2 - d ^ 2 / 32 := by
    rw [heq]
    apply pair_bound hd hd'
    · simpa [abs_mul] using hl
    · simpa [abs_mul] using hu
  have hs := shifted_sum z hz (r + 1) k hk (by positivity) hp
  have hn : 0 < ((r + 1 : ℕ) : ℝ) := by positivity
  unfold blockChar
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hθ'),
    abs_of_nonneg hθ, abs_of_pos hn]
  rw [mul_comm ((r + 1 : ℕ) : ℝ)] at hs
  have hdiv := (div_le_iff₀ hn).mpr hs
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiv hθ)).trans
  apply le_trans _ (Real.add_one_le_exp _)
  apply le_of_eq
  ring

/-- Any lower bound for the distance to the lattice can be used.
The frequency t is signed and n is coerced to a positive real. -/
theorem blockChar_lattice {θ t n ℓ δ : ℝ} {r : ℕ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hn : 0 < n) (hℓ : 0 < ℓ)
    (hscale : n ≤ 2 * ℓ * r) (hδ : 0 ≤ δ)
    (hdist : ∀ q : ℤ, δ ≤ |t / (2 * π) - q * n|) :
    ‖blockChar θ r (t / n)‖ ≤
      Real.exp (-(θ * (min 1 (δ / ℓ)) ^ 2 / 128)) := by
  have hπ := Real.pi_pos
  let y := t / n / (2 * π)
  let q := round y
  let b := 2 * π * (y - q)
  have hb : |b| ≤ π := by
    dsimp [b, q]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    linarith [mul_le_mul_of_nonneg_left (abs_sub_round y) hπ.le]
  have ht : t / n = b + q * (2 * π) := by
    dsimp [b, y]
    field_simp
    ring
  have hz : Complex.exp (((t / n : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) := by
    rw [ht]
    push_cast
    rw [add_mul, mul_assoc (q : ℂ), Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hdist' : δ ≤ |b| * n / (2 * π) := by
    have he : t / (2 * π) - q * n = b * n / (2 * π) := by
      dsimp [b, y]
      field_simp
    simpa only [he, abs_div, abs_mul, abs_of_pos hn, abs_of_pos hπ,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] using hdist q
  have hdr : δ / ℓ ≤ r * |b| := by
    apply (div_le_iff₀ hℓ).mpr
    apply hdist'.trans
    apply (div_le_iff₀ (by positivity : 0 < 2 * π)).mpr
    have h₁ := mul_le_mul_of_nonneg_left hscale (abs_nonneg b)
    have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ π by linarith [Real.two_le_pi])
      (show 0 ≤ 2 * ℓ * r * |b| by positivity)
    linarith
  have hg := blockChar_bound hθ hθ' hb
    (le_min zero_le_one (div_nonneg hδ hℓ.le)) (min_le_left _ _)
    ((min_le_right _ _).trans hdr)
  unfold blockChar at *
  rwa [hz]

end P312
