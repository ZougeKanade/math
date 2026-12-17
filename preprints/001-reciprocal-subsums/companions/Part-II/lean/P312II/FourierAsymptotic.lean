module

public import P312II.FourierNumeric
public import P312II.BumpTail
public import P312II.IterArith
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

open scoped BigOperators Classical
open Filter Set

namespace P312II

noncomputable section

set_option maxHeartbeats 2000000
set_option linter.style.haveILetI false

lemma quarter_pow_eq_exp (M : ℕ) :
    (1 / 4 : ℝ) ^ M = Real.exp (-(M : ℝ) * Real.log 4) := by
  rw [← Real.rpow_natCast]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  congr 1
  have h : Real.log (1 / 4 : ℝ) = -Real.log 4 := by
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [h]
  ring

lemma exists_bf_large_threshold :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      Real.exp (-x) * (2 * (Nat.floor (x ^ 4) : ℝ) + 1) ≤ bumpNearD := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / bumpNearD)
  refine ⟨Real.exp 1000 + 13000 + 2 * (n : ℝ), ?_⟩
  intro x hx
  have hxn : 2 * (n : ℝ) ≤ x := by
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have he := (Real.exp_pos (1000 : ℝ)).le
    linarith
  have hx13 : (13000 : ℝ) ≤ x := by
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have he := (Real.exp_pos (1000 : ℝ)).le
    linarith
  have hx1000 : (1000 : ℝ) ≤ x := by linarith
  have hx4ge1 : (1 : ℝ) ≤ x ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ x) 4
    norm_num at h
    exact h
  have hfloor := Nat.floor_le (show 0 ≤ x ^ 4 by positivity)
  have hbfin : 2 * (Nat.floor (x ^ 4) : ℝ) + 1 ≤ 3 * x ^ 4 := by
    nlinarith [hfloor, hx4ge1]
  have hxhalf : (n : ℝ) ≤ x / 2 := by linarith
  have hnleexp : (n : ℝ) ≤ Real.exp (x / 2) := by
    have ha : (n : ℝ) ≤ Real.exp (n : ℝ) := by
      have h := Real.add_one_le_exp (n : ℝ)
      linarith
    exact le_trans ha (Real.exp_le_exp.mpr hxhalf)
  have h1b : 1 / bumpNearD ≤ Real.exp (x / 2) := le_trans hn.le hnleexp
  have hmm := mul_le_mul_of_nonneg_right h1b bumpNearD_pos.le
  have hlhs : (1 / bumpNearD) * bumpNearD = 1 := by
    field_simp [ne_of_gt bumpNearD_pos]
  rw [hlhs] at hmm
  have hhalf : Real.exp (-x / 2) ≤ bumpNearD := by
    rw [show -x / 2 = -(x / 2) by ring, Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀' (Real.exp_pos (x / 2))).mpr hmm
  have ht : x / 16 ≤ Real.exp (x / 16) := by
    have h := Real.add_one_le_exp (x / 16)
    linarith
  have htp : (0 : ℝ) ≤ x / 16 := by linarith
  have hp8 := pow_le_pow_left₀ htp ht 8
  have he8 : (Real.exp (x / 16)) ^ 8 = Real.exp (x / 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hmainpow : (3 : ℝ) * x ^ 4 ≤ (x / 16) ^ 8 := by
    have hx4big : 3 * (16 : ℝ) ^ 8 ≤ x ^ 4 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 13000) hx13 4
      norm_num at h ⊢
      linarith
    have hx4non : 0 ≤ x ^ 4 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hx4big hx4non
    have hx8rel : x ^ 8 = x ^ 4 * x ^ 4 := by ring
    have hdiv : (x / 16) ^ 8 = x ^ 8 / (16 : ℝ) ^ 8 := by rw [div_pow]
    rw [hdiv, le_div_iff₀ (by positivity : (0 : ℝ) < (16 : ℝ) ^ 8)]
    nlinarith [hmul, hx8rel]
  rw [he8] at hp8
  have h3 : (3 : ℝ) * x ^ 4 ≤ Real.exp (x / 2) := le_trans hmainpow hp8
  have hb := mul_le_mul_of_nonneg_left (le_trans hbfin h3) (Real.exp_pos (-x)).le
  have heq : Real.exp (-x) * Real.exp (x / 2) = Real.exp (-x / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc Real.exp (-x) * (2 * (Nat.floor (x ^ 4) : ℝ) + 1)
      ≤ Real.exp (-x) * Real.exp (x / 2) := hb
    _ = Real.exp (-x / 2) := heq
    _ ≤ bumpNearD := hhalf

lemma exists_energy_small_threshold :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      bumpFTEnergy * Real.exp (-x) ≤ 1 / 160 := by
  refine ⟨160 * bumpFTEnergy + 1, ?_⟩
  intro x hx
  have hBnn : 0 ≤ bumpFTEnergy := bumpFTEnergy_nonneg
  have hxpos : 0 < x := by nlinarith
  have hxgt : (160 : ℝ) * bumpFTEnergy < x := by linarith
  have hxexp : x ≤ Real.exp x := by
    have h := Real.add_one_le_exp x
    linarith
  have hinv : Real.exp (-x) ≤ 1 / x := by
    have h := one_div_le_one_div_of_le hxpos hxexp
    have he : Real.exp (-x) = 1 / Real.exp x := by rw [Real.exp_neg, one_div]
    rw [he]
    exact h
  have hmul := mul_le_mul_of_nonneg_left hinv hBnn
  have hBx : bumpFTEnergy * (1 / x) ≤ 1 / 160 := by
    have hdiv : bumpFTEnergy * (1 / x) = bumpFTEnergy / x := by ring
    rw [hdiv, div_le_iff₀ hxpos]
    linarith
  linarith

lemma exists_badsmall_threshold :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      (1 / 4 : ℝ) ^ sampleJ x *
        ((Nat.floor (Real.exp (3 * x)) + 1 : ℕ) : ℝ) < 1 / 320 := by
  refine ⟨13000, ?_⟩
  intro x hx
  have hxpos : 0 < x := by linarith
  let M : ℕ := Nat.floor (100 * x)
  have hMleJ : M ≤ sampleJ x := by
    have h1 : (M : ℝ) ≤ 100 * x := by
      dsimp [M]
      exact Nat.floor_le (by positivity)
    have h2 : (100 * x : ℝ) ≤ (sampleJ x : ℝ) := by
      dsimp [sampleJ]
      exact Nat.le_ceil (100 * x)
    have hreal : (M : ℝ) ≤ (sampleJ x : ℝ) := le_trans h1 h2
    exact_mod_cast hreal
  have hpowle : (1 / 4 : ℝ) ^ (sampleJ x) ≤ (1 / 4 : ℝ) ^ M := by
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hMleJ
  have hMlower : (100 * x - 1 : ℝ) < (M : ℝ) := by
    have h := Nat.lt_floor_add_one (100 * x)
    dsimp [M]
    linarith
  have hMnonneg : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have hlog4eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog4ge : (1 : ℝ) ≤ Real.log 4 := by
    have h := log_two_bounds.2
    rw [hlog4eq]
    nlinarith
  have hlog4pos : 0 < Real.log 4 := by linarith
  have hMB : (100 * x - 1 : ℝ) ≤ (M : ℝ) * Real.log 4 := by
    have h1 : (100 * x - 1 : ℝ) ≤ (M : ℝ) := le_of_lt hMlower
    have h1nn : 0 ≤ 100 * x - 1 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left hlog4ge h1nn
    have h3 := mul_le_mul_of_nonneg_left h1 hlog4pos.le
    nlinarith
  have hargle : 3 * x - (M : ℝ) * Real.log 4 ≤ -1000 := by nlinarith [hMB, hx]
  have hexple : Real.exp (3 * x - (M : ℝ) * Real.log 4) ≤ Real.exp (-1000) :=
    Real.exp_le_exp.mpr hargle
  have hfloorle : (Nat.floor (Real.exp (3 * x)) : ℝ) ≤ Real.exp (3 * x) :=
    Nat.floor_le (Real.exp_pos _).le
  have hexp3ge1 : (1 : ℝ) ≤ Real.exp (3 * x) := by
    have h := Real.add_one_le_exp (3 * x)
    have h3nn : 0 ≤ 3 * x := by linarith
    linarith
  have hplus : ((Nat.floor (Real.exp (3 * x)) + 1 : ℕ) : ℝ) ≤
      2 * Real.exp (3 * x) := by
    push_cast
    linarith
  have hstep : (1 / 4 : ℝ) ^ M * ((Nat.floor (Real.exp (3 * x)) + 1 : ℕ) : ℝ) =
      Real.exp (-(M : ℝ) * Real.log 4) *
        ((Nat.floor (Real.exp (3 * x)) + 1 : ℕ) : ℝ) := by rw [quarter_pow_eq_exp]
  have hlast : 2 * Real.exp (-1000) < 1 / 320 := by
    have hexp1000 : (1001 : ℝ) ≤ Real.exp 1000 := by
      have h := Real.add_one_le_exp (1000 : ℝ)
      norm_num at h
      exact h
    rw [Real.exp_neg]
    rw [show (2 : ℝ) * (Real.exp 1000)⁻¹ = 2 / Real.exp 1000 by rw [div_eq_mul_inv]]
    rw [div_lt_iff₀ (Real.exp_pos 1000)]
    nlinarith
  calc (1 / 4 : ℝ) ^ sampleJ x * ((Nat.floor (Real.exp (3 * x)) + 1 : ℕ) : ℝ)
      ≤ (1 / 4 : ℝ) ^ M * ((Nat.floor (Real.exp (3 * x)) + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hpowle (Nat.cast_nonneg _)
    _ = Real.exp (-(M : ℝ) * Real.log 4) *
        ((Nat.floor (Real.exp (3 * x)) + 1 : ℕ) : ℝ) := hstep
    _ ≤ Real.exp (-(M : ℝ) * Real.log 4) * (2 * Real.exp (3 * x)) :=
        mul_le_mul_of_nonneg_left hplus (Real.exp_pos _).le
    _ = 2 * Real.exp (3 * x - (M : ℝ) * Real.log 4) := by
        have hA : Real.exp (-(M : ℝ) * Real.log 4) * Real.exp (3 * x) =
            Real.exp (3 * x + (-(M : ℝ) * Real.log 4)) := by
          rw [← Real.exp_add]
          congr 1
          ring_nf
        calc Real.exp (-(M : ℝ) * Real.log 4) * (2 * Real.exp (3 * x))
            = 2 * (Real.exp (-(M : ℝ) * Real.log 4) * Real.exp (3 * x)) := by ring
          _ = 2 * Real.exp (3 * x + (-(M : ℝ) * Real.log 4)) := by rw [hA]
          _ = 2 * Real.exp (3 * x - (M : ℝ) * Real.log 4) := by
              congr 1
              ring_nf
    _ ≤ 2 * Real.exp (-1000) := mul_le_mul_of_nonneg_left hexple (by norm_num)
    _ < 1 / 320 := hlast

lemma exists_fourierNumeric :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ y R : ℝ, ∀ P : Finset ℕ, ∀ T : ℕ,
      (L x) ^ 2 ≤ y → y ≤ Real.sqrt x →
      P.card = T → (T : ℝ) ≤ x ^ 2 →
      R = (T : ℝ) / (128 * (x / y)) →
      tableR0 ≤ R → R ≤ 5 * (x / y) →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Real.exp y ≤ (p : ℝ)) →
      FourierNumeric P x y R T := by
  obtain ⟨X1, hX1⟩ := exists_bf_large_threshold
  obtain ⟨X2, hX2⟩ := exists_energy_small_threshold
  obtain ⟨X3, hX3⟩ := exists_badsmall_threshold
  let X : ℝ := max X1 (max X2 (max X3 (Real.exp 1000)))
  refine ⟨X, ?_⟩
  intro x hx y R P T hyL hySqrt hPcard hTle hRdef hR0 hR5 hprime hpexp
  have hx1 : X1 ≤ x := le_trans (le_max_left _ _) hx
  have hrest1 : max X2 (max X3 (Real.exp 1000)) ≤ x := le_trans (le_max_right _ _) hx
  have hx2 : X2 ≤ x := le_trans (le_max_left _ _) hrest1
  have hrest2 : max X3 (Real.exp 1000) ≤ x := le_trans (le_max_right _ _) hrest1
  have hx3 : X3 ≤ x := le_trans (le_max_left _ _) hrest2
  have hxe : Real.exp 1000 ≤ x := le_trans (le_max_right _ _) hrest2
  have hx1000 : (1000 : ℝ) ≤ x := by
    have h : (1000 : ℝ) ≤ Real.exp 1000 := by
      have hh := Real.add_one_le_exp (1000 : ℝ)
      norm_num at hh
      linarith
    linarith
  have hLX : (1000 : ℝ) ≤ L x := by
    rw [L]
    have h := Real.log_le_log (Real.exp_pos (1000 : ℝ)) hxe
    rwa [Real.log_exp] at h
  have hbf : Real.exp (-x) * (2 * (Nat.floor (x ^ 4) : ℝ) + 1) ≤ bumpNearD := hX1 x hx1
  have hE : bumpFTEnergy * Real.exp (-x) ≤ 1 / 160 := hX2 x hx2
  have hB : (1 / 4 : ℝ) ^ sampleJ x *
      ((Nat.floor (Real.exp (3 * x)) + 1 : ℕ) : ℝ) < 1 / 320 := hX3 x hx3
  exact fourierNumeric_core hx1000 hLX hyL hySqrt hPcard hTle hRdef hR0 hR5
    hprime hpexp hbf hE hB

end
end P312II
