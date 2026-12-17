module

public import P312II.FourierTable
public import P312II.Growth
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

open scoped BigOperators Classical
open Filter Set

namespace P312II

noncomputable section

set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

lemma exp_nat_mul_L {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.exp ((n : ℝ) * L x) = x ^ n := by
  rw [L]
  rw [Real.exp_nat_mul, Real.exp_log hx]

lemma exp_neg_le_inv_pow {x y : ℝ} (hx : 0 < x) {n : ℕ}
    (hy : (n : ℝ) * L x ≤ y) :
    Real.exp (-y) ≤ (x ^ n)⁻¹ := by
  have h := Real.exp_le_exp.mpr (by linarith : -y ≤ -((n : ℝ) * L x))
  have he : Real.exp (-((n : ℝ) * L x)) = (x ^ n)⁻¹ := by
    rw [Real.exp_neg, exp_nat_mul_L hx n]
  rwa [he] at h

/-- The purely numerical hypotheses needed to instantiate the finite Fourier
table lemma. -/
lemma fourierNumeric_core
    {P : Finset ℕ} {x y R : ℝ} {T : ℕ}
    (hx1000 : 1000 ≤ x) (hLX : 1000 ≤ L x)
    (hyL : (L x) ^ 2 ≤ y) (hySqrt : y ≤ Real.sqrt x)
    (hPcard : P.card = T) (hTle : (T : ℝ) ≤ x ^ 2)
    (hRdef : R = (T : ℝ) / (128 * (x / y)))
    (hR0 : tableR0 ≤ R) (hR5 : R ≤ 5 * (x / y))
    (hprime : ∀ p ∈ P, p.Prime)
    (hpexp : ∀ p ∈ P, Real.exp y ≤ (p : ℝ))
    (hbfLarge : Real.exp (-x) * (2 * (Nat.floor (x ^ 4) : ℝ) + 1) ≤ bumpNearD)
    (hELarge : bumpFTEnergy * Real.exp (-x) ≤ 1 / 160)
    (hBsmall : (1 / 4 : ℝ) ^ sampleJ x *
      ((Nat.floor (Real.exp (3 * x)) + 1 : ℕ) : ℝ) < 1 / 320) :
    FourierNumeric P x y R T := by
  have hxpos : 0 < x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 < x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hLpos : 0 < L x := by linarith
  have hypos : 0 < y := by
    have hsq : 0 < (L x) ^ 2 := pow_pos hLpos 2
    linarith
  have hprod20 : 0 ≤ (L x) * (L x - 20) :=
    mul_nonneg hLpos.le (by linarith)
  have hy20 : 20 * L x ≤ y := by nlinarith [hyL, hprod20]
  have hexpNeg : Real.exp (-y) ≤ (x ^ 20)⁻¹ := exp_neg_le_inv_pow hxpos hy20
  have hexpBig : x ^ 20 ≤ Real.exp y := by
    have h := Real.exp_le_exp.mpr hy20
    have he : Real.exp (20 * L x) = x ^ 20 := by
      simpa using exp_nat_mul_L hxpos 20
    rwa [he] at h
  have hsqrtle : Real.sqrt x ≤ x := by
    have h := (Real.sqrt_le_self_iff (x := x)).mpr (Or.inr (by linarith))
    exact h
  have hylex : y ≤ x := le_trans hySqrt hsqrtle
  have hgpos : 0 < x / y := div_pos hxpos hypos
  have hg1 : 1 ≤ x / y := by
    rw [le_div_iff₀ hypos]
    linarith
  have hyge1 : 1 ≤ y := by linarith
  have hgleX : x / y ≤ x := by
    rw [div_le_iff₀ hypos]
    nlinarith
  have hRle5x : R ≤ 5 * x := by
    have h := mul_le_mul_of_nonneg_left hgleX (by norm_num : (0 : ℝ) ≤ 5)
    linarith
  have hRge4 : 4 ≤ R := le_trans four_le_tableR0 hR0
  have hDne : (128 : ℝ) * (x / y) ≠ 0 :=
    ne_of_gt (mul_pos (by norm_num) hgpos)
  have hTval : (T : ℝ) = 128 * (x / y) * R := by
    have hm := (eq_div_iff hDne).mp hRdef
    calc (T : ℝ) = R * (128 * (x / y)) := hm.symm
      _ = 128 * (x / y) * R := by ring
  have hTposR : (0 : ℝ) < T := by
    rw [hTval]
    exact mul_pos (mul_pos (by norm_num) hgpos) (by linarith)
  have hTpos : 0 < T := by exact_mod_cast hTposR
  let m : ℕ := sampleM T (x / y)
  let J : ℕ := sampleJ x
  let U : ℕ := Nat.floor (x ^ 4)
  have hmEq : m = Nat.ceil R := by
    dsimp [m, sampleM]
    congr 1
    exact hRdef.symm
  have hmR : R ≤ (m : ℝ) := by
    rw [hmEq]
    exact Nat.le_ceil R
  have hmpos : 0 < m := by
    have hposR : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by linarith [hRge4]) hmR
    exact_mod_cast hposR
  have hm2 : (m : ℝ) ≤ 2 * R := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ R by linarith [hRge4])
    have hlt' : (m : ℝ) < R + 1 := by
      rw [hmEq]
      exact hlt
    linarith
  have hJpos : 0 < J := by
    dsimp [J, sampleJ]
    have h100 : (0 : ℝ) < 100 * x := by positivity
    have hle := Nat.le_ceil (100 * x)
    have hpos : (0 : ℝ) < (Nat.ceil (100 * x) : ℝ) := lt_of_lt_of_le h100 hle
    exact_mod_cast hpos
  have hmT : 8 * m ≤ T := by
    have hreal : (8 : ℝ) * (m : ℝ) ≤ (T : ℝ) := by
      have h1 : (8 : ℝ) * (m : ℝ) ≤ 16 * R := by nlinarith [hm2]
      have h2 : 16 * R ≤ 128 * (x / y) * R := by
        have hg128 : (16 : ℝ) ≤ 128 * (x / y) := by
          have := mul_le_mul_of_nonneg_left hg1 (by norm_num : (0 : ℝ) ≤ 128)
          nlinarith
        nlinarith [hRge4]
      linarith [hTval]
    exact_mod_cast hreal
  have hmleT : m ≤ T := by omega
  have hPpos : ∀ p ∈ P, 0 < p := by
    intro p hp
    exact (hprime p hp).pos
  have hUle : (U : ℝ) ≤ x ^ 4 := by
    dsimp [U]
    exact Nat.floor_le (by positivity)
  have hx4pos : 0 < x ^ 4 := by positivity
  have hx4ge1 : (1 : ℝ) ≤ x ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hx1.le 4
    norm_num at h
    exact h
  have hx2big : (1000000 : ℝ) ≤ x ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) hx1000 2
    norm_num at h
    exact h
  have hx4ge5x : 5 * x ≤ x ^ 4 := by
    have hx3 : (5 : ℝ) ≤ x ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) hx1000 3
      norm_num at h
      linarith
    have h := mul_le_mul_of_nonneg_right hx3 hx0
    nlinarith
  have hparlow : Real.exp (-y) < 3 / (8 * (T : ℝ)) := by
    have hcomp : 3 / (8 * x ^ 2) ≤ 3 / (8 * (T : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hTle]
    have hmain : (x ^ 20)⁻¹ < 3 / (8 * x ^ 2) := by
      rw [inv_eq_one_div, div_lt_div_iff₀ (pow_pos hxpos 20) (by positivity)]
      have hx18 : (1000 : ℝ) ^ 18 ≤ x ^ 18 :=
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) hx1000 18
      have hxpowrel : x ^ 20 = x ^ 2 * x ^ 18 := by ring
      nlinarith [hx18, hxpowrel]
    exact lt_of_le_of_lt hexpNeg (lt_of_lt_of_le hmain hcomp)
  have hparup : 5 / (8 * (T : ℝ)) + 5 / (8 * (m : ℝ)) + Real.exp (-y) ≤ 2 / R := by
    have hTR : R ≤ (T : ℝ) := by
      rw [hTval]
      have hg128 : (1 : ℝ) ≤ 128 * (x / y) := by
        have := mul_le_mul_of_nonneg_left hg1 (by norm_num : (0 : ℝ) ≤ 128)
        nlinarith
      nlinarith [hRge4]
    have h1 : 5 / (8 * (T : ℝ)) ≤ 5 / (8 * R) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : 5 / (8 * (m : ℝ)) ≤ 5 / (8 * R) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hexpR : Real.exp (-y) ≤ 3 / (4 * R) := by
      refine le_trans hexpNeg ?_
      have hlow : 3 / (20 * x) ≤ 3 / (4 * R) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hRle5x]
      refine le_trans ?_ hlow
      rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos hxpos 20) (by positivity)]
      have hx19 : (32 : ℝ) ≤ x ^ 19 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx2 19
        norm_num at h
        linarith
      have h19 := mul_le_mul_of_nonneg_right hx19 hx0
      nlinarith
    have hsum : 5 / (8 * R) + 5 / (8 * R) + 3 / (4 * R) = 2 / R := by
      field_simp
      ring
    linarith
  have hA10 : (1 / 10 : ℝ) ≤ 2 * (U : ℝ) + 1 := by
    have hnn : (0 : ℝ) ≤ (U : ℝ) := Nat.cast_nonneg U
    linarith
  have hphaseA : 2 * Real.pi * (2 * (U : ℝ) + 1) * (T : ℝ) *
      Real.exp (-y) ≤ 1 / 4 := by
    have hconv : 2 * (U : ℝ) + 1 ≤ 3 * x ^ 4 := by nlinarith [hUle, hx4ge1]
    have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_le_four]
    have hprod : 2 * Real.pi * (2 * (U : ℝ) + 1) * (T : ℝ) *
        Real.exp (-y) ≤ 8 * (3 * x ^ 4) * x ^ 2 * (x ^ 20)⁻¹ := by
      gcongr
    have hpow : 8 * (3 * x ^ 4) * x ^ 2 * (x ^ 20)⁻¹ = 24 * (x ^ 14)⁻¹ := by
      field_simp [ne_of_gt hxpos]
      ring
    have hx14 : (96 : ℝ) ≤ x ^ 14 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx2 14
      norm_num at h
      linarith
    have hfin : 24 * (x ^ 14)⁻¹ ≤ 1 / 4 := by
      have hx14pos : 0 < x ^ 14 := pow_pos hxpos 14
      have hdiv : 24 / x ^ 14 = 24 * (x ^ 14)⁻¹ := by rw [div_eq_mul_inv]
      rw [← hdiv, div_le_iff₀ hx14pos]
      nlinarith [hx14]
    calc 2 * Real.pi * (2 * (U : ℝ) + 1) * (T : ℝ) * Real.exp (-y)
        ≤ 8 * (3 * x ^ 4) * x ^ 2 * (x ^ 20)⁻¹ := hprod
      _ = 24 * (x ^ 14)⁻¹ := hpow
      _ ≤ 1 / 4 := hfin
  have hAa : 2 * (U : ℝ) + 1 ≤ Real.exp (3 * x) := by
    have hhalf := Real.add_one_le_exp (x / 2)
    have hhalfge : x / 2 ≤ Real.exp (x / 2) := by linarith
    have hpow := pow_le_pow_left₀ (show 0 ≤ x / 2 by linarith) hhalfge 6
    have hexpeq : (Real.exp (x / 2)) ^ 6 = Real.exp (3 * x) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hmul : (1000000 : ℝ) ≤ x ^ 2 := hx2big
    have hmore := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ x ^ 4)
    have hrel : (x / 2) ^ 6 = x ^ 6 / 64 := by ring
    have hx4nn : 0 ≤ x ^ 4 := hx4pos.le
    nlinarith [hpow, hexpeq, hUle, hrel, hmore, hx4ge1]
  have hx16 : (65536 : ℝ) ≤ x ^ 16 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx2 16
    norm_num at h
    exact h
  have hx20ge : (65536 : ℝ) * x ^ 4 ≤ x ^ 20 := by
    have h := mul_le_mul_of_nonneg_left hx16 (by positivity : (0 : ℝ) ≤ x ^ 4)
    have hx20eq : x ^ 20 = x ^ 4 * x ^ 16 := by ring
    nlinarith
  have hx19big : (32 : ℝ) ≤ x ^ 19 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx2 19
    norm_num at h
    linarith
  have hxlin : (2560 : ℝ) * x ≤ x ^ 20 := by
    have h := mul_le_mul_of_nonneg_right hx19big hx0
    have hx20eq : x ^ 20 = x ^ 19 * x := by ring
    nlinarith
  have hpbig : ∀ p ∈ P, 2 * (U : ℝ) + 1 < (p : ℝ) := by
    intro p hp
    have h1 : 2 * (U : ℝ) + 1 ≤ 65536 * x ^ 4 := by nlinarith [hUle, hx4ge1]
    have h2 := hx20ge
    have h3 := hexpBig
    have h4 := hpexp p hp
    linarith
  have hU2 : ∀ p ∈ P, 2 * U < p := by
    intro p hp
    have hreal : (2 * (U : ℝ)) < (p : ℝ) := by linarith [hpbig p hp]
    exact_mod_cast hreal
  have hRfloorle : (Nat.floor R : ℝ) ≤ R := Nat.floor_le (by linarith [hRge4])
  have hU2R : ∀ p ∈ P, 2 * Nat.floor R < p := by
    intro p hp
    have hreal : (2 : ℝ) * (Nat.floor R : ℝ) < (p : ℝ) := by
      have h3 := hexpBig
      have h4 := hpexp p hp
      nlinarith [hRfloorle, hRle5x, hxlin]
    exact_mod_cast hreal
  have hmle10x : (m : ℝ) ≤ 10 * x := by nlinarith [hm2, hRle5x]
  have hp16 : ∀ p ∈ P, 16 * m ≤ p := by
    intro p hp
    have hreal : (16 : ℝ) * (m : ℝ) ≤ (p : ℝ) := by
      have h1 : (16 : ℝ) * (m : ℝ) ≤ 160 * x := by nlinarith
      have h2 : (160 : ℝ) * x ≤ x ^ 20 := by
        have hx19b := hx19big
        have h := mul_le_mul_of_nonneg_right hx19b hx0
        nlinarith
      have h3 := hexpBig
      have h4 := hpexp p hp
      linarith
    exact_mod_cast hreal
  have hhlarge : ∀ p ∈ P, 32 ≤ sampleH1 m p := by
    intro p hp
    rw [sampleH1, Nat.le_div_iff_mul_le (show 0 < 8 * m by positivity)]
    have hreal : ((32 * (8 * m) : ℕ) : ℝ) ≤ (p : ℝ) := by
      have hcast : ((32 * (8 * m) : ℕ) : ℝ) = 32 * 8 * (m : ℝ) := by push_cast; ring
      rw [hcast]
      have h1 : (32 : ℝ) * 8 * (m : ℝ) ≤ 2560 * x := by nlinarith
      have h2 := hxlin
      have h3 := hexpBig
      have h4 := hpexp p hp
      linarith
    exact_mod_cast hreal
  have hD : 0 < sampleD x T := by
    dsimp [sampleD]
    exact mul_pos (mul_pos (by norm_num) hJpos) hTpos
  have hJle : (J : ℝ) ≤ 100 * x + 1 := by
    dsimp [J, sampleJ]
    exact (Nat.ceil_lt_add_one (show 0 ≤ 100 * x by positivity)).le
  have hDexpr : (sampleD x T : ℝ) = 8 * (J : ℝ) * (T : ℝ) := by
    dsimp [sampleD, J]
    push_cast
    ring
  have hDU : (sampleD x T : ℝ) ≤ (U : ℝ) - 1 := by
    have h1 : 8 * (J : ℝ) * (T : ℝ) ≤ 8 * (100 * x + 1) * (T : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hJle (by positivity : (0 : ℝ) ≤ 8 * (T : ℝ))
      have hTnn : 0 ≤ (T : ℝ) := hTposR.le
      nlinarith
    have h2 : 8 * (100 * x + 1) * (T : ℝ) ≤ 8 * (100 * x + 1) * x ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hTle (by positivity : (0 : ℝ) ≤ 8 * (100 * x + 1))
      nlinarith
    have h3 : 8 * (100 * x + 1) * x ^ 2 ≤ x ^ 4 - 2 := by
      nlinarith [hx1000, pow_nonneg hx0 2, pow_nonneg hx0 3, pow_nonneg hx0 4,
        mul_nonneg (by linarith : (0 : ℝ) ≤ x - 800) (pow_nonneg hx0 3)]
    have hUlow : x ^ 4 < (U : ℝ) + 1 := by
      dsimp [U]
      exact Nat.lt_floor_add_one (x ^ 4)
    linarith [hDexpr]
  have hUge : 1 ≤ U := by
    have hUlow : x ^ 4 < (U : ℝ) + 1 := by
      dsimp [U]
      exact Nat.lt_floor_add_one (x ^ 4)
    have : (1 : ℝ) < (U : ℝ) := by nlinarith [hUlow, hx4ge1]
    exact_mod_cast this.le
  have hTRle : R ≤ 5 * x := hRle5x
  have hRU : Nat.floor R ≤ Nat.floor (x ^ 4) := by
    apply Nat.floor_mono
    linarith
  have hqRall : (Nat.floor (Real.exp (3 * x)) : ℝ) + R ≤ Real.exp (4 * x) := by
    have hfloor := Nat.floor_le (show 0 ≤ Real.exp (3 * x) by positivity)
    have hxexp := Real.add_one_le_exp x
    have hmul := mul_le_mul_of_nonneg_left hxexp (Real.exp_pos (3 * x)).le
    have h3 := Real.add_one_le_exp (3 * x)
    have hx3m := mul_le_mul_of_nonneg_left h3 hx0
    have h4 : Real.exp (3 * x) * Real.exp x = Real.exp (4 * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp3pos : 0 < Real.exp (3 * x) := Real.exp_pos _
    nlinarith [hfloor, hRle5x, hmul, h4, hx3m, hexp3pos, hx0, hx1000]
  have hcpos : (0 : ℝ) < Fintype.card (Fin (sampleM T (x / y)) ↪ PCols P) := by
    have hcardPcols : Fintype.card (PCols P) = T := by simpa [PCols] using hPcard
    have hlecard : Fintype.card (Fin m) ≤ Fintype.card (PCols P) := by
      simpa [hcardPcols] using hmleT
    have hnon := Function.Embedding.nonempty_of_card_le hlecard
    have hcposNat : 0 < Fintype.card (Fin m ↪ PCols P) := Fintype.card_pos_iff.mpr hnon
    exact_mod_cast hcposNat
  have hBadsmall : (Fintype.card (Fin (sampleM T (x / y)) ↪ PCols P) : ℝ) *
      (1 / 4 : ℝ) ^ sampleJ x *
      ((Nat.floor (Real.exp (3 * x)) + 1 : ℕ) : ℝ) <
      (Fintype.card (Fin (sampleM T (x / y)) ↪ PCols P) : ℝ) / 320 := by
    have hscaled := mul_lt_mul_of_pos_left hBsmall hcpos
    have htarget : Fintype.card (Fin (sampleM T (x / y)) ↪ PCols P) *
        ((1 / 4 : ℝ) ^ sampleJ x * ((Nat.floor (Real.exp (3 * x)) + 1 : ℕ) : ℝ)) <
        Fintype.card (Fin (sampleM T (x / y)) ↪ PCols P) * (1 / 320) := by
      simpa [mul_assoc] using hscaled
    nlinarith
  exact {
    hy := hypos
    hx0 := hx0
    hTpos := hTpos
    hm := hmpos
    hJpos := hJpos
    hPpos := hPpos
    hparlow := hparlow
    hparup := hparup
    hA10 := hA10
    hphaseA := hphaseA
    hbfA := hbfLarge
    hAa := hAa
    hE := hELarge
    hD := hD
    hU2 := hU2
    hDU := hDU
    hBadsmall := hBadsmall
    hhlarge := hhlarge
    hp16 := hp16
    hR0 := hR0
    hm2 := hm2
    hU2R := hU2R
    hmT := hmT
    hRU := hRU
    hg1 := hg1
    hqRall := hqRall
  }

end
end P312II
