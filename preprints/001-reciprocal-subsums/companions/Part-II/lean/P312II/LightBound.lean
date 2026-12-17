module

public import P312II.LightMass
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option maxHeartbeats 800000

lemma sqrt_two_pow (i : ℕ) : Real.sqrt ((2 : ℝ) ^ i) = (Real.sqrt 2) ^ i := by
  induction i with
  | zero => norm_num
  | succ k ih =>
      rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

lemma sqrt2_inv_le_three_quarters : (Real.sqrt 2)⁻¹ ≤ (3 / 4 : ℝ) := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, hsq]; norm_num
  nlinarith [sq_nonneg (((Real.sqrt 2)⁻¹) - (3 / 4 : ℝ))]

lemma sum_inv_sqrt_two_pow_le_four (J : ℕ) :
    (∑ i ∈ Finset.range J, ((Real.sqrt 2)⁻¹) ^ i) ≤ 4 := by
  let q : ℝ := (Real.sqrt 2)⁻¹
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by linarith [sqrt2_inv_le_three_quarters]
  have hsum := (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum (Finset.range J) (fun i _ => by positivity)
  rw [tsum_geometric_of_lt_one hq0 hq1] at hsum
  have hden : (1 / 4 : ℝ) ≤ 1 - q := by linarith [sqrt2_inv_le_three_quarters]
  have hinv : (1 - q)⁻¹ ≤ 4 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 4) hden
    simpa [one_div] using h
  exact hsum.trans hinv

lemma sum_bandBound_light_le {D x y : ℝ} (hD : 0 < D) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hg : 1 ≤ x / y) :
    (∑ i ∈ Finset.range (2 * Nat.ceil x),
      bandBound D x y ((1 / (x / y)) / (2 : ℝ) ^ i)) ≤
      100 * (D + 1) ^ 2 * x := by
  let g : ℝ := x / y
  let J : ℕ := 2 * Nat.ceil x
  let a : ℕ → ℝ := fun i => (1 / g) / (2 : ℝ) ^ i
  have hgpos : 0 < g := by dsimp [g]; positivity
  have hg1 : 1 ≤ g := hg
  have hpow : ∀ i : ℕ, ((2 : ℝ) ^ i)⁻¹ = (1 / 2 : ℝ) ^ i := by
    intro i; rw [one_div, inv_pow]
  have ha_le : ∀ i : ℕ, a i ≤ (1 / 2 : ℝ) ^ i := by
    intro i
    have h1 : (1 : ℝ) / g ≤ 1 := by
      rw [one_div]; exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hg1)
    calc a i = (1 / g) * ((2 : ℝ) ^ i)⁻¹ := by dsimp [a]; rw [div_eq_mul_inv]
      _ = (1 / g) * (1 / 2 : ℝ) ^ i := by rw [hpow]
      _ ≤ 1 * (1 / 2 : ℝ) ^ i := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 / 2 : ℝ) ^ i := one_mul _
  have hsum_a : (∑ i ∈ Finset.range J, a i) ≤ 2 := by
    calc (∑ i ∈ Finset.range J, a i) ≤ ∑ i ∈ Finset.range J, (1 / 2 : ℝ) ^ i := by
          exact Finset.sum_le_sum (fun i _ => ha_le i)
      _ ≤ 2 := sum_geometric_two_le J
  have hJle : (J : ℝ) ≤ 4 * x := by
    have hc : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    dsimp [J]; push_cast; nlinarith
  have hga : ∀ i : ℕ, g * a i = (1 / 2 : ℝ) ^ i := by
    intro i
    dsimp [a]
    field_simp [ne_of_gt hgpos]
    rw [one_div, inv_pow]
    norm_num
  have hga_sum : (∑ i ∈ Finset.range J, g * a i) ≤ 2 := by
    calc (∑ i ∈ Finset.range J, g * a i) = ∑ i ∈ Finset.range J, (1 / 2 : ℝ) ^ i := by
          exact Finset.sum_congr rfl (fun i _ => hga i)
      _ ≤ 2 := sum_geometric_two_le J
  have hsqrt : ∀ i : ℕ, g * Real.sqrt (a i * x) ≤ x * ((Real.sqrt 2)⁻¹) ^ i := by
    intro i
    have hax : a i * x = y / (2 : ℝ) ^ i := by
      dsimp [a, g]
      field_simp [show x ≠ 0 by linarith]
    have hsyt : 0 ≤ y := by linarith
    have hsq : Real.sqrt (y / (2 : ℝ) ^ i) = Real.sqrt y / (Real.sqrt 2) ^ i := by
      rw [Real.sqrt_div hsyt, sqrt_two_pow i]
    have hsqrtle : Real.sqrt y ≤ y := by
      have hy2 : y ≤ y ^ 2 := by nlinarith
      calc Real.sqrt y ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt hy2
        _ = y := by rw [Real.sqrt_sq hsyt]
    have hcoef : (x / y) * Real.sqrt y ≤ x := by
      have h := mul_le_mul_of_nonneg_left hsqrtle (by positivity : 0 ≤ x / y)
      have heq : x / y * y = x := by field_simp [show y ≠ 0 by linarith]
      nlinarith
    calc g * Real.sqrt (a i * x) = g * Real.sqrt (y / (2 : ℝ) ^ i) := by rw [hax]
      _ = (x / y) * (Real.sqrt y / (Real.sqrt 2) ^ i) := by rw [hsq]
      _ = ((x / y) * Real.sqrt y) / (Real.sqrt 2) ^ i := by ring
      _ ≤ x / (Real.sqrt 2) ^ i := div_le_div_of_nonneg_right hcoef (by positivity)
      _ = x * ((Real.sqrt 2)⁻¹) ^ i := by rw [div_eq_mul_inv, inv_pow]
  have h1 : (∑ i ∈ Finset.range J, D * (1 + a i * x)) ≤ 6 * D * x := by
    have hsplit : (∑ i ∈ Finset.range J, D * (1 + a i * x)) =
        D * ((J : ℝ) + x * (∑ i ∈ Finset.range J, a i)) := by
      have hcongr : (∑ i ∈ Finset.range J, D * (1 + a i * x)) =
          ∑ i ∈ Finset.range J, (D + (D * x) * a i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring
    rw [hsplit]
    have hx0 : 0 ≤ x := by linarith
    have := mul_le_mul_of_nonneg_left hsum_a (by positivity : 0 ≤ D * x)
    nlinarith [hJle, hsum_a, hD, hx0]
  have h2 : (∑ i ∈ Finset.range J, 3 * D ^ 2 * (g * a i * x)) ≤ 6 * D ^ 2 * x := by
    have hsum : (∑ i ∈ Finset.range J, g * a i * x) ≤ 2 * x := by
      have hrewrite : (∑ i ∈ Finset.range J, g * a i * x) = x * (∑ i ∈ Finset.range J, g * a i) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      rw [hrewrite]
      have := mul_le_mul_of_nonneg_left hga_sum (by linarith : 0 ≤ x)
      nlinarith
    calc (∑ i ∈ Finset.range J, 3 * D ^ 2 * (g * a i * x)) =
          3 * D ^ 2 * (∑ i ∈ Finset.range J, g * a i * x) := by rw [Finset.mul_sum]
      _ ≤ 3 * D ^ 2 * (2 * x) := by nlinarith [sq_nonneg D, hD]
      _ = 6 * D ^ 2 * x := by ring
  have h3 : (∑ i ∈ Finset.range J, 3 * D ^ 2 * (g * Real.sqrt (a i * x))) ≤ 12 * D ^ 2 * x := by
    have hsum : (∑ i ∈ Finset.range J, g * Real.sqrt (a i * x)) ≤ 4 * x := by
      calc (∑ i ∈ Finset.range J, g * Real.sqrt (a i * x)) ≤ ∑ i ∈ Finset.range J, x * ((Real.sqrt 2)⁻¹) ^ i := by
            exact Finset.sum_le_sum (fun i _ => hsqrt i)
        _ = x * (∑ i ∈ Finset.range J, ((Real.sqrt 2)⁻¹) ^ i) := by rw [Finset.mul_sum]
        _ ≤ x * 4 := mul_le_mul_of_nonneg_left (sum_inv_sqrt_two_pow_le_four J) (by linarith)
        _ = 4 * x := by ring
    calc (∑ i ∈ Finset.range J, 3 * D ^ 2 * (g * Real.sqrt (a i * x))) =
          3 * D ^ 2 * (∑ i ∈ Finset.range J, g * Real.sqrt (a i * x)) := by rw [Finset.mul_sum]
      _ ≤ 3 * D ^ 2 * (4 * x) := by nlinarith [sq_nonneg D, hD]
      _ = 12 * D ^ 2 * x := by ring
  have h4 : (∑ i ∈ Finset.range J, 3 * D * (g * a i)) ≤ 6 * D := by
    calc (∑ i ∈ Finset.range J, 3 * D * (g * a i)) = 3 * D * (∑ i ∈ Finset.range J, g * a i) := by rw [Finset.mul_sum]
      _ ≤ 3 * D * 2 := by nlinarith [hga_sum, hD]
      _ = 6 * D := by ring
  have hband_eq : ∀ i : ℕ, bandBound D x y (a i) =
      D * (1 + a i * x) + 3 * D ^ 2 * (g * a i * x) +
        3 * D ^ 2 * (g * Real.sqrt (a i * x)) + 3 * D * (g * a i) := by
    intro i; dsimp [bandBound, g]; ring
  have htot : (∑ i ∈ Finset.range J, bandBound D x y (a i)) =
      (∑ i ∈ Finset.range J, D * (1 + a i * x)) +
        (∑ i ∈ Finset.range J, 3 * D ^ 2 * (g * a i * x)) +
        (∑ i ∈ Finset.range J, 3 * D ^ 2 * (g * Real.sqrt (a i * x))) +
        (∑ i ∈ Finset.range J, 3 * D * (g * a i)) := by
    simp only [hband_eq, Finset.sum_add_distrib]
  change (∑ i ∈ Finset.range J, bandBound D x y (a i)) ≤ 100 * (D + 1) ^ 2 * x
  rw [htot]
  have h4' : 6 * D ≤ 6 * D * x := by nlinarith [hD, hx]
  have hc : 12 * D + 18 * D ^ 2 ≤ 100 * (D + 1) ^ 2 := by nlinarith [sq_nonneg (D - 1), hD]
  have hcoef : 6 * D * x + 6 * D ^ 2 * x + 12 * D ^ 2 * x + 6 * D ≤
      100 * (D + 1) ^ 2 * x := by nlinarith [hD, hx, sq_nonneg D]
  linarith [h1, h2, h3, h4, h4', hcoef]

lemma light_mass_le {D x y : ℝ} (hD : 0 < D) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hg : 1 ≤ x / y) (hi : P312.IntervalEstimate D x) {s : Multiset ℕ}
    (hB : P312.Bad x s) (hSt : P312.Stable x s)
    (hprime : ∀ p ∈ s, p.Prime) (hpexp : ∀ p ∈ s, Real.exp y ≤ (p : ℝ))
    (hplt : ∀ p ∈ s, (p : ℝ) < Real.exp x)
    (hw : ∀ p ∈ s, weight s p ≤ 1 / (x / y)) :
    P312.mass s ≤ 100 * (D + 1) ^ 2 * x := by
  let g : ℝ := x / y
  let J : ℕ := 2 * Nat.ceil x
  have hgpos : 0 < g := by dsimp [g]; positivity
  have hg1 : 1 ≤ g := hg
  have hβ0 : 0 < (1 : ℝ) / g := by positivity
  have hβ1 : (1 : ℝ) / g ≤ 1 := by
    rw [one_div]; exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hg1)
  have hJeq : J = 2 * Nat.ceil x := rfl
  have hexp4 : Real.exp x ≤ 4 ^ Nat.ceil x := by
    have hle : Real.exp x ≤ Real.exp (Nat.ceil x : ℝ) := Real.exp_le_exp.mpr (Nat.le_ceil x)
    have hpow : Real.exp (Nat.ceil x : ℝ) = (Real.exp 1) ^ Nat.ceil x := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hpowle : (Real.exp 1) ^ Nat.ceil x ≤ 4 ^ Nat.ceil x := by
      apply pow_le_pow_left₀ (Real.exp_pos 1).le
      linarith [Real.exp_one_lt_three]
    linarith
  have hpowJ : (2 : ℝ) ^ J = 4 ^ Nat.ceil x := by
    dsimp [J]
    rw [show 2 * Nat.ceil x = 2 * Nat.ceil x from rfl, pow_mul]
    norm_num
  have hsmall : ((1 : ℝ) / g) / (2 : ℝ) ^ J ≤ Real.exp (-x) := by
    have h1 : ((1 : ℝ) / g) / (2 : ℝ) ^ J ≤ 1 / (2 : ℝ) ^ J := by
      exact div_le_div_of_nonneg_right hβ1 (by positivity)
    have h2 : 1 / (2 : ℝ) ^ J ≤ 1 / Real.exp x := by
      rw [hpowJ]
      exact one_div_le_one_div_of_le (Real.exp_pos x) hexp4
    have h3 : 1 / Real.exp x = Real.exp (-x) := by rw [Real.exp_neg, one_div]
    linarith
  have hL := light_mass_aux hD hx (by linarith) hi J (1 / g) s hβ0 hβ1 hB hSt
    (fun p hp => ⟨hprime p hp, hpexp p hp, hplt p hp⟩) (by simpa [g] using hw) hsmall
  have hS := sum_bandBound_light_le hD hx hy (by simpa [g] using hg)
  calc P312.mass s ≤ ∑ i ∈ Finset.range J, bandBound D x y ((1 / g) / (2 : ℝ) ^ i) := hL
    _ ≤ 100 * (D + 1) ^ 2 * x := hS

end
end P312II
