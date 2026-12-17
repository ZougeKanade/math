module
public import P312II.SampleFourierIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Elementary near-zero lower bounds for the sampling products. -/

@[expose] public section
open scoped BigOperators Classical
open MeasureTheory
namespace P312II
noncomputable section
set_option maxHeartbeats 800000

lemma one_sub_mul_le_pow {a : ℝ} {n : ℕ} (ha0 : 0 ≤ a) (_ha1 : a ≤ 1) :
    1 - (n : ℝ) * (1 - a) ≤ a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hmul := mul_le_mul_of_nonneg_left ih ha0
      have hmul' : a * (1 - (n : ℝ) * (1 - a)) ≤ a ^ n * a := by
        simpa [pow_succ, mul_comm] using hmul
      have hnonneg : 0 ≤ (n : ℝ) * (1 - a) ^ 2 :=
        mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
      have hdiff : a * (1 - (n : ℝ) * (1 - a)) - (1 - ((n : ℝ) + 1) * (1 - a)) =
          (n : ℝ) * (1 - a) ^ 2 := by ring
      rw [pow_succ, hcast]
      nlinarith [hmul', hnonneg, hdiff]

lemma one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    1 - (∑ i ∈ s, (1 - f i)) ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have ha0 : 0 ≤ f a := h0 a (by simp)
      have ha1 : f a ≤ 1 := h1 a (by simp)
      have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      have hs1 : ∀ i ∈ s, f i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
      have hi := ih hs0 hs1
      have hsum0 : 0 ≤ ∑ i ∈ s, (1 - f i) := by
        exact Finset.sum_nonneg (fun i hi => by linarith [hs1 i hi])
      have hmul := mul_le_mul_of_nonneg_left hi (show 0 ≤ 1 - (1 - f a) by linarith [ha1])
      have hnonneg : 0 ≤ (1 - f a) * ∑ i ∈ s, (1 - f i) := by positivity
      nlinarith [hmul, hnonneg]

lemma norm_sq_osc_ge_one_sub_sq (h : ℕ) (x : ℝ) :
    1 - (2 * Real.pi * x * (h : ℝ)) ^ 2 / 2 ≤ Complex.normSq (osc h x) := by
  let n : ℕ := h + 1
  let θ : ℝ := 2 * Real.pi * x
  have hsq : ∀ j k : Fin n, (θ * ((j : ℝ) - (k : ℝ))) ^ 2 ≤ (θ * (h : ℝ)) ^ 2 := by
    intro j k
    have hj : (j : ℝ) ≤ (h : ℝ) := by
      exact_mod_cast Nat.le_of_lt_succ (by simpa [n] using j.isLt)
    have hk : (k : ℝ) ≤ (h : ℝ) := by
      exact_mod_cast Nat.le_of_lt_succ (by simpa [n] using k.isLt)
    have habs : |(j : ℝ) - (k : ℝ)| ≤ (h : ℝ) := by
      rw [abs_le]
      constructor <;> linarith [hj, hk, (show (0 : ℝ) ≤ (j : ℝ) from Nat.cast_nonneg j.val), (show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k.val)]
    have hh : 0 ≤ (h : ℝ) := Nat.cast_nonneg h
    have hpow : |(j : ℝ) - (k : ℝ)| ^ 2 ≤ (h : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg ((j : ℝ) - (k : ℝ))) habs 2
      simpa [sq_abs, abs_of_nonneg hh] using h1
    have h2 := mul_le_mul_of_nonneg_left hpow (sq_nonneg θ)
    have hgoal : (θ * ((j : ℝ) - (k : ℝ))) ^ 2 =
        θ ^ 2 * |(j : ℝ) - (k : ℝ)| ^ 2 := by rw [mul_pow, sq_abs]
    rw [hgoal]
    have hright : θ ^ 2 * (h : ℝ) ^ 2 = (θ * (h : ℝ)) ^ 2 := by ring
    rw [← hright]
    exact h2
  have hcos : ∀ j k : Fin n, 1 - (θ * ((j : ℝ) - (k : ℝ))) ^ 2 / 2 ≤
      Real.cos (2 * Real.pi * x * ((j : ℝ) - (k : ℝ))) := by
    intro j k
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ * ((j : ℝ) - (k : ℝ)))
    simpa [θ, mul_assoc] using h1
  let S : ℝ := ∑ j : Fin n, ∑ k : Fin n,
    Real.cos (2 * Real.pi * x * ((j : ℝ) - (k : ℝ)))
  let D : ℝ := ∑ j : Fin n, ∑ k : Fin n, ((j : ℝ) - (k : ℝ)) ^ 2
  have hsum1 : (∑ j : Fin n, ∑ k : Fin n, (1 : ℝ)) = (n : ℝ) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hlin : (∑ j : Fin n, ∑ k : Fin n,
      (1 - (θ * ((j : ℝ) - (k : ℝ))) ^ 2 / 2)) =
      (n : ℝ) ^ 2 - (θ ^ 2 / 2) * D := by
    have hterm : ∀ j k : Fin n,
        (1 - (θ * ((j : ℝ) - (k : ℝ))) ^ 2 / 2) =
          1 - (θ ^ 2 / 2) * ((j : ℝ) - (k : ℝ)) ^ 2 := by
      intro j k
      ring
    simp_rw [hterm]
    have hinner : ∀ j : Fin n,
        (∑ k : Fin n, (1 - (θ ^ 2 / 2) * ((j : ℝ) - (k : ℝ)) ^ 2)) =
          (n : ℝ) - (θ ^ 2 / 2) * (∑ k : Fin n, ((j : ℝ) - (k : ℝ)) ^ 2) := by
      intro j
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← Finset.mul_sum]
      ring
    simp_rw [hinner]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← Finset.mul_sum]
    change (n : ℝ) * (n : ℝ) - (θ ^ 2 / 2) * D =
      (n : ℝ) ^ 2 - (θ ^ 2 / 2) * D
    ring
  have hstep : (∑ j : Fin n, ∑ k : Fin n,
      (1 - (θ * ((j : ℝ) - (k : ℝ))) ^ 2 / 2)) ≤ S := by
    exact Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => hcos j k))
  have hDle : D ≤ (n : ℝ) ^ 2 * (h : ℝ) ^ 2 := by
    calc
      D ≤ ∑ j : Fin n, ∑ k : Fin n, (h : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        apply Finset.sum_le_sum
        intro k hk
        have hjR : (j : ℝ) ≤ (h : ℝ) := by
          exact_mod_cast Nat.le_of_lt_succ (by simpa [n] using j.isLt)
        have hkR : (k : ℝ) ≤ (h : ℝ) := by
          exact_mod_cast Nat.le_of_lt_succ (by simpa [n] using k.isLt)
        have habs : |(j : ℝ) - (k : ℝ)| ≤ (h : ℝ) := by
          rw [abs_le]
          constructor <;> linarith [hjR, hkR, (show (0 : ℝ) ≤ (j : ℝ) from Nat.cast_nonneg j.val), (show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k.val)]
        have hhR : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
        have hp := pow_le_pow_left₀ (abs_nonneg ((j : ℝ) - (k : ℝ))) habs 2
        simpa [sq_abs, abs_of_nonneg hhR] using hp
      _ = (n : ℝ) ^ 2 * (h : ℝ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hSge : (n : ℝ) ^ 2 * (1 - (θ * (h : ℝ)) ^ 2 / 2) ≤ S := by
    have hmul : (θ ^ 2 / 2) * D ≤ (θ ^ 2 / 2) * ((n : ℝ) ^ 2 * (h : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hDle (by positivity)
    nlinarith [hlin, hstep, hmul]
  rw [norm_sq_osc_eq_average]
  have hnpos : 0 < (n : ℝ) ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hSge (show (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 by positivity)
  have hcalc : (1 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 * (1 - (θ * (h : ℝ)) ^ 2 / 2)) =
      1 - (θ * (h : ℝ)) ^ 2 / 2 := by
    have hnz : (n : ℝ) ≠ 0 := by positivity
    field_simp [hnz]
  rw [hcalc] at hmul
  simpa [n, θ, S, mul_assoc] using hmul

end
end P312II
