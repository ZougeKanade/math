module
public import P312II.SampleNearZero
public import P312II.SampleCountBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Lower bound for the sampling Fourier factor near zero. -/
@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option maxHeartbeats 800000

lemma one_sub_pow_le_mul {a : ℝ} {n : ℕ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    1 - a ^ n ≤ (n : ℝ) * (1 - a) := by
  have h : 1 - (n : ℝ) * (1 - a) ≤ a ^ n := one_sub_mul_le_pow (n := n) ha0 ha1
  linarith

lemma one_sub_norm_sq_osc_le (h : ℕ) (s p J T : ℝ) (hp : 0 < p) (hJ : 0 < J) (hT : 0 < T)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 10) (hh : (h : ℝ) ≤ p / (8 * J * T)) :
    1 - Complex.normSq (osc h (s / p)) ≤ Real.pi ^ 2 / (3200 * J ^ 2 * T ^ 2) := by
  have hineq : 1 - Complex.normSq (osc h (s / p)) ≤
      (2 * Real.pi * (s / p) * (h : ℝ)) ^ 2 / 2 := by
    linarith [norm_sq_osc_ge_one_sub_sq h (s / p)]
  have hhdiv : (h : ℝ) / p ≤ 1 / (8 * J * T) := by
    rw [div_le_iff₀ hp]
    calc (h : ℝ) ≤ p / (8 * J * T) := hh
      _ = (1 / (8 * J * T)) * p := by ring
  have hfac_nonneg : 0 ≤ 2 * Real.pi * s * ((h : ℝ) / p) := by positivity
  have hfac_le : 2 * Real.pi * s * ((h : ℝ) / p) ≤ 2 * Real.pi * s * (1 / (8 * J * T)) :=
    mul_le_mul_of_nonneg_left hhdiv (by positivity)
  have hfac_le2 : 2 * Real.pi * s * (1 / (8 * J * T)) ≤
      2 * Real.pi * (1 / 10) * (1 / (8 * J * T)) := by
    have h1 : 0 ≤ 1 / (8 * J * T) := by positivity
    have h2 : 2 * Real.pi * s ≤ 2 * Real.pi * (1 / 10) := by nlinarith [Real.pi_pos]
    exact mul_le_mul_of_nonneg_right h2 h1
  have hfac_le3 := hfac_le.trans hfac_le2
  have hpow := pow_le_pow_left₀ hfac_nonneg hfac_le3 2
  have hpow2 : (2 * Real.pi * s * ((h : ℝ) / p)) ^ 2 / 2 ≤
      (2 * Real.pi * (1 / 10) * (1 / (8 * J * T))) ^ 2 / 2 :=
    div_le_div_of_nonneg_right hpow (by norm_num)
  have heq : 2 * Real.pi * (s / p) * (h : ℝ) = 2 * Real.pi * s * ((h : ℝ) / p) := by
    field_simp [ne_of_gt hp]
  have hconst : (2 * Real.pi * (1 / 10) * (1 / (8 * J * T))) ^ 2 / 2 =
      Real.pi ^ 2 / (3200 * J ^ 2 * T ^ 2) := by
    field_simp [ne_of_gt hJ, ne_of_gt hT]
    ring
  rw [heq] at hineq
  linarith [hineq, hpow2, hconst]

lemma sampleFS_ge_half {P : Finset ℕ} {x : ℝ} {T m : ℕ}
    (hPcard : P.card = T) (hT : 0 < T) (hm : 0 < m)
    (hJ : 0 < sampleJ x) (hp : ∀ p ∈ P, 0 < p)
    (S : Fin m ↪ PCols P) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 10) :
    (3 / 4 : ℝ) ≤ sampleFS P x T m (sampleJ x) S (2 * Real.pi * s) := by
  have harg : ∀ p : PCols P,
      (2 * Real.pi * s) / (2 * Real.pi * (p.val : ℝ)) = s / (p.val : ℝ) := by
    intro p
    have hpne : (p.val : ℝ) ≠ 0 := by exact_mod_cast (hp p.val p.2).ne'
    field_simp [Real.pi_ne_zero, hpne]
  let a : PCols P → ℝ := fun p =>
    Complex.normSq (osc (sampleH0 x T p.val) (s / (p.val : ℝ)))
  let b : Fin m → ℝ := fun i =>
    Complex.normSq (osc (sampleH1 m (S i).val) (s / ((S i).val : ℝ)))
  have ha0 : ∀ p : PCols P, 0 ≤ a p := fun p => Complex.normSq_nonneg _
  have ha1 : ∀ p : PCols P, a p ≤ 1 := fun p => norm_sq_osc_le_one _ _
  have hbaseEq : sampleBase P x T (sampleJ x) (2 * Real.pi * s) =
      ∏ p : PCols P, a p ^ sampleJ x := by
    simp only [sampleBase]
    apply Finset.prod_congr rfl
    intro p _
    rw [harg p]
  have hextraEq : (∏ i : Fin m, sampleExtra m (2 * Real.pi * s) (S i).val) =
      ∏ i : Fin m, b i := by
    apply Finset.prod_congr rfl
    intro i _
    simp only [sampleExtra]
    rw [harg (S i)]
  have hbase_def : ∀ p : PCols P,
      1 - a p ≤ Real.pi ^ 2 / (3200 * (sampleJ x : ℝ) ^ 2 * (T : ℝ) ^ 2) := by
    intro p
    have hpp : 0 < p.val := hp p.val p.2
    have h := one_sub_norm_sq_osc_le (sampleH0 x T p.val) s (p.val : ℝ)
      (sampleJ x : ℝ) (T : ℝ) (by exact_mod_cast hpp) (by exact_mod_cast hJ)
      (by exact_mod_cast hT) hs0 hs1 (sampleH0_le_div x hJ hT hpp)
    simpa [a] using h
  have hsum_base1 : (∑ p : PCols P, (1 - a p ^ sampleJ x)) ≤
      (sampleJ x : ℝ) * (∑ p : PCols P, (1 - a p)) := by
    calc (∑ p : PCols P, (1 - a p ^ sampleJ x))
        ≤ ∑ p : PCols P, (sampleJ x : ℝ) * (1 - a p) := by
          apply Finset.sum_le_sum
          intro p _
          exact one_sub_pow_le_mul (ha0 p) (ha1 p)
      _ = (sampleJ x : ℝ) * (∑ p : PCols P, (1 - a p)) := by rw [Finset.mul_sum]
  have hsum_base2 : (∑ p : PCols P, (1 - a p)) ≤
      (P.card : ℝ) * (Real.pi ^ 2 / (3200 * (sampleJ x : ℝ) ^ 2 * (T : ℝ) ^ 2)) := by
    calc (∑ p : PCols P, (1 - a p))
        ≤ ∑ _p : PCols P, Real.pi ^ 2 / (3200 * (sampleJ x : ℝ) ^ 2 * (T : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro p _
          exact hbase_def p
      _ = (P.card : ℝ) * (Real.pi ^ 2 / (3200 * (sampleJ x : ℝ) ^ 2 * (T : ℝ) ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hsum_base_le : (∑ p : PCols P, (1 - a p ^ sampleJ x)) ≤ Real.pi ^ 2 / 3200 := by
    have hnonneg : (0 : ℝ) ≤ (sampleJ x : ℝ) := by positivity
    have h3 := mul_le_mul_of_nonneg_left hsum_base2 hnonneg
    have hcalc : (sampleJ x : ℝ) * ((P.card : ℝ) *
        (Real.pi ^ 2 / (3200 * (sampleJ x : ℝ) ^ 2 * (T : ℝ) ^ 2))) ≤
        Real.pi ^ 2 / 3200 := by
      rw [show (P.card : ℝ) = (T : ℝ) by exact_mod_cast hPcard]
      have hJ1 : (1 : ℝ) ≤ (sampleJ x : ℝ) := by exact_mod_cast hJ
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have hden : (1 : ℝ) ≤ (sampleJ x : ℝ) * (T : ℝ) := by nlinarith
      have hdenpos : (0 : ℝ) < (sampleJ x : ℝ) * (T : ℝ) := by positivity
      calc (sampleJ x : ℝ) * ((T : ℝ) *
            (Real.pi ^ 2 / (3200 * (sampleJ x : ℝ) ^ 2 * (T : ℝ) ^ 2)))
          = Real.pi ^ 2 / (3200 * ((sampleJ x : ℝ) * (T : ℝ))) := by
            field_simp [ne_of_gt hJ, ne_of_gt hT]
        _ ≤ Real.pi ^ 2 / 3200 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith [hden])
    linarith [hsum_base1, h3, hcalc]
  have hprod_base : 1 - Real.pi ^ 2 / 3200 ≤
      ∏ p : PCols P, a p ^ sampleJ x := by
    have h := one_sub_sum_le_prod (Finset.univ : Finset (PCols P))
      (fun p => a p ^ sampleJ x)
      (fun p _ => pow_nonneg (ha0 p) _)
      (fun p _ => pow_le_one₀ (ha0 p) (ha1 p))
    have h' : 1 - (∑ i : PCols P, (1 - a i ^ sampleJ x)) ≤
        ∏ i : PCols P, a i ^ sampleJ x := h
    linarith [h', hsum_base_le]
  -- extra factors
  have hb0 : ∀ i : Fin m, 0 ≤ b i := fun i => Complex.normSq_nonneg _
  have hb1 : ∀ i : Fin m, b i ≤ 1 := fun i => norm_sq_osc_le_one _ _
  have hdef_extra : ∀ i : Fin m, 1 - b i ≤ Real.pi ^ 2 / (3200 * (m : ℝ) ^ 2) := by
    intro i
    have hpm : 0 < (S i).val := hp (S i).val (S i).2
    have h := one_sub_norm_sq_osc_le (sampleH1 m (S i).val) s ((S i).val : ℝ)
      1 (m : ℝ) (by exact_mod_cast hpm) (by norm_num) (by exact_mod_cast hm) hs0 hs1
      (by simpa using sampleH1_le_div hm hpm)
    simpa [b] using h
  have hsum_extra : (∑ i : Fin m, (1 - b i)) ≤ Real.pi ^ 2 / 3200 := by
    have h1 : (∑ i : Fin m, (1 - b i)) ≤
        (m : ℝ) * (Real.pi ^ 2 / (3200 * (m : ℝ) ^ 2)) := by
      calc (∑ i : Fin m, (1 - b i))
          ≤ ∑ _i : Fin m, Real.pi ^ 2 / (3200 * (m : ℝ) ^ 2) := by
            apply Finset.sum_le_sum
            intro i _
            exact hdef_extra i
        _ = (m : ℝ) * (Real.pi ^ 2 / (3200 * (m : ℝ) ^ 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hcalc : (m : ℝ) * (Real.pi ^ 2 / (3200 * (m : ℝ) ^ 2)) ≤
        Real.pi ^ 2 / 3200 := by
      have hmne : (m : ℝ) ≠ 0 := by positivity
      calc (m : ℝ) * (Real.pi ^ 2 / (3200 * (m : ℝ) ^ 2))
          = Real.pi ^ 2 / (3200 * (m : ℝ)) := by
            field_simp [hmne]
        _ ≤ Real.pi ^ 2 / 3200 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith [hm1])
    linarith
  have hprod_extra : 1 - Real.pi ^ 2 / 3200 ≤ ∏ i : Fin m, b i := by
    have h := one_sub_sum_le_prod (Finset.univ : Finset (Fin m))
      b (fun i _ => hb0 i) (fun i _ => hb1 i)
    have h' : 1 - (∑ i : Fin m, (1 - b i)) ≤ ∏ i : Fin m, b i := h
    linarith [h', hsum_extra]
  have hbase_nonneg : 0 ≤ ∏ p : PCols P, a p ^ sampleJ x :=
      Finset.prod_nonneg (fun p _ => pow_nonneg (ha0 p) _)
  have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have h13 : (3 / 4 : ℝ) ≤ (1 - Real.pi ^ 2 / 3200) * (1 - Real.pi ^ 2 / 3200) := by
    nlinarith [hpi2, Real.pi_pos]
  have hprod1 : 0 ≤ (1 : ℝ) - Real.pi ^ 2 / 3200 := by
    nlinarith [hpi2, Real.pi_pos]
  have hmul := mul_le_mul hprod_base hprod_extra hprod1 hbase_nonneg
  rw [sampleFS, hbaseEq, hextraEq]
  linarith

end
end P312II
