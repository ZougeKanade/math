module

public import P312II.MainGrowth

/-! Numerical lemmas and parameter estimates for the main tail theorems. -/

@[expose] public section
open scoped BigOperators
namespace P312II
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false

lemma exp_neg32_le : Real.exp (-32 : ℝ) ≤ 1 / 1000 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_two
  have hp : (2 : ℝ) ^ 32 ≤ (Real.exp 1) ^ 32 := pow_le_pow_left₀ (by norm_num) h2 32
  have heq : (Real.exp 1) ^ 32 = Real.exp 32 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have hbig : (1000 : ℝ) ≤ Real.exp 32 := by
    have hp' : (2 : ℝ) ^ 32 ≤ Real.exp 32 := by rwa [heq] at hp
    norm_num at hp' ⊢
    linarith
  rw [Real.exp_neg]
  simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1000) hbig

lemma exp_neg_eight_mul_le {k : ℕ} (hk : 4 ≤ k) :
    Real.exp (-(8 : ℝ) * (k : ℝ)) ≤ 1 / 1000 := by
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hle : Real.exp (-(8 : ℝ) * (k : ℝ)) ≤ Real.exp (-32 : ℝ) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  exact hle.trans exp_neg32_le

lemma iterDeg_ge_pow {x : ℝ} (hL : 1 ≤ L x) (i : ℕ) :
    (L x) ^ i ≤ (iterDeg x i : ℝ) := by
  induction i with
  | zero => simp
  | succ i ih =>
      have hLpos : 0 < L x := by linarith
      have hstep : (L x) * (iterDeg x i : ℝ) ≤ (iterDeg x (i + 1) : ℝ) := by
        have hceil : 10000 * L x * (iterDeg x i : ℝ) ≤ (iterDeg x (i + 1) : ℝ) := by
          rw [iterDeg_succ]
          exact Nat.le_ceil _
        have hdpos : 0 ≤ (iterDeg x i : ℝ) := by positivity
        nlinarith
      rw [pow_succ]
      calc (L x) ^ i * L x ≤ (iterDeg x i : ℝ) * L x := by
              exact mul_le_mul_of_nonneg_right ih hLpos.le
        _ = L x * (iterDeg x i : ℝ) := by ring
        _ ≤ (iterDeg x (i + 1) : ℝ) := hstep

lemma ell_le_four_root4 {x : ℝ} (hL : 1 ≤ L x) :
    ell x ≤ 4 * Real.sqrt (Real.sqrt (L x)) := by
  let t : ℝ := Real.sqrt (Real.sqrt (L x))
  have hLpos : 0 < L x := by linarith
  have htpos : 0 < t := by
    dsimp [t]
    positivity
  have hlogt : Real.log t = ell x / 4 := by
    dsimp [t, ell]
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hLpos.le]
    ring
  have hle := Real.log_le_self htpos.le
  rw [hlogt] at hle
  dsimp [t] at hle ⊢
  linarith


lemma root4_ge_200 {x : ℝ} (hbig : (200 : ℝ) ^ 4 ≤ L x) :
    200 ≤ Real.sqrt (Real.sqrt (L x)) := by
  let t : ℝ := Real.sqrt (Real.sqrt (L x))
  have hL0 : 0 ≤ L x := le_trans (pow_nonneg (by norm_num : (0 : ℝ) ≤ 200) 4) hbig
  have h1 : t ^ 2 = Real.sqrt (L x) := Real.sq_sqrt (Real.sqrt_nonneg (L x))
  have h2 : (Real.sqrt (L x)) ^ 2 = L x := Real.sq_sqrt hL0
  have ht4 : t ^ 4 = L x := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (L x)) ^ 2 := by rw [h1]
      _ = L x := h2
  have htpos : 0 < t := by
    have : 0 < L x := by nlinarith [hbig]
    dsimp [t]
    positivity
  by_contra hnot
  have htlt : t < 200 := lt_of_not_ge hnot
  have hpow : t ^ 4 < (200 : ℝ) ^ 4 := pow_lt_pow_left₀ htlt htpos.le (by norm_num : (4 : ℕ) ≠ 0)
  rw [ht4] at hpow
  linarith

lemma growth_floor_data {x : ℝ} (hLbig : (200 : ℝ) ^ 4 ≤ L x) :
    let t : ℝ := Real.sqrt (Real.sqrt (L x))
    let q : ℝ := B x / (ell x + 20)
    let k : ℕ := Nat.floor q
    200 ≤ t ∧ t ^ 4 = L x ∧ 8 * t ≤ q ∧ ell x ≤ (k : ℝ) ∧ 4 ≤ k ∧
      L x ≤ Real.exp (k : ℝ) := by
  intro t q k
  have ht200 : 200 ≤ t := root4_ge_200 hLbig
  have ht4 : t ^ 4 = L x := by
    have hL0 : 0 ≤ L x := le_trans (pow_nonneg (by norm_num : (0 : ℝ) ≤ 200) 4) hLbig
    have h1 : t ^ 2 = Real.sqrt (L x) := Real.sq_sqrt (Real.sqrt_nonneg (L x))
    have h2 : (Real.sqrt (L x)) ^ 2 = L x := Real.sq_sqrt hL0
    dsimp [t]
    calc (Real.sqrt (Real.sqrt (L x))) ^ 4 = ((Real.sqrt (Real.sqrt (L x))) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (L x)) ^ 2 := by rw [h1]
      _ = L x := h2
  have hLpos : 0 < L x := by nlinarith [hLbig]
  have htpos : 0 < t := by linarith
  have hell_le := ell_le_four_root4 (by linarith : (1 : ℝ) ≤ L x)
  have hSnonneg : 0 ≤ ell x := by
    dsimp [ell]
    exact Real.log_nonneg (by linarith)
  have hSpos : 0 < ell x + 20 := by linarith
  have hSle : ell x + 20 ≤ t ^ 2 / 32 := by
    have h1 : ell x + 20 ≤ 4 * t + 20 := by linarith
    have h2 : 4 * t + 20 ≤ t ^ 2 / 32 := by
      have hm : 200 * t ≤ t * t := mul_le_mul_of_nonneg_right ht200 htpos.le
      nlinarith [hm, ht200]
    linarith
  have hB_sq : (B x) ^ 2 = 2 * L x * (ell x + 20) := by
    dsimp [B]
    rw [Real.sq_sqrt (by nlinarith)]
  have hq_sq : q ^ 2 = 2 * L x / (ell x + 20) := by
    dsimp [q]
    rw [div_pow, hB_sq]
    field_simp [hSpos.ne']
  have hsq_ge : (8 * t) ^ 2 ≤ q ^ 2 := by
    rw [hq_sq, le_div_iff₀ hSpos]
    have hm := mul_le_mul_of_nonneg_left hSle (show (0 : ℝ) ≤ 64 * t ^ 2 by positivity)
    have hrew : (8 * t) ^ 2 = 64 * t ^ 2 := by ring
    rw [hrew]
    calc 64 * t ^ 2 * (ell x + 20) ≤ 64 * t ^ 2 * (t ^ 2 / 32) := hm
      _ = 2 * t ^ 4 := by ring
      _ = 2 * L x := by rw [ht4]
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    exact div_nonneg (Real.sqrt_nonneg _) hSpos.le
  have hq8 : 8 * t ≤ q := by
    by_contra hnot
    have hqlt : q < 8 * t := lt_of_not_ge hnot
    have hneg : q - 8 * t < 0 := by linarith
    have hsumpos : 0 < q + 8 * t := by linarith
    have hprodneg : (q - 8 * t) * (q + 8 * t) < 0 := mul_neg_of_neg_of_pos hneg hsumpos
    have hdiff : q ^ 2 - (8 * t) ^ 2 = (q - 8 * t) * (q + 8 * t) := by ring
    nlinarith
  have hfloor_lt : q < (k : ℝ) + 1 := by
    dsimp [k]
    exact Nat.lt_floor_add_one q
  have hk4t : 4 * t < (k : ℝ) := by linarith
  have hell_k : ell x ≤ (k : ℝ) := by linarith
  have hk4 : 4 ≤ k := by
    have h800 : (800 : ℝ) ≤ (k : ℝ) := by linarith
    have : 800 ≤ k := by exact_mod_cast h800
    omega
  have hLexp : L x ≤ Real.exp (k : ℝ) := by
    have he : Real.exp (ell x) = L x := Real.exp_log hLpos
    rw [← he]
    exact Real.exp_le_exp.mpr hell_k
  exact ⟨ht200, ht4, hq8, hell_k, hk4, hLexp⟩


def tailRatio (x y : ℝ) (k i : ℕ) : ℝ :=
  y / ((iterDeg x i : ℝ) * (L x) ^ 3 * (2 : ℝ) ^ (2 * k))

def tailM (x y : ℝ) (k i : ℕ) : ℝ :=
  ∏ j ∈ Finset.range i, tailRatio x y k j

lemma tailM_zero (x y : ℝ) (k : ℕ) : tailM x y k 0 = 1 := by
  simp [tailM]

lemma tailM_succ (x y : ℝ) (k i : ℕ) :
    tailM x y k (i + 1) = tailM x y k i * tailRatio x y k i := by
  simp [tailM, Finset.prod_range_succ]

lemma tailRatio_pos {x y : ℝ} {k i : ℕ} (hy : 0 < y) (hL : 0 < L x) :
    0 < tailRatio x y k i := by
  have hd : (0 : ℝ) < (iterDeg x i : ℝ) := by
    exact_mod_cast iterDeg_pos hL i
  dsimp [tailRatio]
  positivity

lemma tailM_pos {x y : ℝ} {k i : ℕ} (hy : 0 < y) (hL : 0 < L x) :
    0 < tailM x y k i := by
  classical
  dsimp [tailM]
  exact Finset.prod_pos (fun j _ => tailRatio_pos hy hL)

lemma log_tailRatio {x y : ℝ} {k i : ℕ} (hy : 0 < y) (hL : 0 < L x) :
    Real.log (tailRatio x y k i) =
      Real.log y - Real.log (iterDeg x i : ℝ) - 3 * ell x -
        (2 : ℝ) * (k : ℝ) * Real.log 2 := by
  have hd : (0 : ℝ) < (iterDeg x i : ℝ) := by exact_mod_cast iterDeg_pos hL i
  have hD : 0 < (iterDeg x i : ℝ) * (L x) ^ 3 * (2 : ℝ) ^ (2 * k) := by positivity
  dsimp [tailRatio]
  rw [Real.log_div hy.ne' hD.ne']
  have h1 : 0 < (iterDeg x i : ℝ) * (L x) ^ 3 := by positivity
  have h2 : 0 < (2 : ℝ) ^ (2 * k) := by positivity
  rw [Real.log_mul h1.ne' h2.ne']
  have h3 : (0 : ℝ) < (L x) ^ 3 := by positivity
  rw [Real.log_mul hd.ne' h3.ne']
  rw [Real.log_pow, Real.log_pow]
  norm_num [ell]
  ring

lemma log_tailM {x y : ℝ} {k : ℕ} (hy : 0 < y) (hL : 0 < L x) (i : ℕ) :
    Real.log (tailM x y k i) =
      ∑ j ∈ Finset.range i, (Real.log y - Real.log (iterDeg x j : ℝ) -
        3 * ell x - (2 : ℝ) * (k : ℝ) * Real.log 2) := by
  induction i with
  | zero => simp [tailM]
  | succ i ih =>
      rw [tailM_succ, Real.log_mul (tailM_pos hy hL).ne' (tailRatio_pos hy hL).ne', ih]
      rw [Finset.sum_range_succ, log_tailRatio hy hL]

lemma sum_range_cast_le_half_sq (k : ℕ) :
    (∑ j ∈ Finset.range k, (j : ℝ)) ≤ (k : ℝ) ^ 2 / 2 := by
  induction k with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      push_cast
      nlinarith


lemma log_twelve_le_three : Real.log 12 ≤ 3 := by
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 12) (by norm_num : (12 : ℝ) ≤ 2 ^ 4)
  rw [Real.log_pow] at h
  have h2 := log_two_bounds.1
  norm_num at h ⊢
  nlinarith

lemma log_tailM_gt_of_large {x : ℝ}
    (hbig : (200 : ℝ) ^ 4 ≤ L x) (hL1000 : 1000 ≤ L x) :
    L x + Real.log 12 <
      Real.log (tailM x (Y x) (Nat.floor (B x / (ell x + 20)))
        (Nat.floor (B x / (ell x + 20)))) := by
  let q : ℝ := B x / (ell x + 20)
  let k : ℕ := Nat.floor q
  change L x + Real.log 12 < Real.log (tailM x (Y x) k k)
  have hgrowth := growth_floor_data (x := x) hbig
  dsimp only at hgrowth
  obtain ⟨ht200, ht4, hq8, hellk, hk4, hLexp⟩ := hgrowth
  let t : ℝ := Real.sqrt (Real.sqrt (L x))
  have ht200' : 200 ≤ t := by simpa [t] using ht200
  have hq8' : 8 * t ≤ q := by simpa [q] using hq8
  have hellk' : ell x ≤ (k : ℝ) := by simpa [k] using hellk
  have hk4' : 4 ≤ k := by simpa [k] using hk4
  have hLexp' : L x ≤ Real.exp (k : ℝ) := by simpa [k] using hLexp
  have hLpos : 0 < L x := by linarith
  have hL1 : 1 ≤ L x := by linarith
  have hell1 : (1 : ℝ) ≤ ell x := by
    have hle : Real.exp 1 ≤ L x := le_trans Real.exp_one_lt_three.le (by linarith)
    have h := Real.log_le_log (Real.exp_pos 1) hle
    simpa [ell] using h
  have hSpos : 0 < ell x + 20 := by linarith
  have hqeq : B x = (ell x + 20) * q := by
    dsimp [q]
    field_simp [hSpos.ne']
  have hrad : 0 ≤ 2 * L x * (ell x + 20) := by nlinarith
  have hB_sq : (B x) ^ 2 = 2 * L x * (ell x + 20) := by
    dsimp [B]
    rw [Real.sq_sqrt hrad]
  have hq_sq : q ^ 2 = 2 * L x / (ell x + 20) := by
    dsimp [q]
    rw [div_pow, hB_sq]
    field_simp [hSpos.ne']
  have hL_eq : L x = (ell x + 20) * q ^ 2 / 2 := by
    rw [hq_sq]
    field_simp [hSpos.ne']
  have hkq : (k : ℝ) ≤ q := by
    dsimp [k]
    exact Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) hSpos.le)
  have hq_lt : q < (k : ℝ) + 1 := by
    dsimp [k]
    exact Nat.lt_floor_add_one q
  have hsq1 : (q - (k : ℝ)) ^ 2 ≤ 1 := by
    have ha0 : 0 ≤ q - (k : ℝ) := by linarith
    have ha1 : q - (k : ℝ) ≤ 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left ha1 ha0
    nlinarith [hmul, ha1]
  have hkB_eq : (k : ℝ) * B x =
      L x + (ell x + 20) * ((k : ℝ) ^ 2 - (q - (k : ℝ)) ^ 2) / 2 := by
    rw [hqeq, hL_eq]
    ring
  have hkB_ge : L x + (ell x + 20) * ((k : ℝ) ^ 2 - 1) / 2 ≤ (k : ℝ) * B x := by
    rw [hkB_eq]
    nlinarith [hsq1, hSpos]
  have hsumlog : (∑ j ∈ Finset.range k, Real.log (iterDeg x j : ℝ)) ≤
      ((k : ℝ) ^ 2 / 2) * (ell x + 10) := by
    have hterm : (∑ j ∈ Finset.range k, Real.log (iterDeg x j : ℝ)) ≤
        ∑ j ∈ Finset.range k, (j : ℝ) * (ell x + 10) := by
      apply Finset.sum_le_sum
      intro j hj
      exact log_iterDeg_le hL1 j
    calc (∑ j ∈ Finset.range k, Real.log (iterDeg x j : ℝ))
        ≤ ∑ j ∈ Finset.range k, (j : ℝ) * (ell x + 10) := hterm
      _ = (∑ j ∈ Finset.range k, (j : ℝ)) * (ell x + 10) := by rw [Finset.sum_mul]
      _ ≤ ((k : ℝ) ^ 2 / 2) * (ell x + 10) := by
            exact mul_le_mul_of_nonneg_right (sum_range_cast_le_half_sq k) (by linarith)
  have hlogY : Real.log (Y x) = B x := by
    rw [Y, Real.log_exp]
  have hlogM := log_tailM (x := x) (y := Y x) (k := k)
    (by dsimp [Y]; positivity) hLpos k
  rw [hlogY] at hlogM
  have hsum_expand :
      (∑ j ∈ Finset.range k, (B x - Real.log (iterDeg x j : ℝ) -
        3 * ell x - (2 : ℝ) * (k : ℝ) * Real.log 2)) =
        (k : ℝ) * B x - (∑ j ∈ Finset.range k, Real.log (iterDeg x j : ℝ)) -
          (k : ℝ) * (3 * ell x) - (k : ℝ) * ((2 : ℝ) * (k : ℝ) * Real.log 2) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hstep : L x + 5 * (k : ℝ) ^ 2 - (ell x + 20) / 2 -
      3 * (k : ℝ) * ell x - 2 * (k : ℝ) ^ 2 * Real.log 2 ≤
      Real.log (tailM x (Y x) k k) := by
    rw [hlogM, hsum_expand]
    nlinarith [hkB_ge, hsumlog]
  have hqge : (1600 : ℝ) ≤ q := by nlinarith [hq8', ht200']
  have hk800 : 800 ≤ k := by
    have hk1599 : (1599 : ℝ) ≤ (k : ℝ) := by linarith
    have hk1599n : 1599 ≤ k := by exact_mod_cast hk1599
    omega
  have hk800R : (800 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk800
  have hlog2 := log_two_bounds.1
  have hlog12 := log_twelve_le_three
  nlinarith [hstep, hk800R, hellk', hlog2, hlog12, hell1]

end
end P312II
