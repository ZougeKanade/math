import P312III.Asym
import P312III.Lemma22
import P312III.Lemma23

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 4000000

@[expose] public section

namespace P312III

open Filter Finset

noncomputable section

lemma Config.pow_le_prime {x : ℝ} {E : Finset ℕ} (hE : Config x E)
    (hx : 1 < x) (hL1 : 1 ≤ L x) {p : ℕ} (hp : p ∈ E) :
    x ^ (2 - delta) ≤ (p : ℝ) := by
  have hL : 0 < L x := L_pos hx
  have hx0 : 0 < x := by linarith
  have hpowpos : 0 < x ^ (2 - delta) := Real.rpow_pos_of_pos hx0 _
  have hceil1 : x ^ (2 - delta) ≤ (⌈x ^ (2 - delta)⌉₊ : ℝ) := Nat.le_ceil _
  have hNge : x ^ (2 - delta) / L x ≤ (N x : ℝ) := by
    unfold N
    have hceil2 : ((⌈x ^ (2 - delta)⌉₊ : ℝ) / L x) ≤ (⌈((⌈x ^ (2 - delta)⌉₊ : ℝ) / L x)⌉₊ : ℝ) :=
      Nat.le_ceil _
    exact (div_le_div_of_nonneg_right hceil1 hL.le).trans hceil2
  have hmul := mul_le_mul_of_nonneg_right hNge (pow_nonneg hL.le 2)
  have hmul' : (x ^ (2 - delta) / L x) * (L x) ^ 2 = x ^ (2 - delta) * L x := by
    field_simp [hL.ne']
  have hxL : x ^ (2 - delta) ≤ x ^ (2 - delta) * L x := by nlinarith
  have hpge : (N x : ℝ) * (L x) ^ 2 ≤ (p : ℝ) := Config.lower hE p hp
  calc
    x ^ (2 - delta) ≤ x ^ (2 - delta) * L x := hxL
    _ = (x ^ (2 - delta) / L x) * (L x) ^ 2 := hmul'.symm
    _ ≤ (N x : ℝ) * (L x) ^ 2 := by
      simpa [mul_assoc] using hmul
    _ ≤ (p : ℝ) := hpge

/-- Choose fixed parameters `t,v,D,C` satisfying the strict inequalities needed
in the finite-version Lemma 4.1 proof. -/
lemma exists_discrete41_params {a ε : ℝ} (ha0 : 0 ≤ a)
    (ha : a < 1 / 2 - delta) (hε : 0 < ε) :
    ∃ t v D C : ℝ,
      0 < t ∧ t < 1 / 4 ∧ 0 < v ∧ v < 1 / 2 - delta - a ∧
      0 < D ∧ 1 < D * v ∧ 0 < C ∧
      D * (delta + a + 2 * t) < (1 - theta a) + ε / 2 ∧
      D * (delta + a + 2 * t) + (1 - theta a) + ε + 1 < C * t / 2 := by
  let A : ℝ := 1 / 2 - delta - a
  let w : ℝ := 1 - theta a
  have hA : 0 < A := by dsimp [A]; linarith [delta_pos]
  have hδa : 0 < delta + a := by linarith [delta_pos]
  have hwpos : 0 < w := by
    have hw : w = (delta + a) / A := by
      dsimp [w, A]
      unfold theta
      field_simp
      ring
    rw [hw]
    exact div_pos hδa hA
  have hdenpos : 0 < w + ε + 1 := by linarith
  let r : ℝ := min (1 / 2) (ε / (64 * (w + ε + 1)))
  have hrpos : 0 < r := by
    dsimp [r]
    exact lt_min (by norm_num) (div_pos hε (by positivity))
  have hrle_half : r ≤ 1 / 2 := min_le_left _ _
  have hrle : r ≤ ε / (64 * (w + ε + 1)) := min_le_right _ _
  let t : ℝ := min (1 / 8) (ε * A / 64)
  have htpos : 0 < t := by
    dsimp [t]
    exact lt_min (by norm_num) (div_pos (mul_pos hε hA) (by norm_num))
  have htle_eighth : t ≤ 1 / 8 := min_le_left _ _
  have htle : t ≤ ε * A / 64 := min_le_right _ _
  have htlt : t < 1 / 4 := by linarith
  let v : ℝ := A * (1 - r)
  have hrden : 0 < 1 - r := by linarith
  have hvpos : 0 < v := by dsimp [v]; positivity
  have hvlt : v < 1 / 2 - delta - a := by
    have hAeq : 1 / 2 - delta - a = A := rfl
    rw [hAeq]
    dsimp [v]
    nlinarith [mul_pos hA hrpos]
  have hpowbound : 2 * t / A ≤ ε / 32 := by
    have h1 : t * 64 ≤ ε * A := by
      have := mul_le_mul_of_nonneg_right htle (by norm_num : (0 : ℝ) ≤ 64)
      norm_num at this ⊢
      linarith
    rw [div_le_div_iff₀ hA (by norm_num : (0 : ℝ) < 32)]
    nlinarith
  have hwrel : (delta + a) / A = w := by
    dsimp [w, A]
    unfold theta
    field_simp
    ring
  have hratioA : (delta + a + 2 * t) / A ≤ w + ε / 32 := by
    have hsplit : (delta + a + 2 * t) / A = (delta + a) / A + 2 * t / A := by
      field_simp
    rw [hsplit, hwrel]
    linarith
  have hprod_eps : r * (w + ε + 1) ≤ ε / 64 := by
    have h1 := mul_le_mul_of_nonneg_right hrle hdenpos.le
    have h2 : (ε / (64 * (w + ε + 1))) * (w + ε + 1) = ε / 64 := by
      field_simp [ne_of_gt hdenpos]
    linarith
  have hratio1 : (w + ε / 32) / (1 - r) < w + ε / 2 := by
    rw [div_lt_iff₀ hrden]
    have hprod2 : r * (w + ε / 2) ≤ r * (w + ε + 1) := by
      apply mul_le_mul_of_nonneg_left _ hrpos.le
      linarith
    nlinarith [hrpos]
  have hratio : (delta + a + 2 * t) / v < w + ε / 2 := by
    have hv_eq : v = A * (1 - r) := rfl
    have hrewrite : (delta + a + 2 * t) / v =
        ((delta + a + 2 * t) / A) / (1 - r) := by
      rw [hv_eq]
      field_simp [ne_of_gt hA, ne_of_gt hrden]
    rw [hrewrite]
    have hdivmono : ((delta + a + 2 * t) / A) / (1 - r) ≤ (w + ε / 32) / (1 - r) := by
      exact div_le_div_of_nonneg_right hratioA hrden.le
    exact hdivmono.trans_lt hratio1
  let B : ℝ := (w + ε / 2) / (delta + a + 2 * t)
  have hnumpos : 0 < delta + a + 2 * t := by linarith
  have hinv : 1 / v < B := by
    rw [div_lt_iff₀ (by positivity : 0 < v)]
    have hmul := mul_lt_mul_of_pos_right hratio hvpos
    have hleft : ((delta + a + 2 * t) / v) * v = delta + a + 2 * t := by
      field_simp [ne_of_gt hvpos]
    rw [hleft] at hmul
    have hBv : B * v = (w + ε / 2) * v / (delta + a + 2 * t) := by
      dsimp [B]
      field_simp
    rw [hBv]
    exact (lt_div_iff₀ hnumpos).mpr (by simpa using hmul)
  let D : ℝ := (1 / v + B) / 2
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hDgt : 1 / v < D := by dsimp [D]; linarith
  have hDlt : D < B := by dsimp [D]; linarith
  have hDv : 1 < D * v := by
    have := mul_lt_mul_of_pos_right hDgt hvpos
    have h1 : (1 / v) * v = 1 := by field_simp [ne_of_gt hvpos]
    linarith
  have hDexp : D * (delta + a + 2 * t) < (1 - theta a) + ε / 2 := by
    have hwdef : w = 1 - theta a := rfl
    have := mul_lt_mul_of_pos_right hDlt (by linarith : 0 < delta + a + 2 * t)
    have hBmul : B * (delta + a + 2 * t) = w + ε / 2 := by
      dsimp [B]
      field_simp [ne_of_gt hnumpos]
    rw [hBmul] at this
    rw [← hwdef]
    exact this
  let C : ℝ := 2 * (D * (delta + a + 2 * t) + (w + ε) + 2) / t
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  have hCbig : D * (delta + a + 2 * t) + (1 - theta a) + ε + 1 < C * t / 2 := by
    have hCt : C * t / 2 = D * (delta + a + 2 * t) + (w + ε) + 2 := by
      dsimp [C]
      field_simp [ne_of_gt htpos]
    have hwdef : w = 1 - theta a := rfl
    rw [hCt, hwdef]
    linarith
  refine ⟨t, v, D, C, htpos, htlt, hvpos, hvlt, hDpos, hDv, hCpos, ?_, ?_⟩
  · simpa using hDexp
  · simpa using hCbig

lemma h24_R_lower {a v D CH x H : ℝ} {dd MM : ℕ}
    (hx : 1 < x) (hL1 : 1 ≤ L x) (hLlex : L x ≤ x)
    (ha0 : 0 ≤ a) (hCH : 0 < CH) (hD : 0 < D)
    (hHnon : 0 ≤ H) (hHbound : H ≤ CH * x ^ (1 + a) * (L x) ^ 2)
    (hdd_ge : D * x / L x ≤ (dd : ℝ))
    (hdd_le : (dd : ℝ) ≤ D * x / L x + 1)
    (hMM_ge : x ^ v / 2 ≤ (MM : ℝ))
    (hMM_le : (MM : ℝ) ≤ x ^ v) (hMMpos : 0 < MM) :
    let η0 : ℝ := 1 - 2 * delta - 2 * a - 2 * v
    let K0 : ℝ := 8 * (D + 1) * (CH + 1) ^ 2
    x ^ η0 / (K0 * (L x) ^ 3) ≤
      (x ^ (2 - delta)) ^ 2 / (8 * (dd : ℝ) * (MM : ℝ) ^ 2 * (H + 1) ^ 2) := by
  intro η0 K0
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < L x := by linarith
  have hddR : (dd : ℝ) ≤ (D + 1) * x / L x := by
    have hxL : 1 ≤ x / L x := by
      rw [le_div_iff₀ hLpos]
      simpa using hLlex
    have h1 : D * x / L x + 1 ≤ D * x / L x + x / L x := by linarith
    have h2 : D * x / L x + x / L x = (D + 1) * x / L x := by ring
    linarith
  have hH1bound : H + 1 ≤ (CH + 1) * x ^ (1 + a) * (L x) ^ 2 := by
    have hxpow1 : 1 ≤ x ^ (1 + a) := Real.one_le_rpow hx.le (by linarith)
    have hLsq1 : 1 ≤ (L x) ^ 2 := by nlinarith
    have hprod : 1 ≤ x ^ (1 + a) * (L x) ^ 2 := by nlinarith
    nlinarith
  have hH1pos : 0 < H + 1 := by linarith
  have hMM_nonneg : 0 ≤ (MM : ℝ) := Nat.cast_nonneg _
  have hdenle : 8 * (dd : ℝ) * (MM : ℝ) ^ 2 * (H + 1) ^ 2 ≤
      K0 * x ^ (3 + 2 * a + 2 * v) * (L x) ^ 3 := by
    have hstep : 8 * (dd : ℝ) * (MM : ℝ) ^ 2 * (H + 1) ^ 2 ≤
        8 * ((D + 1) * x / L x) * (x ^ v) ^ 2 *
          (((CH + 1) * x ^ (1 + a) * (L x) ^ 2) ^ 2) := by
      have h1 : 8 * (dd : ℝ) * (MM : ℝ) ^ 2 * (H + 1) ^ 2 ≤
          8 * ((D + 1) * x / L x) * (MM : ℝ) ^ 2 * (H + 1) ^ 2 := by
        have ha : 8 * (dd : ℝ) * (MM : ℝ) ^ 2 ≤
            8 * ((D + 1) * x / L x) * (MM : ℝ) ^ 2 := by
          have hM2 : 0 ≤ (MM : ℝ) ^ 2 := sq_nonneg _
          calc
            8 * (dd : ℝ) * (MM : ℝ) ^ 2 = 8 * (dd : ℝ) * (MM : ℝ) ^ 2 := rfl
            _ ≤ 8 * ((D + 1) * x / L x) * (MM : ℝ) ^ 2 := by
                  nlinarith [hddR, hM2, show 0 ≤ 8 * (MM : ℝ) ^ 2 by positivity]
        exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)
      have h2 : 8 * ((D + 1) * x / L x) * (MM : ℝ) ^ 2 * (H + 1) ^ 2 ≤
          8 * ((D + 1) * x / L x) * (x ^ v) ^ 2 * (H + 1) ^ 2 := by
        have hpos1 : 0 ≤ 8 * ((D + 1) * x / L x) := by positivity
        have hM2 : (MM : ℝ) ^ 2 ≤ (x ^ v) ^ 2 :=
          pow_le_pow_left₀ hMM_nonneg hMM_le 2
        have hpos2 : 0 ≤ (H + 1) ^ 2 := sq_nonneg _
        calc
          8 * ((D + 1) * x / L x) * (MM : ℝ) ^ 2 * (H + 1) ^ 2
              = (8 * ((D + 1) * x / L x)) * (MM : ℝ) ^ 2 * (H + 1) ^ 2 := by ring
          _ ≤ (8 * ((D + 1) * x / L x)) * (x ^ v) ^ 2 * (H + 1) ^ 2 := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hM2 hpos1) hpos2
      have h3 : 8 * ((D + 1) * x / L x) * (x ^ v) ^ 2 * (H + 1) ^ 2 ≤
          8 * ((D + 1) * x / L x) * (x ^ v) ^ 2 *
            (((CH + 1) * x ^ (1 + a) * (L x) ^ 2) ^ 2) := by
        have hpos1 : 0 ≤ 8 * ((D + 1) * x / L x) * (x ^ v) ^ 2 := by positivity
        have hH2 : (H + 1) ^ 2 ≤
            (((CH + 1) * x ^ (1 + a) * (L x) ^ 2) ^ 2) :=
          pow_le_pow_left₀ hH1pos.le hH1bound 2
        exact mul_le_mul_of_nonneg_left hH2 hpos1
      exact h1.trans (h2.trans h3)
    have hEq : 8 * ((D + 1) * x / L x) * (x ^ v) ^ 2 *
          (((CH + 1) * x ^ (1 + a) * (L x) ^ 2) ^ 2) =
        K0 * x ^ (3 + 2 * a + 2 * v) * (L x) ^ 3 := by
      have hxpow_v2 : (x ^ v) ^ 2 = x ^ (2 * v) := by
        rw [sq, ← Real.rpow_add hxpos]
        congr 1
        ring
      have hxpow_a2 : (x ^ (1 + a)) ^ 2 = x ^ (2 * (1 + a)) := by
        rw [sq, ← Real.rpow_add hxpos]
        congr 1
        ring
      have hLsq : ((L x) ^ 2) ^ 2 = (L x) ^ 4 := by ring
      have hxprod : x * x ^ (2 * v) * x ^ (2 * (1 + a)) =
          x ^ (3 + 2 * a + 2 * v) := by
        have hxnonneg : 0 ≤ x := hxpos.le
        have hLpos1 : 0 < x * x ^ (2 * v) := by positivity
        have hLpos2 : 0 < x * x ^ (2 * v) * x ^ (2 * (1 + a)) := by positivity
        have hRpos : 0 < x ^ (3 + 2 * a + 2 * v) := Real.rpow_pos_of_pos hxpos _
        apply Real.log_injOn_pos (Set.mem_Ioi.mpr hLpos2) (Set.mem_Ioi.mpr hRpos)
        have hlogL : Real.log (x * x ^ (2 * v) * x ^ (2 * (1 + a))) =
            L x + (2 * v) * L x + (2 * (1 + a)) * L x := by
          have h1 : x * x ^ (2 * v) * x ^ (2 * (1 + a)) =
              x * (x ^ (2 * v) * x ^ (2 * (1 + a))) := by ring
          rw [h1, Real.log_mul hxpos.ne' (by positivity),
            Real.log_mul (Real.rpow_pos_of_pos hxpos _).ne' (Real.rpow_pos_of_pos hxpos _).ne',
            Real.log_rpow hxpos, Real.log_rpow hxpos]
          simp only [L]
          ring
        have hlogR : Real.log (x ^ (3 + 2 * a + 2 * v)) =
            (3 + 2 * a + 2 * v) * L x := by
          rw [Real.log_rpow hxpos]
          rfl
        rw [hlogL, hlogR]
        ring
      have hLfac : (x / L x) * (L x) ^ 4 = x * (L x) ^ 3 := by
        field_simp [hLpos.ne']
      dsimp [K0]
      calc
        8 * ((D + 1) * x / L x) * (x ^ v) ^ 2 *
              (((CH + 1) * x ^ (1 + a) * (L x) ^ 2) ^ 2)
            = 8 * (D + 1) * (CH + 1) ^ 2 *
                ((x / L x) * (x ^ v) ^ 2 * (x ^ (1 + a)) ^ 2 * ((L x) ^ 2) ^ 2) := by
                ring
        _ = 8 * (D + 1) * (CH + 1) ^ 2 *
                ((x / L x) * x ^ (2 * v) * x ^ (2 * (1 + a)) * (L x) ^ 4) := by
                rw [hxpow_v2, hxpow_a2, hLsq]
        _ = 8 * (D + 1) * (CH + 1) ^ 2 *
                (x * (L x) ^ 3 * x ^ (2 * v) * x ^ (2 * (1 + a))) := by
                have hLfac' : (x / L x) * x ^ (2 * v) * x ^ (2 * (1 + a)) * (L x) ^ 4 =
                    x * (L x) ^ 3 * x ^ (2 * v) * x ^ (2 * (1 + a)) := by
                  calc
                    (x / L x) * x ^ (2 * v) * x ^ (2 * (1 + a)) * (L x) ^ 4
                        = ((x / L x) * (L x) ^ 4) * x ^ (2 * v) * x ^ (2 * (1 + a)) := by
                          ring
                    _ = (x * (L x) ^ 3) * x ^ (2 * v) * x ^ (2 * (1 + a)) := by rw [hLfac]
                    _ = _ := by ring
                rw [hLfac']
        _ = 8 * (D + 1) * (CH + 1) ^ 2 * x ^ (3 + 2 * a + 2 * v) * (L x) ^ 3 := by
                have hxprodL : x * (L x) ^ 3 * x ^ (2 * v) * x ^ (2 * (1 + a)) =
                    x ^ (3 + 2 * a + 2 * v) * (L x) ^ 3 := by
                  calc
                    x * (L x) ^ 3 * x ^ (2 * v) * x ^ (2 * (1 + a))
                        = (x * x ^ (2 * v) * x ^ (2 * (1 + a))) * (L x) ^ 3 := by ring
                    _ = x ^ (3 + 2 * a + 2 * v) * (L x) ^ 3 := by rw [hxprod]
                rw [hxprodL]
                ring
    exact hstep.trans_eq hEq
  have hnumpos : 0 < (x ^ (2 - delta)) ^ 2 := by
    apply pow_pos
    exact Real.rpow_pos_of_pos hxpos _
  have hddpos : 0 < (dd : ℝ) := by
    have hDxl : 0 < D * x / L x := by positivity
    exact lt_of_lt_of_le hDxl hdd_ge
  have hMMposR : 0 < (MM : ℝ) := by exact_mod_cast hMMpos
  have hdenpos : 0 < 8 * (dd : ℝ) * (MM : ℝ) ^ 2 * (H + 1) ^ 2 := by
    have hM2 : 0 < (MM : ℝ) ^ 2 := by positivity
    positivity
  have hquot := div_le_div_of_nonneg_left hnumpos.le hdenpos hdenle
  have hnumEq : (x ^ (2 - delta)) ^ 2 = x ^ (2 * (2 - delta)) := by
    rw [sq, ← Real.rpow_add hxpos]
    congr 1
    ring
  have hquotEq : x ^ (2 * (2 - delta)) /
        (K0 * x ^ (3 + 2 * a + 2 * v) * (L x) ^ 3) =
        x ^ η0 / (K0 * (L x) ^ 3) := by
    dsimp [η0]
    have hK0pos : 0 < K0 := by dsimp [K0]; positivity
    have hK : K0 ≠ 0 := hK0pos.ne'
    have hL3 : (L x) ^ 3 ≠ 0 := by positivity
    have hp3 : x ^ (3 + 2 * a + 2 * v) ≠ 0 :=
      (Real.rpow_pos_of_pos hxpos _).ne'
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have hpow : x ^ (1 - 2 * delta - 2 * a - 2 * v) * x ^ (3 + 2 * a + 2 * v) =
        x ^ (2 * (2 - delta)) := by
      rw [← Real.rpow_add hxpos]
      congr 1
      ring
    calc
      x ^ (2 * (2 - delta)) * (K0 * (L x) ^ 3)
          = (x ^ (1 - 2 * delta - 2 * a - 2 * v) * x ^ (3 + 2 * a + 2 * v)) *
              (K0 * (L x) ^ 3) := by rw [hpow]
      _ = x ^ (1 - 2 * delta - 2 * a - 2 * v) *
            ((K0 * x ^ (3 + 2 * a + 2 * v)) * (L x) ^ 3) := by ring
      _ = x ^ (1 - 2 * delta - 2 * a - 2 * v) *
            (K0 * x ^ (3 + 2 * a + 2 * v) * (L x) ^ 3) := by ring
  rw [hnumEq] at hquot
  have hquot' := hquot
  rw [hquotEq] at hquot'
  rw [hnumEq]
  exact hquot'

lemma h24_eventually {a v D C CH : ℝ}
    (ha0 : 0 ≤ a) (ha : a < 1 / 2 - delta)
    (hv : 0 < v) (hvlt : v < 1 / 2 - delta - a)
    (hD : 0 < D) (hC : 0 < C) (hCH : 0 < CH) :
    ∀ᶠ x : ℝ in atTop, ∀ H : ℝ, 0 ≤ H →
      H ≤ CH * x ^ (1 + a) * (L x) ^ 2 →
      let kk : ℕ := ⌈C * x / L x⌉₊
      let dd : ℕ := ⌈D * x / L x⌉₊
      let MM : ℕ := ⌊x ^ v⌋₊
      2 * (kk : ℝ) *
        Real.exp (-((x ^ (2 - delta)) ^ 2) /
          (8 * (dd : ℝ) * (MM : ℝ) ^ 2 * (H + 1) ^ 2)) < 1 / 2 := by
  let η0 : ℝ := 1 - 2 * delta - 2 * a - 2 * v
  have hη0 : 0 < η0 := by dsimp [η0]; linarith
  let K0 : ℝ := 8 * (D + 1) * (CH + 1) ^ 2
  have hK0 : 0 < K0 := by dsimp [K0]; positivity
  have ev_L1 : ∀ᶠ x : ℝ in atTop, 1 ≤ L x := eventually_L_ge_one
  have ev_Llex : ∀ᶠ x : ℝ in atTop, L x ≤ x := by
    have h := eventually_log_le_mul one_pos
    simpa using h
  have ev_xpos : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_x_pos
  have ev_x2 : ∀ᶠ x : ℝ in atTop, 2 ≤ L x := eventually_L_ge_two
  have ev_xv2 : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ v :=
    (tendsto_rpow_atTop hv).eventually (eventually_ge_atTop 2)
  have ev_L4 : ∀ᶠ x : ℝ in atTop, (L x) ^ 4 ≤ x ^ (η0 / 2) := by
    have h := eventually_log_pow_le_mul_rpow 4 (s := η0 / 2) (c := 1)
      (by linarith) one_pos
    simpa using h
  have ev_tail : ∀ᶠ x : ℝ in atTop, 3 * K0 ≤ x ^ (η0 / 2) :=
    (tendsto_rpow_atTop (by linarith : 0 < η0 / 2)).eventually (eventually_ge_atTop _)
  have ev_logconst : ∀ᶠ x : ℝ in atTop, Real.log (4 * (C + 1)) ≤ L x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [ev_L1, ev_Llex, ev_xpos, ev_x2, ev_xv2, ev_L4, ev_tail, ev_logconst] with x hL1 hLlex hxpos hL2 hxv2 hL4 htail hlogconst
  intro H hH hHbound
  have hLpos : 0 < L x := by linarith
  have hxexp1 : 1 < x := (Real.log_pos_iff hxpos.le).mp hLpos
  let kk : ℕ := ⌈C * x / L x⌉₊
  let dd : ℕ := ⌈D * x / L x⌉₊
  let MM : ℕ := ⌊x ^ v⌋₊
  have hkk_ge : C * x / L x ≤ (kk : ℝ) := Nat.le_ceil _
  have hkk_le : (kk : ℝ) ≤ C * x / L x + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hdd_ge : D * x / L x ≤ (dd : ℝ) := Nat.le_ceil _
  have hdd_le : (dd : ℝ) ≤ D * x / L x + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hMM_ge : x ^ v / 2 ≤ (MM : ℝ) := by
    have hfl := Nat.lt_floor_add_one (x ^ v)
    dsimp [MM]
    linarith
  have hMM_le : (MM : ℝ) ≤ x ^ v := Nat.floor_le (Real.rpow_nonneg hxpos.le v)
  have hMMpos : 0 < MM := by
    have hge1 : (1 : ℝ) ≤ (MM : ℝ) := by linarith [hxv2, hMM_ge]
    exact_mod_cast (lt_of_lt_of_le zero_lt_one hge1)
  let R : ℝ := (x ^ (2 - delta)) ^ 2 / (8 * (dd : ℝ) * (MM : ℝ) ^ 2 * (H + 1) ^ 2)
  have hRlower : x ^ η0 / (K0 * (L x) ^ 3) ≤ R := by
    have h := h24_R_lower (a := a) (v := v) (D := D) (CH := CH) (x := x) (H := H)
      (dd := dd) (MM := MM) hxexp1 hL1 hLlex ha0 hCH hD hH hHbound
      hdd_ge hdd_le hMM_ge hMM_le hMMpos
    simpa [R, η0, K0] using h
  have hRbig : 3 * L x ≤ R := by
    have hprod_le : (3 * K0) * (L x) ^ 4 ≤ x ^ (η0 / 2) * x ^ (η0 / 2) := by
      apply mul_le_mul htail hL4 (by positivity) (by positivity)
    have hprod_eq : x ^ (η0 / 2) * x ^ (η0 / 2) = x ^ η0 := by
      rw [← Real.rpow_add hxpos]
      congr 1
      ring
    have hpow : (3 * K0) * (L x) ^ 4 ≤ x ^ η0 := by rwa [hprod_eq] at hprod_le
    have hdiv : (3 * K0) * (L x) ^ 4 / (L x) ^ 3 ≤ x ^ η0 / (L x) ^ 3 :=
      div_le_div_of_nonneg_right hpow (by positivity)
    have hleft : (3 * K0) * (L x) ^ 4 / (L x) ^ 3 = 3 * K0 * L x := by
      field_simp [hLpos.ne']
    rw [hleft] at hdiv
    have hK : (0 : ℝ) < K0 := hK0
    calc
      3 * L x = (3 * K0 * L x) / K0 := by field_simp [ne_of_gt hK]
      _ ≤ (x ^ η0 / (L x) ^ 3) / K0 := div_le_div_of_nonneg_right hdiv hK.le
      _ = x ^ η0 / (K0 * (L x) ^ 3) := by ring
      _ ≤ R := hRlower
  have hlog4k : Real.log (4 * (kk : ℝ)) ≤ 2 * L x := by
    have hkkpos : (0 : ℝ) < (kk : ℝ) := by
      have : 0 < C * x / L x := by positivity
      linarith
    have h4kpos : 0 < 4 * (kk : ℝ) := by positivity
    have hkkbound : 4 * (kk : ℝ) ≤ 4 * (C * x / L x + 1) := by linarith
    have hxLle : x / L x ≤ x := by
      rw [div_le_iff₀ hLpos]
      nlinarith [hL1, hxpos]
    have hCbound : 4 * (C * x / L x + 1) ≤ 4 * (C + 1) * x := by
      have h1 : C * x / L x ≤ C * x := by
        rw [show C * x / L x = C * (x / L x) by ring]
        exact mul_le_mul_of_nonneg_left hxLle hC.le
      nlinarith
    have hle := hkkbound.trans hCbound
    have hlog := Real.log_le_log h4kpos hle
    have hposC : 0 < 4 * (C + 1) := by positivity
    have hlogeq : Real.log (4 * (C + 1) * x) = Real.log (4 * (C + 1)) + L x := by
      rw [show 4 * (C + 1) * x = (4 * (C + 1)) * x by ring]
      rw [Real.log_mul hposC.ne' hxpos.ne']
      rfl
    rw [hlogeq] at hlog
    linarith
  have h_expL : Real.exp (L x) = x := by
    dsimp [L]
    exact Real.exp_log hxpos
  have h4k_le : 4 * (kk : ℝ) ≤ Real.exp (2 * L x) := Real.le_exp_of_log_le hlog4k
  have h4k_le_x2 : 4 * (kk : ℝ) ≤ x ^ 2 := by
    have hx2 : Real.exp (2 * L x) = x ^ 2 := by
      rw [show 2 * L x = L x + L x by ring, Real.exp_add, h_expL]
      ring
    rwa [hx2] at h4k_le
  have hRcalc : 2 * (kk : ℝ) * Real.exp (-R) ≤
      (1 / 2 : ℝ) * Real.exp (-L x) := by
    have hexp_le : Real.exp (-R) ≤ Real.exp (-(3 * L x)) :=
      Real.exp_le_exp.mpr (by linarith)
    calc
      2 * (kk : ℝ) * Real.exp (-R)
          ≤ 2 * (kk : ℝ) * Real.exp (-(3 * L x)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (4 * (kk : ℝ)) / 2 * Real.exp (-(3 * L x)) := by ring
      _ ≤ (x ^ 2) / 2 * Real.exp (-(3 * L x)) := by
            apply mul_le_mul_of_nonneg_right
            · nlinarith [h4k_le_x2]
            · exact (Real.exp_pos _).le
      _ = (1 / 2 : ℝ) * Real.exp (-L x) := by
            have hxne : x ≠ 0 := hxpos.ne'
            have hxpow : x ^ 2 = Real.exp (2 * L x) := by
              rw [show 2 * L x = L x + L x by ring, Real.exp_add, h_expL]
              ring
            rw [hxpow]
            calc
              Real.exp (2 * L x) / 2 * Real.exp (-(3 * L x))
                  = (1 / 2 : ℝ) * (Real.exp (2 * L x) * Real.exp (-(3 * L x))) := by ring
              _ = (1 / 2 : ℝ) * Real.exp (2 * L x + -(3 * L x)) := by
                    rw [Real.exp_add]
              _ = (1 / 2 : ℝ) * Real.exp (-L x) := by
                    congr 3
                    ring
  have hexpL : Real.exp (-L x) < 1 := by
    apply Real.exp_lt_one_iff.mpr
    linarith
  have hexpLpos : 0 < Real.exp (-L x) := Real.exp_pos _
  have hfinal : 2 * (kk : ℝ) * Real.exp (-R) < 1 / 2 := by
    have hle1 : 2 * (kk : ℝ) * Real.exp (-R) ≤ (1 / 2 : ℝ) * Real.exp (-L x) := hRcalc
    have hlt1 : (1 / 2 : ℝ) * Real.exp (-L x) < 1 / 2 := by nlinarith
    exact hle1.trans_lt hlt1
  have harg : -(x ^ (2 - delta)) ^ 2 / (8 * (⌈D * x / L x⌉₊ : ℝ) * (⌊x ^ v⌋₊ : ℝ) ^ 2 * (H + 1) ^ 2) =
      -(((x ^ (2 - delta)) ^ 2) / (8 * (⌈D * x / L x⌉₊ : ℝ) * (⌊x ^ v⌋₊ : ℝ) ^ 2 * (H + 1) ^ 2)) := by
    ring
  simpa [R, kk, dd, MM, harg] using hfinal

/-- The dimension-side inequality (2.5) holds eventually for the chosen
frequency parameters. -/
lemma h25_eventually {v D CU : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hCU : 0 < CU) (hDv : 1 < D * v) :
    ∀ᶠ x : ℝ in atTop, ∀ U : ℝ, 0 ≤ U → U ≤ CU * Real.exp x →
      let dd : ℕ := ⌈D * x / L x⌉₊
      let MM : ℕ := ⌊x ^ v⌋₊
      2 * (dd : ℝ) * (MM : ℝ) * U + 1 <
        (((2 * MM + 1 : ℕ) : ℝ) ^ dd) / 2 := by
  let η25 : ℝ := (D * v - 1) / 8
  have hη25 : 0 < η25 := by dsimp [η25]; linarith
  let K25 : ℝ := 4 * D * CU + 1
  have hK25pos : 0 < K25 := by dsimp [K25]; positivity
  have ev_L1 : ∀ᶠ x : ℝ in atTop, 1 ≤ L x := eventually_L_ge_one
  have ev_Lx : ∀ᶠ x : ℝ in atTop, L x ≤ x := by
    have h := eventually_log_le_mul (c := 1) one_pos
    simpa using h
  have ev_xpos : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_x_pos
  have ev_xD : ∀ᶠ x : ℝ in atTop, 1 ≤ D * x := by
    filter_upwards [eventually_ge_atTop (1 / D)] with x hx
    have hmul := mul_le_mul_of_nonneg_left hx hD.le
    have h1 : D * (1 / D) = 1 := by field_simp [hD.ne']
    rwa [h1] at hmul
  have ev_xv2 : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ v :=
    (tendsto_rpow_atTop hv).eventually (eventually_ge_atTop 2)
  have ev_upper : ∀ᶠ x : ℝ in atTop, K25 * x ^ (v + 1) * Real.exp x ≤
      Real.exp ((1 + η25) * x) := by
    have h := eventually_const_mul_rpow_le_exp_mul K25 (v + 1) (c := η25) hη25
    filter_upwards [h] with x hx
    calc
      K25 * x ^ (v + 1) * Real.exp x
          ≤ Real.exp (η25 * x) * Real.exp x :=
            mul_le_mul_of_nonneg_right hx (Real.exp_pos x).le
      _ = Real.exp ((1 + η25) * x) := by
            rw [← Real.exp_add]
            congr 1
            ring
  have ev_lower : ∀ᶠ x : ℝ in atTop,
      Real.exp ((1 + η25) * x) < Real.exp (D * v * x) / 2 := by
    have h7 : 0 < 7 * η25 := by positivity
    have he : ∀ᶠ x : ℝ in atTop, 3 ≤ Real.exp ((7 * η25) * x) := by
      filter_upwards [eventually_ge_atTop (Real.log 3 / (7 * η25))] with x hx
      have hmul := mul_le_mul_of_nonneg_left hx h7.le
      have hden : (7 * η25) * (Real.log 3 / (7 * η25)) = Real.log 3 := by
        field_simp [h7.ne']
      rw [hden] at hmul
      have hExp := Real.exp_le_exp.mpr hmul
      have h3 : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
      simpa [h3] using hExp
    filter_upwards [he] with x hx
    have hExpPos : 0 < Real.exp ((1 + η25) * x) := Real.exp_pos _
    have hfactor : (1 : ℝ) < Real.exp ((7 * η25) * x) / 2 := by linarith
    have hstrict : Real.exp ((1 + η25) * x) <
        Real.exp ((1 + η25) * x) * (Real.exp ((7 * η25) * x) / 2) := by
      have := mul_lt_mul_of_pos_left hfactor hExpPos
      simpa using this
    calc
      Real.exp ((1 + η25) * x)
          < Real.exp ((1 + η25) * x) * (Real.exp ((7 * η25) * x) / 2) := hstrict
      _ = Real.exp (D * v * x) / 2 := by
            calc
              Real.exp ((1 + η25) * x) * (Real.exp ((7 * η25) * x) / 2)
                  = (Real.exp ((1 + η25) * x) * Real.exp ((7 * η25) * x)) / 2 := by ring
              _ = Real.exp ((1 + η25) * x + (7 * η25) * x) / 2 := by
                    rw [Real.exp_add]
              _ = Real.exp (D * v * x) / 2 := by
                    congr 2
                    dsimp [η25]
                    ring
  filter_upwards [ev_L1, ev_Lx, ev_xpos, ev_xD, ev_xv2, ev_upper, ev_lower] with x hL1 hLx hxpos hxD hxv2 hupper hlower
  intro U hU hUbound
  have hLpos : 0 < L x := by linarith
  let dd : ℕ := ⌈D * x / L x⌉₊
  let MM : ℕ := ⌊x ^ v⌋₊
  have hdd_ge : D * x / L x ≤ (dd : ℝ) := Nat.le_ceil _
  have hdd_le : (dd : ℝ) ≤ D * x / L x + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hxLle : x / L x ≤ x := by
    rw [div_le_iff₀ hLpos]
    nlinarith [hL1, hxpos]
  have hdx : (dd : ℝ) ≤ 2 * D * x := by
    have h1 : D * x / L x ≤ D * x := by
      rw [show D * x / L x = D * (x / L x) by ring]
      exact mul_le_mul_of_nonneg_left hxLle hD.le
    have h2 : D * x / L x + 1 ≤ D * x + 1 := by linarith
    have h3 : D * x + 1 ≤ 2 * D * x := by linarith
    linarith
  have hMM_ge : x ^ v / 2 ≤ (MM : ℝ) := by
    have hfl := Nat.lt_floor_add_one (x ^ v)
    dsimp [MM]
    linarith
  have hMM_le : (MM : ℝ) ≤ x ^ v := Nat.floor_le (Real.rpow_nonneg hxpos.le v)
  have hMMpos : 0 < MM := by
    have hge1 : (1 : ℝ) ≤ (MM : ℝ) := by linarith [hxv2, hMM_ge]
    exact_mod_cast (lt_of_lt_of_le zero_lt_one hge1)
  have hbase : x ^ v ≤ (((2 * MM + 1 : ℕ) : ℝ)) := by
    have h1 : (2 * MM : ℕ) = 2 * MM := rfl
    rw [h1]
    push_cast
    linarith [hMM_ge]
  -- Lower bound for the exponential polynomial.
  have hlower_poly : Real.exp (D * v * x) / 2 ≤
      ((((2 * MM + 1 : ℕ) : ℝ) ^ dd)) / 2 := by
    have hpow : x ^ (v * dd) ≤ (((2 * MM + 1 : ℕ) : ℝ)) ^ dd := by
      have h1 : x ^ (v * (dd : ℝ)) = (x ^ v) ^ dd := by
        rw [Real.rpow_mul hxpos.le v (dd : ℝ), Real.rpow_natCast]
      rw [h1]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hxpos.le v) hbase dd
    have hexp_le : Real.exp (D * v * x) ≤ x ^ (v * dd) := by
      have harg : D * v * x ≤ v * (dd : ℝ) * L x := by
        have h1 : D * x / L x ≤ (dd : ℝ) := hdd_ge
        have hmul := mul_le_mul_of_nonneg_right h1 hLpos.le
        have h2 : (D * x / L x) * L x = D * x := by field_simp [hLpos.ne']
        rw [h2] at hmul
        have hmulv := mul_le_mul_of_nonneg_left hmul hv.le
        nlinarith
      calc
        Real.exp (D * v * x) ≤ Real.exp (v * (dd : ℝ) * L x) := Real.exp_le_exp.mpr harg
        _ = x ^ (v * (dd : ℝ)) := by
              calc
                Real.exp (v * (dd : ℝ) * L x)
                    = Real.exp (L x * (v * (dd : ℝ))) := congrArg Real.exp (by ring)
                _ = x ^ (v * (dd : ℝ)) := (Real.rpow_def_of_pos hxpos _).symm
    exact div_le_div_of_nonneg_right (hexp_le.trans hpow) (by norm_num)
  -- Upper bound for the counting side.
  have hupper_poly : 2 * (dd : ℝ) * (MM : ℝ) * U + 1 ≤
      K25 * x ^ (v + 1) * Real.exp x := by
    have hUexp : U ≤ CU * Real.exp x := hUbound
    have hMU : (MM : ℝ) * U ≤ x ^ v * (CU * Real.exp x) := by
      apply mul_le_mul hMM_le hUexp hU (by positivity)
    have h1 : 2 * (dd : ℝ) * (MM : ℝ) * U ≤
        2 * (2 * D * x) * (x ^ v * (CU * Real.exp x)) := by
      have hnonneg1 : 0 ≤ (2 : ℝ) := by norm_num
      have hnonneg2 : 0 ≤ (MM : ℝ) * U := by positivity
      have hleft : 2 * (dd : ℝ) ≤ 2 * (2 * D * x) := by linarith
      have h2 := mul_le_mul hleft hMU hnonneg2 (by positivity)
      -- rearrange both sides
      nlinarith
    have hpow_split : x ^ (v + 1) = x ^ v * x := by
      rw [Real.rpow_add hxpos, Real.rpow_one]
    have hone_le : (1 : ℝ) ≤ x ^ (v + 1) * Real.exp x := by
      have hx1 : 1 ≤ x := by
        have hLpos' : 0 < L x := by linarith
        exact le_of_lt ((Real.log_pos_iff hxpos.le).mp hLpos')
      have hpx : 1 ≤ x ^ v := Real.one_le_rpow hx1 hv.le
      have hpx1 : 1 ≤ x ^ (v + 1) := Real.one_le_rpow hx1 (by linarith)
      have hex1 : 1 ≤ Real.exp x := Real.one_le_exp hxpos.le
      exact one_le_mul_of_one_le_of_one_le hpx1 hex1
    calc
      2 * (dd : ℝ) * (MM : ℝ) * U + 1
          ≤ 4 * D * CU * (x ^ v * x) * Real.exp x + 1 := by
            have hrhs : 2 * (2 * D * x) * (x ^ v * (CU * Real.exp x)) =
                4 * D * CU * (x ^ v * x) * Real.exp x := by ring
            rw [hrhs] at h1
            linarith
      _ = 4 * D * CU * x ^ (v + 1) * Real.exp x + 1 := by rw [hpow_split]
      _ ≤ 4 * D * CU * x ^ (v + 1) * Real.exp x + x ^ (v + 1) * Real.exp x := by
            linarith [hone_le]
      _ = K25 * x ^ (v + 1) * Real.exp x := by dsimp [K25]; ring
  have hupper2 : 2 * (dd : ℝ) * (MM : ℝ) * U + 1 ≤ Real.exp ((1 + η25) * x) :=
    hupper_poly.trans hupper
  have hstrict : Real.exp ((1 + η25) * x) <
      ((((2 * MM + 1 : ℕ) : ℝ) ^ dd)) / 2 := hlower.trans_le hlower_poly
  exact hupper2.trans_lt hstrict

/-- Eventual upper bound for `F = (1 + 2(H+1)/s_0)^d`. -/
lemma F_bound_eventually {a CH t D : ℝ}
    (ha0 : 0 ≤ a) (hCH : 0 < CH) (ht : 0 < t) (htlt : t < 1 / 4) (hD : 0 < D) :
    ∀ κ : ℝ, 0 < κ →
      ∀ᶠ x : ℝ in atTop, ∀ H : ℝ, 0 ≤ H →
        H ≤ CH * x ^ (1 + a) * (L x) ^ 2 →
        let dd : ℕ := ⌈D * x / L x⌉₊
        let s0 : ℝ := x ^ (1 - delta - t)
        (1 + 2 * (H + 1) / s0) ^ dd ≤
          Real.exp ((D * (delta + a + 2 * t) + κ) * x) := by
  intro κ hκ
  have hdelta_lt : delta < 1 / 4 := by unfold delta; norm_num
  have ht0pos : 0 < 1 - delta - t := by linarith
  have hKpos : 0 < delta + a + 2 * t := by linarith [delta_pos, ha0, ht]
  let cL : ℝ := 1 / (2 * (CH + 1))
  have hcL : 0 < cL := by dsimp [cL]; positivity
  have ev_L1 : ∀ᶠ x : ℝ in atTop, 1 ≤ L x := eventually_L_ge_one
  have ev_xpos : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_x_pos
  have ev_Lx : ∀ᶠ x : ℝ in atTop, L x ≤ x := by
    have h := eventually_log_le_mul one_pos
    simpa using h
  have ev_L2small : ∀ᶠ x : ℝ in atTop,
      (L x) ^ 2 ≤ cL * x ^ (3 * t / 4) := by
    have h := eventually_log_pow_le_mul_rpow (n := 2) (s := 3 * t / 4) (c := cL)
      (by positivity) hcL
    simpa using h
  have ev_2small : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ (t / 4) :=
    (tendsto_rpow_atTop (by positivity : 0 < t / 4)).eventually (eventually_ge_atTop 2)
  have ev_Llin : ∀ᶠ x : ℝ in atTop,
      (delta + a + 2 * t) * L x ≤ κ * x := by
    have h := eventually_log_le_mul (c := κ / (delta + a + 2 * t))
      (div_pos hκ hKpos)
    filter_upwards [h] with x hx
    have hmul := mul_le_mul_of_nonneg_left hx hKpos.le
    have hEq : (delta + a + 2 * t) * ((κ / (delta + a + 2 * t)) * x) = κ * x := by
      field_simp [hKpos.ne']
    rwa [hEq] at hmul
  filter_upwards [ev_L1, ev_xpos, ev_Lx, ev_L2small, ev_2small, ev_Llin] with x hL1 hxpos hLx hL2s h2s hLlin
  intro H hH hHbound
  have hxgt1 : 1 < x := by
    have hLpos : 0 < L x := by linarith
    exact (Real.log_pos_iff hxpos.le).mp hLpos
  have hLpos : 0 < L x := by linarith
  let dd : ℕ := ⌈D * x / L x⌉₊
  let s0 : ℝ := x ^ (1 - delta - t)
  have hs0pos : 0 < s0 := Real.rpow_pos_of_pos hxpos _
  have hH1bound : H + 1 ≤ (CH + 1) * x ^ (1 + a) * (L x) ^ 2 := by
    have hxpow1 : 1 ≤ x ^ (1 + a) := Real.one_le_rpow hxgt1.le (by linarith)
    have hLsq1 : 1 ≤ (L x) ^ 2 := by nlinarith
    have hprod : 1 ≤ x ^ (1 + a) * (L x) ^ 2 := by nlinarith
    nlinarith
  have hratio_le : 2 * (H + 1) / s0 ≤
      2 * (CH + 1) * x ^ (a + delta + t) * (L x) ^ 2 := by
    have h1 : 2 * (H + 1) ≤ 2 * ((CH + 1) * x ^ (1 + a) * (L x) ^ 2) := by linarith
    have h2 := div_le_div_of_nonneg_right h1 hs0pos.le
    have hpowdiv : x ^ (1 + a) / x ^ (1 - delta - t) = x ^ (a + delta + t) := by
      rw [← Real.rpow_sub hxpos]
      congr 1
      ring
    calc
      2 * (H + 1) / s0
          ≤ 2 * ((CH + 1) * x ^ (1 + a) * (L x) ^ 2) / x ^ (1 - delta - t) := h2
      _ = 2 * (CH + 1) * (x ^ (1 + a) / x ^ (1 - delta - t)) * (L x) ^ 2 := by
            field_simp [hs0pos.ne']
      _ = 2 * (CH + 1) * x ^ (a + delta + t) * (L x) ^ 2 := by rw [hpowdiv]
  have hratio_small : 2 * (H + 1) / s0 ≤ x ^ (a + delta + 7 * t / 4) := by
    have hL2mult : 2 * (CH + 1) * (L x) ^ 2 ≤ x ^ (3 * t / 4) := by
      have hmul := mul_le_mul_of_nonneg_left hL2s (by positivity : 0 ≤ 2 * (CH + 1))
      have hEq : 2 * (CH + 1) * (cL * x ^ (3 * t / 4)) = x ^ (3 * t / 4) := by
        dsimp [cL]
        field_simp [show CH + 1 ≠ 0 by positivity]
      linarith
    have hxprod : x ^ (a + delta + t) * (L x) ^ 2 * (2 * (CH + 1)) =
        (2 * (CH + 1) * (L x) ^ 2) * x ^ (a + delta + t) := by ring
    have hstep : 2 * (CH + 1) * x ^ (a + delta + t) * (L x) ^ 2 ≤
        x ^ (3 * t / 4) * x ^ (a + delta + t) := by
      have hEq2 : 2 * (CH + 1) * x ^ (a + delta + t) * (L x) ^ 2 =
          (2 * (CH + 1) * (L x) ^ 2) * x ^ (a + delta + t) := by ring
      rw [hEq2]
      exact mul_le_mul_of_nonneg_right hL2mult (Real.rpow_nonneg hxpos.le _)
    have hpowadd : x ^ (3 * t / 4) * x ^ (a + delta + t) =
        x ^ (a + delta + 7 * t / 4) := by
      rw [← Real.rpow_add hxpos]
      congr 1
      ring
    linarith
  have hbase_le : 1 + 2 * (H + 1) / s0 ≤ x ^ (a + delta + 2 * t) := by
    have hratio_nonneg : 0 ≤ 2 * (H + 1) / s0 := by positivity
    have h17 : x ^ (a + delta + 7 * t / 4) ≤ x ^ (a + delta + 7 * t / 4) := le_refl _
    have h2le : 2 ≤ x ^ (t / 4) := h2s
    have hmul : 2 * x ^ (a + delta + 7 * t / 4) ≤
        x ^ (t / 4) * x ^ (a + delta + 7 * t / 4) :=
      mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hxpos.le _)
    have hpowadd : x ^ (t / 4) * x ^ (a + delta + 7 * t / 4) =
        x ^ (a + delta + 2 * t) := by
      rw [← Real.rpow_add hxpos]
      congr 1
      ring
    rw [hpowadd] at hmul
    have h1le : 1 ≤ x ^ (a + delta + 2 * t) :=
      Real.one_le_rpow hxgt1.le (by linarith [hKpos])
    have hP1 : 1 ≤ x ^ (a + delta + 7 * t / 4) :=
      Real.one_le_rpow hxgt1.le (by linarith [ha0, delta_pos, ht])
    linarith
  have hbase_pos : 0 < 1 + 2 * (H + 1) / s0 := by positivity
  have hlogbase : Real.log (1 + 2 * (H + 1) / s0) ≤ (a + delta + 2 * t) * L x := by
    have hlog := Real.log_le_log hbase_pos hbase_le
    have hrhs : Real.log (x ^ (a + delta + 2 * t)) = (a + delta + 2 * t) * L x := by
      rw [Real.log_rpow hxpos]
      rfl
    rwa [hrhs] at hlog
  have hdd_le : (dd : ℝ) ≤ D * x / L x + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hddL : (dd : ℝ) * L x ≤ D * x + L x := by
    have hmul := mul_le_mul_of_nonneg_right hdd_le hLpos.le
    have h1 : (D * x / L x + 1) * L x = D * x + L x := by
      field_simp [hLpos.ne']
    linarith
  have hlogF : Real.log ((1 + 2 * (H + 1) / s0) ^ dd) ≤
      D * (delta + a + 2 * t) * x + (delta + a + 2 * t) * L x := by
    rw [Real.log_pow]
    have hmul := mul_le_mul_of_nonneg_left hlogbase (Nat.cast_nonneg dd)
    have hstep : (dd : ℝ) * ((a + delta + 2 * t) * L x) =
        (a + delta + 2 * t) * ((dd : ℝ) * L x) := by ring
    rw [hstep] at hmul
    have h2 := mul_le_mul_of_nonneg_left hddL hKpos.le
    have h3 : (a + delta + 2 * t) * (D * x + L x) =
        D * (delta + a + 2 * t) * x + (delta + a + 2 * t) * L x := by ring
    linarith
  have hlogF_final : Real.log ((1 + 2 * (H + 1) / s0) ^ dd) ≤
      (D * (delta + a + 2 * t) + κ) * x := by
    linarith
  exact (Real.log_le_iff_le_exp (by positivity)).mp hlogF_final

/-- The prime-divisor count needed for Lemma 2.3: every nonzero integer of size
at most `U+s_0` has at most `ceil(2x)` distinct prime divisors from `E`. -/
lemma div_count_eventually {CU t : ℝ} (hCU : 0 < CU) (ht : 0 < t) (htlt : t < 1 / 4) :
    ∀ᶠ x : ℝ in atTop, ∀ E : Finset ℕ, Config x E → ∀ n : ℤ, n ≠ 0 →
      |(n : ℝ)| ≤ CU * Real.exp x + x ^ (1 - delta - t) →
      (E.filter fun (p : ℕ) => (p : ℤ) ∣ n).card ≤ ⌈2 * x⌉₊ := by
  have ht0pos : 0 < 1 - delta - t := by
    have hδ : delta < 1 / 4 := by unfold delta; norm_num
    linarith
  have ev_L1 : ∀ᶠ x : ℝ in atTop, 1 ≤ L x := eventually_L_ge_one
  have ev_xpos : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_x_pos
  have ev_xbig : ∀ᶠ x : ℝ in atTop, max 1 (Real.log (CU + 1) + 1) ≤ x :=
    eventually_ge_atTop _
  have ev_s0exp : ∀ᶠ x : ℝ in atTop, x ^ (1 - delta - t) ≤ Real.exp x := by
    have h := eventually_const_mul_rpow_le_exp_mul 1 (1 - delta - t) (c := 1) one_pos
    filter_upwards [h] with x hx
    simpa using hx
  filter_upwards [ev_L1, ev_xpos, ev_xbig, ev_s0exp] with x hL1 hxpos hxbig hs0exp
  intro E hE n hn hnbound
  have hxgt1 : 1 < x := by
    have hLpos : 0 < L x := by linarith
    exact (Real.log_pos_iff hxpos.le).mp hLpos
  have hLpos : 0 < L x := by linarith
  have hx1 : 1 ≤ x := le_of_lt hxgt1
  have hxC : Real.log (CU + 1) + 1 ≤ x := (le_max_right _ _).trans hxbig
  let q : ℕ := n.natAbs
  have hqpos : 0 < q := by
    dsimp [q]
    exact Int.natAbs_pos.mpr hn
  have hqR : (q : ℝ) = |(n : ℝ)| := by
    dsimp [q]
    have hqZ : ((n.natAbs : ℕ) : ℤ) = |n| := by
      simpa using (Int.natCast_natAbs n)
    have hcast := congrArg (fun z : ℤ => (z : ℝ)) hqZ
    simpa [Int.cast_abs] using hcast
  let u : ℝ := x + Real.log (CU + 1) + 1
  have hqu : (q : ℝ) ≤ Real.exp u := by
    have h1 : (q : ℝ) ≤ CU * Real.exp x + Real.exp x := by
      have := (hqR.symm ▸ hnbound : (q : ℝ) ≤ CU * Real.exp x + x ^ (1 - delta - t))
      linarith [hs0exp]
    have h2 : CU * Real.exp x + Real.exp x = (CU + 1) * Real.exp x := by ring
    have hexpu : Real.exp u = Real.exp x * (CU + 1) * Real.exp 1 := by
      dsimp [u]
      rw [show x + Real.log (CU + 1) + 1 = x + (Real.log (CU + 1) + 1) by ring,
        Real.exp_add, Real.exp_add, Real.exp_log (by positivity : 0 < CU + 1)]
      ring
    have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h3 : (CU + 1) * Real.exp x ≤ Real.exp u := by
      rw [hexpu]
      have hpos1 : 0 < Real.exp x := Real.exp_pos x
      have hpos2 : 0 < CU + 1 := by positivity
      nlinarith [mul_pos hpos1 hpos2, hexp1]
    rw [h2] at h1
    exact h1.trans h3
  let y : ℝ := (2 - delta) * L x
  have hdelta_lt1 : delta < 1 := by unfold delta; norm_num
  have hypos : 0 < y := by
    dsimp [y]
    nlinarith [hL1, hdelta_lt1]
  have hy1 : 1 ≤ y := by
    dsimp [y]
    have hcoef : (1 : ℝ) ≤ 2 - delta := by linarith
    nlinarith [hL1, hcoef]
  let s : Finset ℕ := E.filter fun p => (p : ℤ) ∣ n
  have hxpow_exp : x ^ (2 - delta) = Real.exp y := by
    calc
      x ^ (2 - delta) = Real.exp (L x * (2 - delta)) := Real.rpow_def_of_pos hxpos _
      _ = Real.exp y := by
            congr 1
            dsimp [y]
            ring
  have hsprops : ∀ p ∈ s, p.Prime ∧ p ∣ q ∧ Real.exp y ≤ (p : ℝ) := by
    intro p hp
    have hps := mem_filter.mp hp
    have hpE : p ∈ E := hps.1
    have hdvdZ : (p : ℤ) ∣ n := hps.2
    have hdvdq : p ∣ q := Int.natCast_dvd.mp hdvdZ
    have hpPow := Config.pow_le_prime hE hxgt1 hL1 hpE
    rw [hxpow_exp] at hpPow
    exact ⟨(Config.primes hE) p hpE, hdvdq, hpPow⟩
  have hcard_le : (s.card : ℝ) ≤ u / y :=
    P312.large_prime_divisors (q := q) (u := u) (y := y) hqpos hqu hypos s hsprops
  have hu_le : u ≤ 2 * x := by
    dsimp [u]
    linarith
  have hule2x : u / y ≤ 2 * x := by
    have hupos : 0 < u := by
      dsimp [u]
      have hlogpos : 0 < Real.log (CU + 1) := Real.log_pos (by linarith)
      linarith
    have hdivle : u / y ≤ u := by
      rw [div_le_iff₀ hypos]
      nlinarith
    linarith
  have hceil : (s.card : ℝ) ≤ (⌈2 * x⌉₊ : ℝ) :=
    (hcard_le.trans hule2x).trans (Nat.le_ceil (2 * x))
  exact_mod_cast hceil

/-- Eventual ratio bound for `ν/ρ^2` in Lemma 2.3. -/
lemma nu_bound_eventually {ρ t : ℝ} (hρ0 : 0 < ρ) (hρle : ρ ≤ 1)
    (ht : 0 < t) (htlt : t < 1 / 4) :
    ∀ᶠ x : ℝ in atTop, ∀ E : Finset ℕ, Config x E →
      let s0 : ℝ := x ^ (1 - delta - t)
      let h : ℕ := ⌈2 * x⌉₊
      (2 * s0 + 1) * (h : ℝ) / (E.card : ℝ) / ρ ^ 2 ≤ x ^ (-(t / 2)) := by
  have ht0pos : 0 < 1 - delta - t := by
    have hδ : delta < 1 / 4 := by unfold delta; norm_num
    linarith
  have ev_L1 : ∀ᶠ x : ℝ in atTop, 1 ≤ L x := eventually_L_ge_one
  have ev_xpos : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_x_pos
  have ev_x2 : ∀ᶠ x : ℝ in atTop, 2 ≤ L x := eventually_L_ge_two
  have ev_ratio : ∀ᶠ x : ℝ in atTop, 9 * L x / ρ ^ 2 ≤ x ^ (t / 2) := by
    have hbase := eventually_log_pow_le_mul_rpow (n := 1) (s := t / 4)
      (c := ρ ^ 2 / 9) (by positivity) (by positivity)
    filter_upwards [hbase, ev_L1, ev_xpos] with x hx hL1 hxpos
    have hL : L x ≤ (ρ ^ 2 / 9) * x ^ (t / 4) := by simpa using hx
    have hρ2 : 0 < ρ ^ 2 := by positivity
    have hmul : 9 * L x / ρ ^ 2 ≤ x ^ (t / 4) := by
      have := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 9 / ρ ^ 2)
      have hEq : (9 / ρ ^ 2) * ((ρ ^ 2 / 9) * x ^ (t / 4)) = x ^ (t / 4) := by
        field_simp [hρ2.ne']
      rw [hEq] at this
      calc
        9 * L x / ρ ^ 2 = (9 / ρ ^ 2) * L x := by ring
        _ ≤ x ^ (t / 4) := this
    have hLpos : 0 < L x := by linarith
    have hx1 : 1 ≤ x := le_of_lt ((Real.log_pos_iff hxpos.le).mp hLpos)
    exact hmul.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  filter_upwards [ev_L1, ev_xpos, ev_x2, ev_ratio] with x hL1 hxpos hL2 hratio
  intro E hE
  have hLpos : 0 < L x := by linarith
  have hxgt1 : 1 < x := (Real.log_pos_iff hxpos.le).mp hLpos
  have hx1 : 1 ≤ x := le_of_lt hxgt1
  let s0 : ℝ := x ^ (1 - delta - t)
  let hc : ℕ := ⌈2 * x⌉₊
  have hs0_ge1 : 1 ≤ s0 := by
    dsimp [s0]
    exact Real.one_le_rpow hx1 ht0pos.le
  have hs0_pos : 0 < s0 := by linarith
  have hhc_le3 : (hc : ℝ) ≤ 3 * x := by
    have hh1 : (hc : ℝ) ≤ 2 * x + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
    dsimp [hc]
    linarith
  have hNge : x ^ (2 - delta) / L x ≤ (E.card : ℝ) := by
    have hNcard : (E.card : ℝ) = (N x : ℝ) := by exact_mod_cast Config.card_eq hE
    rw [hNcard]
    have hceil1 : x ^ (2 - delta) ≤ (⌈x ^ (2 - delta)⌉₊ : ℝ) := Nat.le_ceil _
    unfold N
    have hceil2 : ((⌈x ^ (2 - delta)⌉₊ : ℝ) / L x) ≤
        (⌈((⌈x ^ (2 - delta)⌉₊ : ℝ) / L x)⌉₊ : ℝ) := Nat.le_ceil _
    exact (div_le_div_of_nonneg_right hceil1 (by linarith)).trans hceil2
  have hnum_le : (2 * s0 + 1) * (hc : ℝ) ≤ 3 * s0 * (3 * x) := by
    have hs : 2 * s0 + 1 ≤ 3 * s0 := by linarith
    have hhpos : 0 ≤ (hc : ℝ) := Nat.cast_nonneg _
    nlinarith [hs0_pos]
  have hEpos : 0 < (E.card : ℝ) := by
    have hdenpos : 0 < x ^ (2 - delta) / L x := by
      apply div_pos (Real.rpow_pos_of_pos hxpos _)
      linarith
    exact lt_of_lt_of_le hdenpos hNge
  have hstep : (2 * s0 + 1) * (hc : ℝ) / (E.card : ℝ) ≤
      (3 * s0 * (3 * x)) / (x ^ (2 - delta) / L x) := by
    have hdenpos : 0 < x ^ (2 - delta) / L x := by
      apply div_pos (Real.rpow_pos_of_pos hxpos _)
      linarith
    rw [div_le_div_iff₀ hEpos hdenpos]
    exact mul_le_mul hnum_le hNge (by positivity) (by positivity)
  have hdivEq : (3 * s0 * (3 * x)) / (x ^ (2 - delta) / L x) =
      9 * L x * x ^ (-t) := by
    have hs0x : s0 * x = x ^ (2 - delta - t) := by
      dsimp [s0]
      calc
        x ^ (1 - delta - t) * x
            = x ^ (1 - delta - t) * x ^ (1 : ℝ) := by
              congr 1
              exact (Real.rpow_one x).symm
        _ = x ^ ((1 - delta - t) + 1) := by rw [Real.rpow_add hxpos]
        _ = x ^ (2 - delta - t) := by congr 1; ring
    have hLpos' : 0 < L x := by linarith
    have hLHSpos : 0 < (3 * s0 * (3 * x)) / (x ^ (2 - delta) / L x) := by
      apply div_pos (by positivity)
      apply div_pos (Real.rpow_pos_of_pos hxpos _) hLpos
    have hRHSpos : 0 < 9 * L x * x ^ (-t) := by positivity
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr hLHSpos) (Set.mem_Ioi.mpr hRHSpos)
    have hLne : L x ≠ 0 := hLpos.ne'
    have hdenne : x ^ (2 - delta) ≠ 0 := (Real.rpow_pos_of_pos hxpos _).ne'
    have hlogL : Real.log ((3 * s0 * (3 * x)) / (x ^ (2 - delta) / L x)) =
        Real.log 9 + Real.log s0 + L x + Real.log (L x) - Real.log (x ^ (2 - delta)) := by
      rw [Real.log_div (by positivity) (by positivity)]
      rw [Real.log_div (Real.rpow_pos_of_pos hxpos _).ne' hLne]
      have hnum : Real.log (3 * s0 * (3 * x)) =
          Real.log 9 + Real.log s0 + L x := by
        calc
          Real.log (3 * s0 * (3 * x)) = Real.log ((3 * s0) * (3 * x)) := rfl
          _ = Real.log (3 * s0) + Real.log (3 * x) := by
                rw [Real.log_mul (by positivity) (by positivity)]
          _ = (Real.log 3 + Real.log s0) + (Real.log 3 + Real.log x) := by
                rw [Real.log_mul (by norm_num) (by positivity),
                  Real.log_mul (by norm_num) hxpos.ne']
          _ = Real.log 9 + Real.log s0 + L x := by
                have h9 : Real.log 9 = 2 * Real.log 3 := by
                  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
                  ring
                rw [h9]
                dsimp [L]
                ring
      rw [hnum]
      dsimp [L]
      ring
    have hlogR : Real.log (9 * L x * x ^ (-t)) =
        Real.log 9 + Real.log (L x) - t * L x := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) hLne, Real.log_rpow hxpos]
      dsimp [L]
      ring
    rw [hlogL, hlogR]
    have hlogs0 : Real.log s0 = (1 - delta - t) * L x := by
      dsimp [s0]
      rw [Real.log_rpow hxpos]
      dsimp [L]
    have hlogxpow : Real.log (x ^ (2 - delta)) = (2 - delta) * L x := by
      rw [Real.log_rpow hxpos]
      dsimp [L]
    rw [hlogs0, hlogxpow]
    dsimp [L]
    ring
  have hbound1 : (2 * s0 + 1) * (hc : ℝ) / (E.card : ℝ) ≤ 9 * L x * x ^ (-t) := by
    rw [← hdivEq]
    exact hstep
  have hbound2 : 9 * L x * x ^ (-t) / ρ ^ 2 ≤ x ^ (-(t / 2)) := by
    calc
      9 * L x * x ^ (-t) / ρ ^ 2 = (9 * L x / ρ ^ 2) * x ^ (-t) := by ring
      _ ≤ x ^ (t / 2) * x ^ (-t) :=
        mul_le_mul_of_nonneg_right hratio (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (-(t / 2)) := by
        rw [← Real.rpow_add hxpos]
        congr 1
        ring
  have hfinal : (2 * s0 + 1) * (hc : ℝ) / (E.card : ℝ) / ρ ^ 2 ≤ x ^ (-(t / 2)) := by
    have hρ2pos : 0 < ρ ^ 2 := by positivity
    calc
      (2 * s0 + 1) * (hc : ℝ) / (E.card : ℝ) / ρ ^ 2
          = ((2 * s0 + 1) * (hc : ℝ) / (E.card : ℝ)) / ρ ^ 2 := rfl
      _ ≤ (9 * L x * x ^ (-t)) / ρ ^ 2 :=
            div_le_div_of_nonneg_right hbound1 hρ2pos.le
      _ ≤ x ^ (-(t / 2)) := hbound2
  simpa [s0, hc] using hfinal

/-- Finite integer-frequency upper bound (discrete version of Lemma 4.1). -/
lemma eligibleFin_card_eventually
    {a ρ ε CH CU t v D C : ℝ}
    (ha0 : 0 ≤ a) (ha : a < 1 / 2 - delta)
    (hρ0 : 0 < ρ) (hCH : 0 < CH) (hCU : 0 < CU) (hε : 0 < ε)
    (ht : 0 < t) (htlt : t < 1 / 4) (hv : 0 < v)
    (hvlt : v < 1 / 2 - delta - a)
    (hD : 0 < D) (hDv : 1 < D * v) (hC : 0 < C)
    (hFexp : D * (delta + a + 2 * t) < (1 - theta a) + ε / 2)
    (hCbig : D * (delta + a + 2 * t) + (1 - theta a) + ε + 1 < C * t / 2) :
    ∀ᶠ x : ℝ in atTop, ∀ E : Finset ℕ, Config x E → ∀ H U : ℝ,
      0 ≤ H → 0 ≤ U → H ≤ CH * x ^ (1 + a) * (L x) ^ 2 →
      U ≤ CU * Real.exp x →
      ((eligibleFin E H U ρ).card : ℝ) ≤
        Real.exp (((1 - theta a) + ε) * x) := by
  classical
  by_cases hρle : ρ ≤ 1
  · let w : ℝ := 1 - theta a
    let α : ℝ := D * (delta + a + 2 * t)
    let g : ℝ := w + ε / 2 - α
    have hApos : 0 < 1 / 2 - delta - a := by linarith [delta_pos]
    have hwpos : 0 < w := by
      have hnum : 0 < delta + a := by linarith [delta_pos]
      have hw : w = (delta + a) / (1 / 2 - delta - a) := by
        dsimp [w]
        unfold theta
        field_simp
        ring
      rw [hw]
      exact div_pos hnum hApos
    have hαpos : 0 < α := by
      dsimp [α]
      exact mul_pos hD (by linarith [delta_pos, ha0, ht])
    have hg : 0 < g := by dsimp [g]; linarith
    have hlogrho_nonneg : 0 ≤ Real.log (1 / ρ) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hρ0]
      simpa using hρle
    have hρinv_ge1 : 1 ≤ 1 / ρ := by
      rw [le_div_iff₀ hρ0]
      simpa using hρle
    have ev_x : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_x_pos
    have ev_L1 : ∀ᶠ x : ℝ in atTop, 1 ≤ L x := eventually_L_ge_one
    have ev_Llex : ∀ᶠ x : ℝ in atTop, L x ≤ x := by
      have h := eventually_log_le_mul one_pos
      simpa using h
    have ev_xgt1 : ∀ᶠ x : ℝ in atTop, 1 < x := by
      filter_upwards [ev_L1, ev_x] with x hL1 hx
      have hLpos : 0 < L x := by linarith
      exact (Real.log_pos_iff hx.le).mp hLpos
    have ev_xv2 : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ v :=
      (tendsto_rpow_atTop hv).eventually (eventually_ge_atTop 2)
    have ev_F := F_bound_eventually (a := a) (CH := CH) (t := t) (D := D)
      ha0 hCH ht htlt hD (g / 4) (by positivity)
    have ev_h24 := h24_eventually (a := a) (v := v) (D := D) (C := C) (CH := CH)
      ha0 ha hv hvlt hD hC hCH
    have ev_h25 := h25_eventually (v := v) (D := D) (CU := CU) hv hD hCU hDv
    have ev_div := div_count_eventually (CU := CU) (t := t) hCU ht htlt
    have ev_nu := nu_bound_eventually (ρ := ρ) (t := t) hρ0 hρle ht htlt
    have ev_Lgap : ∀ᶠ x : ℝ in atTop, L x ≤ (g / 64) * x :=
      eventually_log_le_mul (by positivity)
    have ev_log8 : ∀ᶠ x : ℝ in atTop, Real.log 8 ≤ (g / 32) * x := by
      filter_upwards [eventually_ge_atTop (32 * Real.log 8 / g)] with x hx
      have hmul := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ g / 32)
      have hEq : (g / 32) * (32 * Real.log 8 / g) = Real.log 8 := by
        field_simp [hg.ne']
      rwa [hEq] at hmul
    have ev_Lbig : ∀ᶠ x : ℝ in atTop,
        Real.log (1 / ρ) * (C + 1) ≤ (g / 64) * L x := by
      filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop
        (64 * (Real.log (1 / ρ) * (C + 1)) / g)] with x hx
      have hmul := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ g / 64)
      have hEq : (g / 64) * (64 * (Real.log (1 / ρ) * (C + 1)) / g) =
          Real.log (1 / ρ) * (C + 1) := by
        field_simp [hg.ne']
      rwa [hEq] at hmul
    have ev_5exp : ∀ᶠ x : ℝ in atTop, 5 * Real.exp (-x) ≤ 1 / 2 := by
      filter_upwards [eventually_ge_atTop (Real.log 10)] with x hx
      have hexp : 10 ≤ Real.exp x := by
        have := Real.exp_le_exp.mpr hx
        rwa [Real.exp_log (by norm_num : (0 : ℝ) < 10)] at this
      have h1 : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
      rw [h1]
      have h2 : (Real.exp x)⁻¹ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp
      norm_num at h2 ⊢
      linarith
    filter_upwards [ev_x, ev_L1, ev_Llex, ev_xgt1, ev_xv2, ev_F, ev_h24, ev_h25,
      ev_div, ev_nu, ev_Lgap, ev_log8, ev_Lbig, ev_5exp] with x hxpos hL1 hLlex
      hxgt1 hxv2 hF h24 h25 hdiv hnu hLgap hlog8 hLbig h5exp
    intro E hE H U hH hU hHbound hUbound
    have hLpos : 0 < L x := by linarith
    have hx1 : 1 ≤ x := le_of_lt hxgt1
    have hEcardpos : 0 < E.card := by
      rw [Config.card_eq hE]
      exact N_pos hxgt1
    have hEpos : 0 < (E.card : ℝ) := by exact_mod_cast hEcardpos
    let s0 : ℝ := x ^ (1 - delta - t)
    have ht0pos : 0 < 1 - delta - t := by
      have hδ : delta < 1 / 4 := by unfold delta; norm_num
      linarith
    have hs0_ge1 : 1 ≤ s0 := by
      dsimp [s0]
      exact Real.one_le_rpow hx1 ht0pos.le
    have hs0_pos : 0 < s0 := by linarith
    let hc : ℕ := ⌈2 * x⌉₊
    have hhc_ge : 2 * x ≤ (hc : ℝ) := Nat.le_ceil _
    have hhc_le3 : (hc : ℝ) ≤ 3 * x := by
      have hh1 : (hc : ℝ) ≤ 2 * x + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
      dsimp [hc]
      linarith
    have hhc_pos : 0 < hc := by
      have : 0 < (hc : ℝ) := by linarith
      exact_mod_cast this
    let dd : ℕ := ⌈D * x / L x⌉₊
    let kk : ℕ := ⌈C * x / L x⌉₊
    let MM : ℕ := ⌊x ^ v⌋₊
    have hkk_ge : C * x / L x ≤ (kk : ℝ) := Nat.le_ceil _
    have hkk_le : (kk : ℝ) ≤ C * x / L x + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hk0 : 0 < kk := by
      have hCxl : 0 < C * x / L x := by positivity
      exact_mod_cast (lt_of_lt_of_le hCxl hkk_ge)
    have hd0 : 0 < dd := by
      have hDxl : 0 < D * x / L x := by positivity
      exact_mod_cast (lt_of_lt_of_le hDxl (Nat.le_ceil _))
    have hMM_ge : x ^ v / 2 ≤ (MM : ℝ) := by
      have hfl := Nat.lt_floor_add_one (x ^ v)
      dsimp [MM]
      linarith
    have hM0 : 0 < MM := by
      have hge1 : (1 : ℝ) ≤ (MM : ℝ) := by linarith [hxv2, hMM_ge]
      exact_mod_cast (lt_of_lt_of_le zero_lt_one hge1)
    have hFbound : (1 + 2 * (H + 1) / s0) ^ dd ≤ Real.exp ((α + g / 4) * x) := by
      have h := hF H hH hHbound
      simpa [dd, s0, α, g, w] using h
    have h24' : 2 * (kk : ℝ) *
        Real.exp (-((x ^ (2 - delta)) ^ 2) /
          (8 * (dd : ℝ) * (MM : ℝ) ^ 2 * (H + 1) ^ 2)) < 1 / 2 := by
      simpa [kk, dd, MM] using h24 H hH hHbound
    have h25' : 2 * (dd : ℝ) * (MM : ℝ) * U + 1 <
        (((2 * MM + 1 : ℕ) : ℝ) ^ dd) / 2 := by
      simpa [dd, MM] using h25 U hU hUbound
    have hdim : ∀ f ∈ samples E kk,
        Module.finrank ℝ (Submodule.span ℝ
          {v : Fin kk → ℝ | ∃ q : ℤ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ U ∧
            (∀ i, |(cres (f i) q : ℝ)| ≤ H + 1) ∧
            v = fun i => (cres (f i) q : ℝ)}) ≤ dd := by
      intro f hf
      have hfE : ∀ i, f i ∈ E := fun i => (Fintype.mem_piFinset.mp hf) i
      have hp : ∀ j : Fin kk, x ^ (2 - delta) ≤ (f j : ℝ) := fun j =>
        Config.pow_le_prime hE hxgt1 hL1 (hfE j)
      have hlt := lemma22 (p := f) (P := x ^ (2 - delta)) (H := H) (U := U)
        (k := kk) (d := dd) (M := MM) hk0 hd0 hM0
        (Real.rpow_pos_of_pos hxpos _) hH hU hp h24' h25'
      exact le_of_lt hlt
    have hdivf : ∀ n : ℤ, n ≠ 0 → |(n : ℝ)| ≤ U + s0 →
        (E.filter fun (p : ℕ) => (p : ℤ) ∣ n).card ≤ hc := by
      intro n hn hnle
      have hnbound : |(n : ℝ)| ≤ CU * Real.exp x + x ^ (1 - delta - t) := by
        have hnle' : |(n : ℝ)| ≤ U + s0 := hnle
        dsimp [s0] at hnle'
        linarith
      exact hdiv E hE n hn hnbound
    have hnu_bound : (2 * s0 + 1) * (hc : ℝ) / (E.card : ℝ) / ρ ^ 2 ≤
        x ^ (-(t / 2)) := by
      have h := hnu E hE
      simpa [s0, hc] using h
    let νbase : ℝ := (2 * s0 + 1) * (hc : ℝ) / (E.card : ℝ) / ρ ^ 2
    have hνpos : 0 < νbase := by
      dsimp [νbase]
      have hhcpos : 0 < (hc : ℝ) := by exact_mod_cast hhc_pos
      positivity
    have hνlog : Real.log νbase ≤ -(t / 2) * L x := by
      have hle := Real.log_le_log hνpos hnu_bound
      rw [Real.log_rpow hxpos] at hle
      simpa [L, mul_comm] using hle
    have hνpow : νbase ^ kk ≤ Real.exp (-(C * t / 2) * x) := by
      have hpowpos : 0 < νbase ^ kk := by positivity
      have hlogpow : Real.log (νbase ^ kk) = (kk : ℝ) * Real.log νbase := by
        rw [Real.log_pow]
      have hkk_mul := mul_le_mul_of_nonneg_right hkk_ge (by positivity : 0 ≤ (t / 2) * L x)
      have heq : (C * x / L x) * ((t / 2) * L x) = (C * t / 2) * x := by
        field_simp [hLpos.ne']
      have hk_neg : (kk : ℝ) * (-(t / 2) * L x) ≤ -(C * t / 2) * x := by
        have h1 : -((kk : ℝ) * ((t / 2) * L x)) ≤ -((C * x / L x) * ((t / 2) * L x)) :=
          neg_le_neg hkk_mul
        have h2 : (kk : ℝ) * (-(t / 2) * L x) = -((kk : ℝ) * ((t / 2) * L x)) := by ring
        have h3 : -((C * x / L x) * ((t / 2) * L x)) = -(C * t / 2) * x := by
          rw [heq]
          ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hνlog (Nat.cast_nonneg kk)
      have hlog_le : Real.log (νbase ^ kk) ≤ -(C * t / 2) * x := by
        rw [hlogpow]
        exact hmul.trans hk_neg
      exact (Real.log_le_iff_le_exp hpowpos).mp hlog_le
    have hineq : 5 * (1 + 2 * (H + 1) / s0) ^ dd *
        (((2 * s0 + 1) * (hc : ℝ) / (E.card : ℝ)) / ρ ^ 2) ^ kk ≤ 1 / 2 := by
      have hprod : (1 + 2 * (H + 1) / s0) ^ dd * νbase ^ kk ≤
          Real.exp ((α + g / 4) * x) * Real.exp (-(C * t / 2) * x) :=
        mul_le_mul hFbound hνpow (by positivity) (Real.exp_pos _).le
      have hcoef_neg : (α + g / 4) - C * t / 2 ≤ -1 := by
        have hgw : g / 4 ≤ (w + ε) / 4 := by
          dsimp [g]
          nlinarith [hαpos, hwpos, hε]
        have hwε : 0 ≤ w + ε := by linarith [hwpos, hε]
        have hCbig' : α + w + ε + 1 < C * t / 2 := by simpa [α, w] using hCbig
        nlinarith
      have hexp_le : Real.exp ((α + g / 4) * x) * Real.exp (-(C * t / 2) * x) ≤
          Real.exp (-x) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hcoeff := mul_le_mul_of_nonneg_right hcoef_neg hxpos.le
        nlinarith
      calc
        5 * (1 + 2 * (H + 1) / s0) ^ dd *
            (((2 * s0 + 1) * (hc : ℝ) / (E.card : ℝ)) / ρ ^ 2) ^ kk
            = 5 * ((1 + 2 * (H + 1) / s0) ^ dd * νbase ^ kk) := by dsimp [νbase]; ring
        _ ≤ 5 * Real.exp (-x) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact hprod.trans hexp_le
        _ ≤ 1 / 2 := h5exp
    have hcard := lemma23 E H U ρ kk dd hc s0 hEcardpos hH hU hρ0 hρle
      hs0_ge1 hk0 hdim hdivf hineq
    let Fv : ℝ := (1 + 2 * (H + 1) / s0) ^ dd
    let arg : ℝ := 4 * (1 / ρ) ^ kk * Fv
    let J : ℕ := ⌈arg⌉₊
    have hFvge1 : 1 ≤ Fv := by
      dsimp [Fv]
      have hbase : 1 ≤ 1 + 2 * (H + 1) / s0 := by
        have : 0 ≤ 2 * (H + 1) / s0 := by positivity
        linarith
      exact one_le_pow₀ (n := dd) hbase
    have hFvpos : 0 < Fv := lt_of_lt_of_le zero_lt_one hFvge1
    have hρinvpow : 1 ≤ (1 / ρ) ^ kk := one_le_pow₀ (n := kk) hρinv_ge1
    have hρinvpos : 0 < (1 / ρ) ^ kk := lt_of_lt_of_le zero_lt_one hρinvpow
    have harg_ge4 : 4 ≤ arg := by
      dsimp [arg]
      have hprod : 1 ≤ (1 / ρ) ^ kk * Fv := one_le_mul_of_one_le_of_one_le hρinvpow hFvge1
      calc
        (4 : ℝ) = 4 * 1 := by ring
        _ ≤ 4 * ((1 / ρ) ^ kk * Fv) := mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ = 4 * (1 / ρ) ^ kk * Fv := by ring
    have hargpos : 0 < arg := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) harg_ge4
    have hJpos : 0 < J := by
      dsimp [J]
      exact Nat.ceil_pos.mpr hargpos
    have hJposR : 0 < (J : ℝ) := by exact_mod_cast hJpos
    have hJle : (J : ℝ) ≤ 2 * arg := by
      have hlt : (J : ℝ) < arg + 1 := Nat.ceil_lt_add_one hargpos.le
      linarith
    have hlog4_le : Real.log 4 ≤ (g / 32) * x := by
      apply le_trans _ hlog8
      apply Real.log_le_log (by norm_num : (0 : ℝ) < 4)
      norm_num
    have hlog2_le : Real.log 2 ≤ (g / 32) * x := by
      apply le_trans _ hlog8
      apply Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      norm_num
    have hklog : (kk : ℝ) * Real.log (1 / ρ) ≤ (g / 32) * x := by
      have h1 : (kk : ℝ) * Real.log (1 / ρ) ≤ (C * x / L x + 1) * Real.log (1 / ρ) :=
        mul_le_mul_of_nonneg_right hkk_le hlogrho_nonneg
      have hA : (C * x / L x) * Real.log (1 / ρ) =
          (C * Real.log (1 / ρ) / L x) * x := by
        field_simp [hLpos.ne']
      have hCpart : (C * Real.log (1 / ρ) / L x) * x ≤ (g / 64) * x := by
        have htmp : C * Real.log (1 / ρ) ≤ (g / 64) * L x := by
          have h2 : C * Real.log (1 / ρ) ≤ Real.log (1 / ρ) * (C + 1) := by
            have hC0 : 0 ≤ C := hC.le
            nlinarith [hlogrho_nonneg]
          linarith [hLbig]
        have hdiv : C * Real.log (1 / ρ) / L x ≤ g / 64 := by
          rw [div_le_iff₀ hLpos]
          linarith
        exact mul_le_mul_of_nonneg_right hdiv hxpos.le
      have hconst : Real.log (1 / ρ) ≤ (g / 64) * x := by
        have h1c : Real.log (1 / ρ) ≤ Real.log (1 / ρ) * (C + 1) := by
          have hC1 : 1 ≤ C + 1 := by linarith
          nlinarith [hlogrho_nonneg]
        have h2c : (g / 64) * L x ≤ (g / 64) * x :=
          mul_le_mul_of_nonneg_left hLlex (by positivity)
        linarith [hLbig]
      have hsplit : (C * x / L x + 1) * Real.log (1 / ρ) =
          (C * x / L x) * Real.log (1 / ρ) + Real.log (1 / ρ) := by ring
      rw [hsplit, hA] at h1
      linarith
    have hlogFv : Real.log Fv ≤ (α + g / 4) * x := by
      exact (Real.log_le_iff_le_exp hFvpos).mpr hFbound
    have hlogarg : Real.log arg ≤ (α + 5 * g / 16) * x := by
      have hargEq : arg = 4 * (1 / ρ) ^ kk * Fv := rfl
      have h1 : Real.log arg = Real.log 4 + (kk : ℝ) * Real.log (1 / ρ) + Real.log Fv := by
        rw [hargEq]
        have hpos4 : 0 < (4 : ℝ) := by norm_num
        have hposr : 0 < (1 / ρ) ^ kk := hρinvpos
        rw [Real.log_mul (by positivity) hFvpos.ne',
          Real.log_mul hpos4.ne' hposr.ne', Real.log_pow]
      rw [h1]
      nlinarith [hlog4_le, hklog, hlogFv]
    have hlogJ : Real.log (J : ℝ) ≤ (α + 3 * g / 8) * x := by
      have hle : Real.log (J : ℝ) ≤ Real.log (2 * arg) :=
        Real.log_le_log hJposR (by linarith [hJle])
      have hlog22 : Real.log (2 * arg) = Real.log 2 + Real.log arg := by
        rw [Real.log_mul (by norm_num) hargpos.ne']
      rw [hlog22] at hle
      nlinarith [hlog2_le, hlogarg]
    have hlog_s0 : Real.log (1 + s0) ≤ (g / 16) * x := by
      have hs0_le_x : s0 ≤ x := by
        dsimp [s0]
        have hexp_le : 1 - delta - t ≤ 1 := by linarith [delta_pos, ht]
        calc
          x ^ (1 - delta - t) ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx1 hexp_le
          _ = x := Real.rpow_one x
      have hone_le : 1 + s0 ≤ 2 * x := by nlinarith
      have hpos1s : 0 < 1 + s0 := by positivity
      have hlog := Real.log_le_log hpos1s hone_le
      have hlog2x : Real.log (2 * x) = Real.log 2 + L x := by
        rw [Real.log_mul (by norm_num) hxpos.ne']
        rfl
      rw [hlog2x] at hlog
      nlinarith [hlog2_le, hLgap]
    have hprod_le : (1 + s0) * (J : ℝ) ≤
        Real.exp (((1 - theta a) + ε) * x) := by
      have hpos1s : 0 < 1 + s0 := by positivity
      have hlogprod : Real.log ((1 + s0) * (J : ℝ)) =
          Real.log (1 + s0) + Real.log (J : ℝ) := by
        rw [Real.log_mul hpos1s.ne' hJposR.ne']
      have hlogprod_le : Real.log ((1 + s0) * (J : ℝ)) ≤
          (w + ε) * x := by
        rw [hlogprod]
        have h1 := hlog_s0
        have h2 := hlogJ
        have halg : α + g + ε / 2 = w + ε := by dsimp [g, w]; ring
        have hglarge : α + 3 * g / 8 + g / 16 = α + 7 * g / 16 := by ring
        nlinarith [h1, h2, halg, hg]
      exact (Real.log_le_iff_le_exp (by positivity)).mp (by
        simpa [w] using hlogprod_le)
    have hcardRewritten : ((eligibleFin E H U ρ).card : ℝ) ≤ (1 + s0) * (J : ℝ) := by
      have hc' := hcard
      have hFvEq : Fv = (1 + 2 * (H + 1) / s0) ^ dd := rfl
      have hJE : (J : ℝ) =
          (⌈4 * (1 / ρ) ^ kk * (1 + 2 * (H + 1) / s0) ^ dd⌉₊ : ℝ) := by
        dsimp [J, arg, Fv]
      rw [hJE]
      exact hc'
    exact hcardRewritten.trans hprod_le
  · -- ρ > 1: no integer can be eligible.
    filter_upwards [eventually_ge_atTop (Real.exp 1), eventually_L_ge_one] with x hxexp hL1
    intro E hE H U hH hU hHbound hUbound
    have hxgt1 : 1 < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) hxexp
    have hNpos : 0 < N x := N_pos hxgt1
    have hEpos : 0 < E.card := by rw [Config.card_eq hE]; exact hNpos
    have hEposR : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hEpos
    have hρgt : 1 < ρ := lt_of_not_ge (fun h => hρle h)
    have hempty : eligibleFin E H U ρ = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      have hqE := mem_eligibleFin.mp hq
      have hcardle_nat : (E.filter fun p => |(cres p q : ℝ)| ≤ H + 1).card ≤ E.card :=
        card_filter_le _ _
      have hcardle : ((E.filter fun p => |(cres p q : ℝ)| ≤ H + 1).card : ℝ) ≤ (E.card : ℝ) := by
        exact_mod_cast hcardle_nat
      have hsum : ρ * (E.card : ℝ) ≤ (E.card : ℝ) := hqE.2.2.trans hcardle
      nlinarith
    rw [hempty]
    simp only [card_empty, Nat.cast_zero]
    exact (Real.exp_pos _).le

end

end P312III
