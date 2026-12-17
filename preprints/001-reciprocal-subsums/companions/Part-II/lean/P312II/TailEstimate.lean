module

public import P312II.TailLinearHeap
public import P312II.Reduction
public import P312II.RankIter
public import P312.Results

/-! Theorem 1.1: linear bound for the large prime tail. -/

@[expose] public section
open scoped BigOperators Classical
open Filter
namespace P312II
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem noTables_Y_of_large {x : ℝ} (hbig : (200 : ℝ) ^ 4 ≤ L x)
    (hL1000 : 1000 ≤ L x) (hx1000 : 1000 ≤ x) (hYsq : (L x) ^ 2 ≤ Y x)
    (hYsqrt : Y x ≤ Real.sqrt x) (hYg : Y x ≤ x / Y x) :
    NoTables x (Y x) (Y x) := by
  classical
  intro T hYleR hRle5 hTle tau hAdm hPcard hle
  set k : ℕ := tailIt x with hkdef
  set g : ℝ := x / Y x with hgdef
  set R : ℝ := (T : ℝ) / (128 * g) with hRdef
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < L x := by linarith
  have hYpos : 0 < Y x := by rw [Y]; positivity
  have hx1 : 1 ≤ x := by linarith
  have hL2 : 2 ≤ L x := by linarith
  have hgpos : 0 < g := by rw [hgdef]; positivity
  have hg1 : 1 ≤ g := by
    have hY1 : (1 : ℝ) ≤ Y x := by nlinarith [hYsq, hL1000]
    exact hY1.trans hYg
  have hRpos : 0 < R := lt_of_lt_of_le hYpos hYleR
  have hTeq : (T : ℝ) = 128 * g * R := by
    rw [hRdef]
    field_simp [hgpos.ne']
  have hTpos : (0 : ℝ) < T := by rw [hTeq]; positivity
  have hP2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hP2one : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  let T0 : ℝ := (T : ℝ) / (2 : ℝ) ^ k
  let a0 : ℝ := tableCstar * R / (2 : ℝ) ^ k
  have hT0eq : (2 : ℝ) ^ k * T0 = (T : ℝ) := by
    dsimp [T0]
    field_simp [hP2pos.ne']
  have hT0lower : 128 * g * (Y x / (2 : ℝ) ^ k) ≤ T0 := by
    have hmul : 128 * g * Y x ≤ 128 * g * R := mul_le_mul_of_nonneg_left hYleR (by positivity)
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    dsimp [T0]
    calc 128 * g * (Y x / (2 : ℝ) ^ k) = 128 * g * Y x / (2 : ℝ) ^ k := by ring
      _ ≤ 128 * g * R / (2 : ℝ) ^ k := hdiv
      _ = T / (2 : ℝ) ^ k := by rw [hTeq]
  have hE19 : Real.exp (19 * (k : ℝ)) ≤ Y x / (2 : ℝ) ^ k := by
    simpa [k] using exp19_tailIt_le_Y_div_two_pow (x := x) hbig
  have ha0Y : tableCstar * (Y x / (2 : ℝ) ^ k) ≤ a0 := by
    have h1 := mul_le_mul_of_nonneg_left hYleR tableCstar_pos.le
    have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    dsimp [a0]
    calc tableCstar * (Y x / (2 : ℝ) ^ k) = tableCstar * Y x / (2 : ℝ) ^ k := by ring
      _ ≤ tableCstar * R / (2 : ℝ) ^ k := h2
  have hc18 : (20 : ℝ) ≤ tableCstar * Real.exp (18 * (k : ℝ)) := by
    have hk4R : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast ((floor_k_basic' (x := x) hbig).1)
    have hexp18ge : (10 : ℝ) ^ 20 ≤ Real.exp (18 * (k : ℝ)) := by
      refine exp_72_ge.trans (Real.exp_le_exp.mpr ?_)
      nlinarith
    have hc := tableCstar_ge_inv_billion
    have hnum : (20 : ℝ) ≤ (1 / (10 : ℝ) ^ 9) * (10 : ℝ) ^ 20 := by norm_num
    exact hnum.trans (mul_le_mul hc hexp18ge (by positivity) tableCstar_pos.le)
  have h19split : Real.exp (19 * (k : ℝ)) = Real.exp (18 * (k : ℝ)) * Real.exp (k : ℝ) := by
    rw [show 19 * (k : ℝ) = 18 * (k : ℝ) + (k : ℝ) by ring, Real.exp_add]
  have ha0 : 20 * L x ≤ a0 := by
    have h2 : 20 * Real.exp (k : ℝ) ≤ tableCstar * Real.exp (19 * (k : ℝ)) := by
      rw [h19split]
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hc18 (by positivity)
    have h3 : tableCstar * Real.exp (19 * (k : ℝ)) ≤ a0 := by
      have hm := mul_le_mul_of_nonneg_left hE19 tableCstar_pos.le
      exact hm.trans ha0Y
    have h4 : 20 * L x ≤ 20 * Real.exp (k : ℝ) := by
      exact mul_le_mul_of_nonneg_left ((floor_k_basic' (x := x) hbig).2.2.1) (by norm_num)
    exact h4.trans (h2.trans h3)
  have hT0 : (Nat.ceil (7 * (x / Y x)) : ℝ) ≤ T0 := by
    have hz := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 7 * (x / Y x))
    have hE1 : (1 : ℝ) ≤ Real.exp (19 * (k : ℝ)) := Real.one_le_exp (by positivity)
    have h1 : 128 * g * Real.exp (19 * (k : ℝ)) ≤ T0 := by
      have hmul := mul_le_mul_of_nonneg_left hE19 (by positivity : (0 : ℝ) ≤ 128 * g)
      exact hmul.trans hT0lower
    have h2 : 7 * g + 1 ≤ 128 * g * Real.exp (19 * (k : ℝ)) := by nlinarith [hg1, hE1]
    have hgx : 7 * (x / Y x) = 7 * g := by rw [hgdef]
    rw [hgx]
    linarith
  have hYge : (1000 : ℝ) ≤ Y x := by nlinarith [hYsq, hL1000]
  have hnum : ∀ i ≤ k,
      (2 * L x + Y x / 2 + 4 * x * (iterDeg x i : ℝ) ≤ 5 * (iterDeg x i : ℝ) * x) ∧
      (Real.log 2 + 2 * L x + Y x / 2 + 4 * (iterDeg x i : ℝ) * L x < Y x) ∧
      (2 + Y x / 2 + 4 * (iterDeg x i : ℝ) * L x + 2 * L x ≤ (3 / 5 : ℝ) * Y x) := by
    intro i hi
    have hdL := iterDeg_mul_L_le_Y_div1000 (x := x) hbig (i := i) hi
    have hLY := L_le_Y_div1000 (x := x) hbig
    have hd1 : (1 : ℝ) ≤ (iterDeg x i : ℝ) := by exact_mod_cast iterDeg_pos hLpos i
    have hsx : Real.sqrt x ≤ x := by
      have hle : x ≤ x ^ 2 := by nlinarith [hx1]
      have := Real.sqrt_le_sqrt hle
      simpa [Real.sqrt_sq hxpos.le] using this
    have hYleX : Y x ≤ x := hYsqrt.trans hsx
    refine ⟨?_, ?_, ?_⟩
    · have hdx : x ≤ (iterDeg x i : ℝ) * x := by
        have := mul_le_mul_of_nonneg_right hd1 hxpos.le
        simpa using this
      have hLYx : 2 * L x + Y x / 2 ≤ x := by nlinarith [hLY, hYleX]
      nlinarith [hLYx, hdx]
    · have h2L : 2 * L x ≤ Y x / 500 := by linarith [hLY]
      have h4d : 4 * (iterDeg x i : ℝ) * L x ≤ Y x / 250 := by linarith [hdL]
      have hlog := log_two_bounds.1
      nlinarith [h2L, h4d, hlog, hYge]
    · have h2L : 2 * L x ≤ Y x / 500 := by linarith [hLY]
      have h4d : 4 * (iterDeg x i : ℝ) * L x ≤ Y x / 250 := by linarith [hdL]
      nlinarith [h2L, h4d, hYge]
  have hratio : ∀ i < k,
      40 * (Nat.ceil (10 * L x) : ℝ) *
          (1 + tailM x (Y x) k (i + 1) / tailM x (Y x) k i) < a0 ∧
      40 * (Nat.ceil (10 * L x) : ℝ) *
          (Nat.ceil (7 * (iterDeg x i : ℝ) * (x / Y x)) : ℝ) *
          (1 + tailM x (Y x) k (i + 1) / tailM x (Y x) k i) < T0 := by
    intro i hi
    have hMne : tailM x (Y x) k i ≠ 0 := (tailM_pos (x := x) (y := Y x) (k := k) (i := i) hYpos hLpos).ne'
    have hratio_eq : tailM x (Y x) k (i + 1) / tailM x (Y x) k i =
        tailRatio x (Y x) k i := by
      rw [tailM_succ]
      field_simp [hMne]
    have h1 := tail_ratio_lt_tableCstar (x := x) hbig hL1000 (i := i) hi
    have h1' : 40 * (Nat.ceil (10 * L x) : ℝ) *
        (1 + tailRatio x (Y x) k i) < tableCstar * Y x / (2 : ℝ) ^ k := by
      simpa [k] using h1
    constructor
    · calc 40 * (Nat.ceil (10 * L x) : ℝ) *
            (1 + tailM x (Y x) k (i + 1) / tailM x (Y x) k i)
          = 40 * (Nat.ceil (10 * L x) : ℝ) * (1 + tailRatio x (Y x) k i) := by rw [hratio_eq]
        _ < tableCstar * Y x / (2 : ℝ) ^ k := h1'
        _ = tableCstar * (Y x / (2 : ℝ) ^ k) := by ring
        _ ≤ a0 := ha0Y
    · have h2 := hratio_second_aux (x := x) hbig hL1000 (g := g) hg1 hgdef (i := i) hi
      have h2' : 40 * (Nat.ceil (10 * L x) : ℝ) *
          (Nat.ceil (7 * (iterDeg x i : ℝ) * (x / Y x)) : ℝ) *
          (1 + tailRatio x (Y x) k i) < 128 * g * Y x / (2 : ℝ) ^ k := by
        simpa [k, hgdef] using h2
      calc 40 * (Nat.ceil (10 * L x) : ℝ) *
            (Nat.ceil (7 * (iterDeg x i : ℝ) * (x / Y x)) : ℝ) *
            (1 + tailM x (Y x) k (i + 1) / tailM x (Y x) k i)
          = 40 * (Nat.ceil (10 * L x) : ℝ) *
            (Nat.ceil (7 * (iterDeg x i : ℝ) * (x / Y x)) : ℝ) *
            (1 + tailRatio x (Y x) k i) := by rw [hratio_eq]
        _ < 128 * g * Y x / (2 : ℝ) ^ k := h2'
        _ = 128 * g * (Y x / (2 : ℝ) ^ k) := by ring
        _ ≤ T0 := hT0lower
  have hMpos : ∀ i ≤ k, 0 < tailM x (Y x) k i := by
    intro i hi
    exact tailM_pos (x := x) (y := Y x) (k := k) (i := i) hYpos hLpos
  have hM0 : tailM x (Y x) k 0 ≤ a0 / (5 * L x) := by
    rw [tailM_zero]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 5 * L x)]
    nlinarith [ha0]
  have hLevel : Level x (Y x) T0 a0 k tau := by
    refine ⟨hAdm, ?_, ?_⟩
    · rw [hT0eq, hPcard]
    · have ha0eq : (2 : ℝ) ^ k * a0 = tableCstar * R := by
        dsimp [a0]
        field_simp [hP2pos.ne']
      exact ha0eq.trans_le hle
  have hlog2Y : Real.log 2 < Y x := by linarith [log_two_bounds.1, hYge]
  have hcap := rank_iteration_capacity (x := x) (y := Y x) (T0 := T0) (a0 := a0) (k := k)
    (M := fun i => tailM x (Y x) k i) (N := Nat.ceil (10 * L x)) rfl hx1 hL2 hYpos hlog2Y
    ha0 hT0 hMpos hM0 hnum hratio tau hLevel
  have hlogM := log_tailM_gt_of_large (x := x) hbig hL1000
  have hlogM' : L x + Real.log 12 < Real.log (tailM x (Y x) k k) := by
    simpa [k, tailIt] using hlogM
  have hMkpos : 0 < tailM x (Y x) k k := hMpos k le_rfl
  have hMgt : 12 * x < tailM x (Y x) k k := by
    have h := Real.exp_lt_exp.mpr hlogM'
    rw [Real.exp_log hMkpos] at h
    have hxexp : Real.exp (L x) = x := by rw [L, Real.exp_log hxpos]
    have hleft : Real.exp (L x + Real.log 12) = 12 * x := by
      rw [Real.exp_add, hxexp, Real.exp_log (by norm_num : (0 : ℝ) < 12)]
      ring
    rwa [hleft] at h
  have hdk := iterDeg_le_Y_div1000 (x := x) hbig (i := k) le_rfl
  have hcaple : tailM x (Y x) k k ≤ 12 * x / 1000 := by
    have hm := mul_le_mul_of_nonneg_left hdk (by positivity : (0 : ℝ) ≤ 12 * (x / Y x))
    calc tailM x (Y x) k k ≤ 12 * (iterDeg x k : ℝ) * (x / Y x) := hcap
      _ = 12 * (x / Y x) * (iterDeg x k : ℝ) := by ring
      _ ≤ 12 * (x / Y x) * (Y x / 1000) := hm
      _ = 12 * x / 1000 := by field_simp [hYpos.ne']
  linarith

theorem tailEstimate : TailEstimate := by
  rcases P312.common_interval with ⟨D, hD, X1, hI⟩
  have hbigEv : ∀ᶠ x : ℝ in atTop, (200 : ℝ) ^ 4 ≤ L x := by
    have h := Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop ((200 : ℝ) ^ 4))
    simpa [L] using h
  have hevall : ∀ᶠ x : ℝ in atTop,
      1000 ≤ x ∧ 1000 ≤ L x ∧ (L x) ^ 2 ≤ Y x ∧
        tableR0 ≤ Y x ∧ Y x ≤ x / Y x ∧ fourierThreshold ≤ x ∧
        Y x ≤ Real.sqrt x ∧ (200 : ℝ) ^ 4 ≤ L x ∧ X1 ≤ x := by
    filter_upwards [eventually_tailLinear_data, eventually_Y_le_sqrt, hbigEv,
      Filter.eventually_ge_atTop X1] with x hlin hYs hbig hX
    rcases hlin with ⟨hx, hL, _hB, _hEll, hYsq, hR0, hYg, hF⟩
    exact ⟨hx, hL, hYsq, hR0, hYg, hF, hYs, hbig, hX⟩
  rw [Filter.eventually_atTop] at hevall
  rcases hevall with ⟨x0, hx0⟩
  let C : ℝ := 100 * (D + 1) ^ 2 + 3077
  have hCpos : 0 < C := by
    have hD1 : 0 < D + 1 := by linarith
    have hsq : 0 < (D + 1) ^ 2 := pow_pos hD1 2
    dsimp [C]
    linarith
  refine ⟨C, max x0 1, hCpos, ?_, ?_⟩
  · exact lt_of_lt_of_le zero_lt_one (le_max_right x0 1)
  intro x hx A hApos hBad
  have hx0x : x0 ≤ x := (le_max_left x0 1).trans hx
  rcases hx0 x hx0x with ⟨hx1000, hL1000, hYsq, hR0, hYg, hF, hYs, hbig, hX1⟩
  have hno := noTables_Y_of_large hbig hL1000 hx1000 hYsq hYs hYg
  have htail := tailMass_le_of_noTables (D := D) (x := x) (y := Y x) (W := Y x)
    hD hx1000 hL1000 hYsq hYs hYg hR0 hF (hI x hX1) hno hBad
  have hYpos : 0 < Y x := by rw [Y]; positivity
  have hxY : (x / Y x) * Y x = x := by field_simp [hYpos.ne']
  have hxY2 : 2048 * (x / Y x) * Y x = 2048 * x := by
    rw [mul_assoc, hxY]
  have htail' : tailMass A (Y x) ≤
      100 * (D + 1) ^ 2 * x + 2048 * x + 1024 * x + 5 := by
    simpa [hxY2] using htail
  have hbound : tailMass A (Y x) ≤ C * x := by
    have h5 : (5 : ℝ) ≤ 5 * x := by nlinarith
    dsimp [C]
    nlinarith [htail', h5]
  exact hbound

end
end P312II